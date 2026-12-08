"""Validate the exact local extension and retrieve proof data from mmj2."""
import json
import os
import re
import subprocess
from pathlib import Path
from source import digest

KIT = Path(__file__).resolve().parents[1]
ROOT = KIT.parent
LOCAL = ROOT / ".local"
BASE = ROOT / "metamath" / "set.mm"
BASE_SHA = "f7049883bd7eaba65fa79e9d7fa25fc6b8c04ec8777589d81fec9561352b93b9"
COMMENTS = re.compile(r"(?<!\S)\$\((?=\s).*?(?<=\s)\$\)(?!\S)", re.S)


def assemble(project, out):
    if digest(BASE.read_bytes()) != BASE_SHA:
        raise ValueError("The pinned set.mm has changed")
    (out / "set.mm").symlink_to(BASE)
    parts = ["$[ set.mm $]"]
    declarations, axioms, fresh = {}, [], set()
    for path in sorted((project / "mm").glob("*.mm")):
        code = path.read_text()
        parts.append(code)
        words = COMMENTS.sub(" ", code).split()
        depth, pos = 0, 0
        while pos < len(words):
            first = words[pos]
            pos += 1
            if first in ("${", "$}"):
                depth += 1 if first == "${" else -1
                if depth < 0:
                    raise ValueError(f"Unbalanced scope in {path}")
                continue
            if first.startswith("$"):
                label, kind = None, first
            else:
                label, kind = first, words[pos]
                pos += 1
            if kind not in ("$a", "$p", "$v", "$c", "$d", "$e", "$f"):
                raise ValueError(f"Unexpected {kind} in {path}. Use ordered standalone units.")
            end = words.index("$.", pos)
            body = words[pos:end]
            pos = end + 1
            incomplete = kind == "$p" and any("?" in word for word in body[body.index("$=") + 1:])
            if "$[" in body or incomplete:
                raise ValueError(f"Include or incomplete proof in {path} at {label}")
            if kind == "$e" and not depth:
                raise ValueError(f"Unscoped essential hypothesis {label}")
            if kind == "$c":
                fresh.update(body)
            if kind in ("$a", "$p"):
                if label in declarations:
                    raise ValueError(f"Duplicate assertion {label}")
                declarations[label] = (kind, body, path.name)
                if kind == "$a":
                    axioms.append(label)
        if depth:
            raise ValueError(f"Unclosed scope in {path}")
    (out / "formal.mm").write_text("\n\n".join(parts) + "\n")
    # Each project axiom must be one half of an explicitly registered definition.
    defs_path = project / "definitions.json"
    definitions = json.loads(defs_path.read_text()) if defs_path.exists() else {}
    expected = [name for pair in definitions.items() for name in pair]
    if sorted(axioms) != sorted(expected) or len(set(expected)) != len(expected):
        raise ValueError("Unregistered or missing $a. Register only fresh syntax and its explicit definition.")
    order = list(declarations)
    prior_tokens = set()
    first_use = {}
    for label, (_, tokens, _) in declarations.items():
        for token in fresh.intersection(tokens) - prior_tokens:
            first_use[token] = label
        prior_tokens.update(fresh.intersection(tokens))
    for syntax, definition in definitions.items():
        form = declarations[syntax][1]
        if (form[0] not in ("class", "wff") or not any(first_use.get(t) == syntax for t in form[1:])
                or order.index(definition) != order.index(syntax) + 1):
            raise ValueError(f"{definition} must immediately define fresh syntax {syntax}")
    return declarations, definitions


def verify(out):
    result = subprocess.run([LOCAL / "bin/metamath", "set scroll continuous",
                             "read formal.mm", "verify proof *", "exit"], cwd=out,
                            capture_output=True, text=True, check=True, stdin=subprocess.DEVNULL)
    log = result.stdout + result.stderr
    (out / "verify.log").write_text(log)
    if ("All proofs in the database were verified" not in log
            or re.search(r"(?im)^\s*\?(?:Error|Warning)|not proved|proof is incomplete", log)):
        raise ValueError("Metamath verification failed:\n" + log[-2500:])


def export(out, labels, all_proofs=False):
    if not labels and not all_proofs:
        return {}
    classes = out / "classes"
    classes.mkdir()
    jar = LOCAL / "dist/mmj2.jar"
    subprocess.run(["javac", "-cp", jar, "-d", classes, KIT / "tools/MmExport.java"], check=True)
    proc = subprocess.run(["java", "-XX:ActiveProcessorCount=4", "-Xmx2g", "-cp",
                           os.pathsep.join(map(str, (classes, jar))), "MmExport", out / "formal.mm",
                           *(["--all"] if all_proofs else [])],
                          input="".join(s + "\n" for s in labels), text=True, capture_output=True)
    (out / "mmj2.log").write_text(proc.stderr)
    if proc.returncode or (all_proofs and "mmj2 verified every proof." not in proc.stderr):
        raise ValueError("mmj2 failed: " + proc.stderr[-2400:])
    data = proc.stdout
    (out / "native.jsonl").write_text(data)
    records = {r["label"]: r for r in map(json.loads, data.splitlines())}
    if set(records) != set(labels):
        raise ValueError("Missing mmj2 export")
    return records


def check_defs(records, definitions):
    for syntax, definition in definitions.items():
        record = records[definition]
        term = record["assertion"]["tree"]
        if term.get("op") not in ("wb", "wceq") or record["disjoint"] or record["hypotheses"]:
            raise ValueError(f"{definition} requires an unconditional equivalence or class equality")
        lhs, rhs = (("ph", "ps") if term["op"] == "wb" else ("A", "B"))
        left = term["args"][lhs]
        if left.get("op") != syntax or any("var" not in t for t in left["args"].values()):
            raise ValueError(f"Unexpected definiendum in {definition}")
        names = [t["var"] for t in left["args"].values()]
        if len(set(names)) != len(names) or set(names) != {v for v, _ in record["variables"]}:
            raise ValueError(f"{definition} needs distinct formal parameters and no extra metavariables")
        def walk(t):
            if "op" in t:
                yield t["op"]
                for child in t["args"].values():
                    yield from walk(child)
        if syntax in walk(term["args"][rhs]):
            raise ValueError(f"Recursive definiens in {definition}")
