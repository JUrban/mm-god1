"""Validate the exact local extension and retrieve proof data from mmj2."""
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from source import digest

KIT = Path(__file__).resolve().parents[1]
ROOT = KIT.parent
LOCAL = ROOT / ".local"
BASE = KIT / "vendor" / "set.mm"
BASE_SHA = "f7049883bd7eaba65fa79e9d7fa25fc6b8c04ec8777589d81fec9561352b93b9"
COMMENTS = re.compile(r"(?<!\S)\$\((?=\s).*?(?<=\s)\$\)(?!\S)", re.S)
INCLUDE = b"$[ set.mm $]"
UNIT_SEPARATOR = b"\n\n"
# These two exporter versions emit the same parsed JSON records. The newer
# serializer streams each proof step and places the steps array last.
STREAMING_EXPORT_MIGRATION = (
    "2246a3ed0bf62bb2698fdddf33d9dad6fa13a1fe84920e6312c73ea27718586f",
    "0f098543b73fdd59927abf35e072f1f085e888e02862aa3aece80d57553b3be4",
)


def assemble(project, out):
    if digest(BASE.read_bytes()) != BASE_SHA:
        raise ValueError("The pinned set.mm has changed")
    (out / "set.mm").symlink_to(BASE)
    parts = [INCLUDE]
    unit_lengths = {}
    declarations, axioms, fresh = {}, [], set()
    for path in sorted((project / "mm").glob("*.mm")):
        code = path.read_text()
        data = code.encode("utf-8")
        parts.append(data)
        unit_lengths[path.name] = len(data)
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
    (out / "formal.mm").write_bytes(UNIT_SEPARATOR.join(parts) + b"\n")
    (out / "formal-units.json").write_text(json.dumps(unit_lengths) + "\n")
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
    local_verifier = LOCAL / "bin/metamath"
    verifier = shutil.which(str(local_verifier)) or shutil.which("metamath")
    if verifier is None:
        raise ValueError("Install the Metamath executable on PATH or run make setup with the workspace source archive.")
    result = subprocess.run([verifier, "set scroll continuous",
                             "read formal.mm", "verify proof *", "exit"], cwd=out,
                            capture_output=True, text=True, check=True, stdin=subprocess.DEVNULL)
    log = result.stdout + result.stderr
    (out / "verify.log").write_text(log)
    if ("All proofs in the database were verified" not in log
            or re.search(r"(?im)^\s*\?(?:Error|Warning)|not proved|proof is incomplete", log)):
        raise ValueError("Metamath verification failed:\n" + log[-2500:])


def file_digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def proof_suffix(data):
    # An inserted block must neither change the grammar nor leave a local
    # hypothesis or disjointness declaration in scope in the following unit.
    source = data.decode("utf-8")
    if re.search(r"(?<!\S)\$[jt](?!\S)", source):
        return False
    directives = re.findall(r"(?<!\S)\$[{}pde=.acfv\[\]](?!\S)", COMMENTS.sub(" ", source))
    depth = 0
    for tag in directives:
        if tag == "${":
            depth += 1
        elif tag == "$}":
            depth -= 1
            if depth < 0:
                return False
        elif tag in ("$d", "$e"):
            if not depth:
                return False
        elif tag not in ("$p", "$=", "$."):
            return False
    return depth == 0


def definition_suffix(data, definitions):
    """Allow only new conservative constructors after the last old assertion."""
    source = data.decode("utf-8")
    if re.search(r"(?<!\S)\$[jt](?!\S)", source):
        return False
    words = COMMENTS.sub(" ", source).split()
    constants, axioms = set(), {}
    pos = depth = 0
    while pos < len(words):
        first = words[pos]
        pos += 1
        if first == "${":
            depth += 1
            continue
        if first == "$}":
            depth -= 1
            if depth < 0:
                return False
            continue
        if first.startswith("$"):
            kind, label = first, None
        elif pos < len(words):
            kind, label = words[pos], first
            pos += 1
        else:
            return False
        end = words.index("$.", pos)
        body = words[pos:end]
        pos = end + 1
        if kind == "$c" and label is None and depth == 0:
            constants.update(body)
        elif kind == "$a" and label is not None and label not in axioms and body:
            axioms[label] = body
        elif kind == "$p" and label is not None:
            continue
        elif kind in ("$d", "$e") and depth:
            continue
        else:
            return False
    if depth or not constants or not axioms:
        return False
    paired = set()
    for syntax, definition in definitions.items():
        if syntax not in axioms:
            continue
        body = axioms[syntax]
        if (body[0] not in ("class", "wff") or not constants.intersection(body[1:])
                or definition not in axioms or axioms[definition][0] != "|-"):
            return False
        paired.update((syntax, definition))
    return paired == set(axioms)


def formal_unit_ranges(run, data):
    lengths = json.loads((run / "formal-units.json").read_text())
    if not isinstance(lengths, dict) or not data.startswith(INCLUDE) or sorted(lengths) != list(lengths):
        raise ValueError("Invalid source unit layout")
    units = {}
    end = len(INCLUDE)
    for name, length in lengths.items():
        if not isinstance(length, int) or length < 0 or data[end:end + 2] != UNIT_SEPARATOR:
            raise ValueError("Invalid source unit boundary")
        begin = end + len(UNIT_SEPARATOR)
        end = begin + length
        units[name] = (begin, end)
    if len(data) != end + 1 or data[end:] != b"\n":
        raise ValueError("Source data does not match its unit layout")
    return units


def only_added_proofs(out, previous, earlier, later):
    if later.startswith(earlier):
        return proof_suffix(later[len(earlier):])
    old = formal_unit_ranges(previous, earlier)
    new = formal_unit_ranges(out, later)
    if not old.keys() <= new.keys():
        return False
    old_view, new_view = memoryview(earlier), memoryview(later)
    for name, (begin, end) in new.items():
        if name in old:
            start, stop = old[name]
            prefix_end = begin + stop - start
            if prefix_end > end or new_view[begin:prefix_end] != old_view[start:stop]:
                return False
            begin = prefix_end
        if begin < end and not proof_suffix(later[begin:end]):
            return False
    return True


def reusable_export(out, previous, exporter, definitions=None):
    if previous is None:
        return None
    try:
        manifest = json.loads((previous / "native-cache.json").read_text())
        old_exporter = manifest["exporter"]
        if old_exporter != exporter and not (
            old_exporter[:-1] == exporter[:-1]
            and (old_exporter[-1], exporter[-1]) == STREAMING_EXPORT_MIGRATION
        ):
            return None
        earlier = (previous / "formal.mm").read_bytes()
        if digest(earlier) != manifest["formal"]:
            return None
        later = (out / "formal.mm").read_bytes()
        if not later.startswith(earlier):
            if manifest.get("units") != file_digest(previous / "formal-units.json"):
                return None
        same_grammar = only_added_proofs(out, previous, earlier, later)
        if not same_grammar:
            # The parser only admits syntax available at the assertion's
            # position. Fresh definitions appended after all old assertions
            # preserve their native records, but need a new parser table.
            if not (definitions and later.startswith(earlier)
                    and definition_suffix(later[len(earlier):], definitions)):
                return None
        native = previous / "native.jsonl"
        if file_digest(native) != manifest["native"]:
            return None
        return native, same_grammar
    except (OSError, ValueError, KeyError, TypeError):
        return None


def export(out, labels, all_proofs=False, previous=None, definitions=None, preflight=None):
    if not labels and not all_proofs:
        return {}
    classes = out / "classes"
    jar = LOCAL / "dist/mmj2.jar"
    source = KIT / "tools/MmExport.java"
    exporter = [BASE_SHA, file_digest(jar), file_digest(source)]
    native = out / "native.jsonl"
    parser = out / "mmj2-parser.json"
    records = {}
    wanted = set(labels)
    preflight_reused = 0
    for candidate in (() if all_proofs else (previous, preflight)):
        if wanted == records.keys():
            break
        reusable = reusable_export(out, candidate, exporter, definitions)
        if reusable is None:
            continue
        cached, same_grammar = reusable
        old_parser = cached.with_name(parser.name)
        if same_grammar and not parser.is_file() and old_parser.is_file():
            saved_parser = old_parser.read_bytes()
            old_manifest = json.loads(cached.with_name("native-cache.json").read_text())
            if digest(saved_parser) == old_manifest.get("parser"):
                parser.write_bytes(saved_parser)
        reused = 0
        with cached.open("rb") as old, native.open("ab") as fresh:
            for line in old:
                record = json.loads(line)
                label = record["label"]
                if label in wanted and label not in records:
                    records[label] = record
                    fresh.write(line)
                    reused += 1
        if candidate == preflight:
            preflight_reused = reused
    missing = [label for label in labels if label not in records]
    log = f"Reused {len(records)} native records. Exporting {len(missing)}.\n"
    if preflight is not None and not all_proofs:
        log += f"Reused {preflight_reused} native records from preflight.\n"
    with native.open("ab") as file:
        start = file.tell()
    if missing or all_proofs:
        classes.mkdir()
        subprocess.run(["javac", "-cp", jar, "-d", classes, source], check=True)
        with native.open("ab") as file:
            # Building the grammar and loading proofs together need more heap
            # than loading with a matching saved grammar.
            heap = ["-Xmx4g"] if parser.is_file() else ["-XX:+UseG1GC", "-Xmx6g"]
            proc = subprocess.run(["java", "-XX:ActiveProcessorCount=4", *heap, "-cp",
                                   os.pathsep.join(map(str, (classes, jar))), "MmExport", out / "formal.mm",
                                   *(["--all"] if all_proofs else [])],
                                  input="".join(s + "\n" for s in missing), text=True,
                                  stdout=file, stderr=subprocess.PIPE)
        log += proc.stderr
        if proc.returncode or (all_proofs and "mmj2 verified every proof." not in proc.stderr):
            (out / "mmj2.log").write_text(log)
            raise ValueError("mmj2 failed: " + proc.stderr[-2400:])
    (out / "mmj2.log").write_text(log)
    with native.open("rb") as file:
        file.seek(start)
        for record in map(json.loads, file):
            records[record["label"]] = record
    if set(records) != wanted:
        raise ValueError("Missing mmj2 export")
    manifest = {"exporter": exporter, "formal": file_digest(out / "formal.mm"), "native": file_digest(native),
                "parser": file_digest(parser) if parser.is_file() else None}
    units = out / "formal-units.json"
    if units.is_file():
        manifest["units"] = file_digest(units)
    (out / "native-cache.json").write_text(json.dumps(manifest) + "\n")
    return {label: records[label] for label in labels}


def check_defs(records, definitions):
    binders = {
        op: (("x",), body)
        for body, operators in (
            ("ph", ("wal", "wex", "wral", "wrex", "wreu", "crab", "crio")),
            ("B", ("cmpt", "ciun", "cixp", "wdisj", "csb")),
        )
        for op in operators
    }
    binders["cmpo"] = (("x", "y"), "C")

    def free_variables(tree, bound=frozenset()):
        if "var" in tree:
            return {tree["var"]} - bound
        args = tree["args"]
        indices, body = binders.get(tree["op"], ((), None))
        scope = bound | {args[index]["var"] for index in indices}
        return set().union(*(free_variables(child, scope if key == body else bound) for key, child in args.items()
                             if key not in indices))

    for syntax, definition in definitions.items():
        record = records[definition]
        term = record["assertion"]["tree"]
        if term.get("op") not in ("wb", "wceq") or record["hypotheses"]:
            raise ValueError(f"{definition} requires an unconditional equivalence or class equality")
        lhs, rhs = (("ph", "ps") if term["op"] == "wb" else ("A", "B"))
        left = term["args"][lhs]
        if left.get("op") != syntax or any("var" not in t for t in left["args"].values()):
            raise ValueError(f"Unexpected definiendum in {definition}")
        names = [t["var"] for t in left["args"].values()]
        parameters = set(names)
        if len(parameters) != len(names):
            raise ValueError(f"{definition} needs distinct formal parameters")
        dummies = {v: t for v, t in record["variables"] if v not in parameters}
        required = {frozenset((v, w)) for v in dummies for w in parameters | dummies.keys() if v != w}
        actual = {frozenset(pair) for pair in record["disjoint"]}
        if (any(t != "setvar" for t in dummies.values())
                or not free_variables(term["args"][rhs]) <= parameters or actual != required):
            raise ValueError(f"{definition} requires bound dummy set variables and their exact freshness conditions")
        def walk(t):
            if "op" in t:
                yield t["op"]
                for child in t["args"].values():
                    yield from walk(child)
        if syntax in walk(term["args"][rhs]):
            raise ValueError(f"Recursive definiens in {definition}")
