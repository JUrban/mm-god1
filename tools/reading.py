"""Project mmj2 syntax trees into Informath's reading dialect and align its output by ID."""
import importlib.util
import json
import os
import re
import string
import subprocess
import sys
from pathlib import Path
from native import KIT, LOCAL, ROOT

INFORMATH = ROOT / "informath"
SCRIPTS = INFORMATH / "autoformalize/scripts"
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location("informath_readings", SCRIPTS / "build-informal.py")
upstream = importlib.util.module_from_spec(spec)
spec.loader.exec_module(upstream)

TYPES = {"wff": "Prop", "setvar": "Elem mmSet", "class": "Elem mmClass"}


def name(v):
    # Preserve common variable names and encode unusual symbols injectively.
    if re.fullmatch("[A-Za-z][A-Za-z0-9]*", v) and not v.startswith("mm") and v not in (
            "if", "def", "Type", "Set", "Prop", "Proof", "Elem", "thm", "injective"):
        return v
    return "mmv" + v.encode().hex()


def translate(node, operators, free, bound):
    if "var" in node:
        v = node["var"]
        if v not in bound:
            free[v] = node["type"]
        return bound.get(v, name(v))
    op, args = node["op"], node["args"]
    if op in ("wal", "wex", "wral", "wrex"):
        v = args["x"]["var"]
        var = name(v)
        # In a restricted quantifier the domain is outside the binder. Use a
        # fresh name for the expansion if it would otherwise capture a variable.
        restricted = "A" in args
        domain = translate(args["A"], operators, free, bound) if restricted else None
        if restricted and re.search(rf"\b{re.escape(var)}\b", domain):
            var = "mmb" + str(len(bound)) + "x" + v.encode().hex()
            while var in bound.values():
                var += "x"
        body = translate(args["ph"], operators, free, {**bound, v: var})
        universal = op in ("wal", "wral")
        if restricted:
            body = f"({'if' if universal else 'and'} (mmMember (mmLift {var}) {domain}) {body})"
        return f"({'forall' if universal else 'exists'} mmSet ({var} => {body}))"
    if op not in operators:
        raise ValueError(f"Unworded syntax {op}. Add its projection, type and symbol-table entry.")
    fmt = operators[op]
    fields = {field for _, field, _, _ in string.Formatter().parse(fmt) if field}
    if fields != set(args):
        raise ValueError(f"{op} expects syntax parameters {sorted(args)}, mapping uses {sorted(fields)}")
    return fmt.format(**{k: translate(x, operators, free, bound) for k, x in args.items()})


def declaration(key, hypotheses, conclusion, variables, ops):
    free = {}
    terms = [translate(f["tree"], ops, free, {}) for f in [*hypotheses, conclusion]]
    ordered = dict(variables)
    ordered.update(free)
    binders = [f"({name(k)} : {TYPES[t]})" for k, t in ordered.items() if k in free]
    return key + " : " + " -> ".join(binders + [f"Proof ({t})" for t in terms]) + "."


def run(out, flags, dk):
    env = {**os.environ, "INFORMATH_ROOT": str(INFORMATH)}
    env["LD_LIBRARY_PATH"] = os.pathsep.join([str(LOCAL / "compat/lib/x86_64-linux-gnu"),
        str(LOCAL / "gf/usr/lib"), env.get("LD_LIBRARY_PATH", "")]).rstrip(os.pathsep)
    cmd = [LOCAL / "bin/RunInformath", "-base=" + str(out / "base.dk"),
           "-add-symboltables=" + str(out / "table.dkgf"), *flags, dk]
    proc = subprocess.run(cmd, cwd=out, capture_output=True, text=True, env=env)
    if proc.returncode:
        raise ValueError(f"RunInformath failed on {dk}: {proc.stderr[-2000:]}")
    if proc.stderr.strip():
        with (out / "informath.log").open("a") as f:
            f.write(proc.stderr)
        if re.search(r"(?i)cannot parse|unknown GF|not parsed|no parse|error", proc.stderr):
            raise ValueError("Informath diagnostic: " + proc.stderr[-2000:])
    return proc.stdout


def proof_texts(out, records, ops):
    """Use the same proof-unit reader as Informath's Rocq and Lean projects."""
    proofs = []
    for label, r in records.items():
        if not r.get("steps"):
            continue
        units = []
        for step in r["steps"]:
            term = translate(step["tree"], ops, {}, {})
            unit = {"by": f"{step['id']} {step['rule']}"}
            if step["hyp"]:
                unit.update(unit="hypos", hypos=[["h", "Proof (" + term + ")"]])
            else:
                unit.update(unit="conclusion", prop=term, uses=[step["rule"]],
                            cites=step["premises"])
            units.append(unit)
        proofs.append({"name": label, "steps": units})
    if not proofs:
        return
    path = out / "proof-units.json"
    path.write_text(json.dumps(proofs, indent=2))
    tex = run(out, ["-tactic-proof"], path)
    for label, r in records.items():
        if r.get("steps") and r["disjoint"]:
            header = r"\subsection*{\texttt{" + label.replace("_", r"\_") + "}}"
            pairs = ", ".join(a + " / " + b for a, b in r["disjoint"])
            note = r"Distinct-variable pairs: \texttt{\detokenize{" + pairs + "}}."
            tex = tex.replace(header, header + "\n" + note)
    (out / "proofs.tex").write_text(tex)
    if tex.count(r"\begin{tabular}") != len(proofs):
        raise ValueError("Missing Informath proof table")
    rendered = [line.split(" & ", 2)[1] for line in tex.splitlines()
                if re.match(r"^\d+\. & ", line)]
    steps = [s for r in records.values() for s in r.get("steps", [])]
    for step, line in zip(steps, rendered, strict=True):
        if not line.strip() or line.strip().lower() == "it is obvious.":
            raise ValueError("Informath could not read proof step " + step["rule"])
        step["proof_english"] = line


def readings(project, out, records, syntax_labels, items, source):
    tables = [KIT / "dkgf/base.dkgf"]
    bases = [INFORMATH / "share/baseconstants.dk", KIT / "dkgf/base.dk"]
    for path in sorted((project / "dkgf").glob("*")):
        if path.suffix == ".dkgf" and path not in tables:
            tables.append(path)
        if path.suffix == ".dk" and path not in bases:
            bases.append(path)
    for dest, paths in [("table.dkgf", tables), ("base.dk", bases)]:
        (out / dest).write_text("\n".join(p.read_text() for p in paths))
    audit = run(out, [], out / "table.dkgf")
    (out / "table-check.log").write_text(audit)
    declared = {m[1] for p in bases[1:] for m in re.finditer(r"^(?:def )?([A-Za-z0-9_]+) *:", p.read_text(), re.M)}
    problems = [l for l in audit.splitlines() if l.startswith(("## ARGUMENT OUT OF RANGE:", "## MISMATCHING TYPES:"))
                or (l.startswith("## MISSING IN TABLE: ") and l.rsplit(" ", 1)[-1] in declared)]
    if problems:
        raise ValueError("Informath symbol table check: " + "\n".join(problems))
    ops = json.loads((KIT / "operators.json").read_text())
    extra = project / "operators.local.json"
    if extra.exists():
        ops.update(json.loads(extra.read_text()))
    defs, rows = {}, {}
    for label, r in records.items():
        if label in syntax_labels:
            continue
        key = "mmth" + label.encode().hex()
        defs[key] = declaration(key, r["hypotheses"], r["assertion"], r["variables"], ops)
        rows[key] = r
        for j, step in enumerate(r.get("steps", []), 1):
            step_key = key + "s" + str(j)
            defs[step_key] = declaration(step_key, [], step, r["variables"], ops)
            rows[step_key] = step
    if not defs:
        return {}
    dk = out / "readings.dk"
    dk.write_text("\n".join(defs.values()) + "\n")
    variants = upstream.variants_of(run(out, ["-trees", "-nbest=50", "-godement"], dk).splitlines())
    symbolic = run(out, ["-to-symbolic-latex", "-to-latex-doc"], dk)

    formula = {}
    for line in symbolic.splitlines():
        match = upstream.SYMBOLIC_LABEL.match(line)
        if match and match.group(2):
            formula[match.group(2)] = line[match.end():].strip()
    if set(defs) != set(variants) or set(defs) != set(formula):
        missing = [k for k in defs if not variants.get(k) or not formula.get(k)]
        raise ValueError("Informath output did not align to declarations: " + str(missing[:8]))
    # The reading dialect represents all signatures as declarations. Use the
    # native label and kind in the standalone formula document.
    headings = {}
    for label, r in records.items():
        key = "mmth" + label.encode().hex()
        headings[key] = (label, "Theorem" if r["kind"] == "$p" else "Assertion", r["disjoint"])
        for n, step in enumerate(r.get("steps", []), 1):
            headings[key + "s" + str(n)] = (label + " / " + step["id"], "Proof line", r["disjoint"])
    def native_heading(m):
        label, kind, dvs = headings[m[1]]
        dv = (r" \textit{Distinct-variable pairs} \texttt{\detokenize{" +
              ", ".join(a + " / " + b for a, b in dvs) + "}}. ") if dvs else " "
        return r"\textbf{" + kind + r"} \texttt{\detokenize{" + label + "}}." + dv
    (out / "formulas.tex").write_text(re.sub(r"\\textbf\{Axiom\} \\texttt\{\\detokenize\{(mmth[a-z0-9]+)\}\}\. ", native_heading, symbolic))
    for k, r in rows.items():
        r["english"] = upstream.sentence(variants[k][0])
        r["symbolic"] = formula[k]
        r["dk"] = defs[k]
    proof_texts(out, records, ops)
    for item in items:
        for label in item.get("labels", []):
            k = "mmth" + label.encode().hex()
            a, b = item["span"]
            reading, score = upstream.closest(variants[k], source[a:b])
            item.setdefault("closest", {})[label] = [upstream.sentence(reading), round(score, 3)]
    macros = {}
    for m in re.finditer(r"^\\newcommand\{\\(\w+)\}(?:\[(\d+)\])?\{(.*)\}\s*$", symbolic, re.M):
        macros[m[1]] = [m[3], int(m[2])] if m[2] else m[3]
    return macros
