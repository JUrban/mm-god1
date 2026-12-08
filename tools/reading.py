"""Project mmj2 syntax trees into Informath's reading dialect and align its output by ID."""
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from native import KIT, LOCAL, ROOT, file_digest

INFORMATH = ROOT / "informath"
SCRIPTS = INFORMATH / "autoformalize/scripts"
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location("informath_readings", SCRIPTS / "build-informal.py")
upstream = importlib.util.module_from_spec(spec)
spec.loader.exec_module(upstream)

ADAPTER_DIGEST = hashlib.sha256(Path(__file__).read_bytes()).digest()
TYPES = {"wff": "Prop", "setvar": "Elem mmSet", "class": "Elem mmClass"}
ENGLISH_ANNOTATIONS = "-max-annotations=8"
RENDER_WORKERS = 4
SYMBOLIC_BATCH_SIZE = 512
# Long nested terms make Informath's lexical annotation search expensive.
# Its symbolic terms still appear inside English sentences and proof lines.
LONG_DECLARATION = 2_000
LONG_PROOF_FORMULA = 1_200
ANNOTATION_ROWS_PER_WORKER = 8_000
PROOF_ANNOTATION_SECONDS = 45
# These adapter versions generated the same reading inputs and document format.
# Their completed, exactly matched readings are reusable.
PREVIOUS_ADAPTER_DIGESTS = (
    "c036249a1c5726294d733d3fc030dd97a079a4a7eb760c980cc503be07febde8",
    "080aab0cc8f3d58637a5b7b780b4998f886e9a1adcf0a9573e6572ed7253f173",
    "1167ae41e8535c2fcc4ea21c74743972d2f41057338ae746f1444a1cc3cbb2eb",
    "94cacc89daed38cb7cd4f259dbf7b68db1d81838434f453987338c4b9ca89d7d",
    "7317270caae90dcfcf488316dfef2adab76e95ca9c52dda5f7e913dee3182220",
    "c91fe4122fe078268260b8a55d403e63639fcccfd500ad3cdfcd5302b00a00c5",
    "d57f91b507b69df0c8e68c902a884e9eaff4fb4d2517208ea2468b9c8fe562f1",
    "143ef39bf1a3f6789955c63cab6293e2340542c68211f3c600eeb6714b692552",
    "d414e64c62268f5566eb3202a358d48c5a022c5ced48ae4cf59b7e9dba7bec7b",
    "77fe6df2bcd287da415804b05697f27aaa2cfbfe198337d2b31ca9e944287a84",
)
# The two builds use the same Informath sources and grammar. The optimized
# build matched the original symbol table and the English, symbolic, and proof
# outputs on the Jordan and short proof fixtures.
OPTIMIZED_INFORMATH_DIGEST = "96bd7efbed60fad927d900c81267e593f676ecdf10c82682e440cc9fbd45d32d"
ORIGINAL_INFORMATH_DIGEST = "33c0802fd0c2530e2b0bfcd7944a39f2afd725666fe0c7e3b8e84015f1a3d4b2"


@lru_cache(maxsize=1024)
def name(v):
    # Preserve common variable names and encode unusual symbols injectively.
    if re.fullmatch("[A-Za-z][A-Za-z0-9]*", v) and not v.startswith("mm") and v not in (
            "if", "def", "Type", "Set", "Prop", "Proof", "Elem", "thm", "injective"):
        return v
    return "mmv" + v.encode().hex()


@lru_cache(maxsize=1024)
def operator_template(template):
    parts = tuple(re.split(r"\{([^{}]+)\}", template))
    return frozenset(parts[1::2]), parts


def translate(node, operators, free, bound):
    if "var" in node:
        v = node["var"]
        if v not in bound:
            free[v] = node["type"]
        return bound.get(v, name(v))
    op, args = node["op"], node["args"]
    if op == "co":
        operator = args["F"]
        if operator.get("op") == "cbc":
            upper = translate(args["A"], operators, free, bound)
            lower = translate(args["B"], operators, free, bound)
            return f"(godBinomialValue {upper} {lower})"
        if operator.get("op") == "cfv":
            operation = operator["args"]["F"]
            structure = operator["args"]["A"]
            if operation.get("op") == "cmg" and structure.get("op") == "cfv":
                if structure["args"]["F"].get("op") == "cmgp":
                    ring = translate(structure["args"]["A"], operators, free, bound)
                    exponent = translate(args["A"], operators, free, bound)
                    base = translate(args["B"], operators, free, bound)
                    return f"(godRingPower {ring} {base} {exponent})"
    if op in ("csu", "cprod"):
        index = args["k"]["var"]
        var = name(index)
        # The finite enumeration substitutes the index in the term.
        domain = translate(args["A"], operators, free, bound)
        body = translate(args["B"], operators, free, {**bound, index: var})
        aggregate = "mmIndexedSum" if op == "csu" else "mmIndexedNumericProduct"
        return f"({aggregate} {domain} ({var} => {body}))"
    if op == "copab":
        x, y = args["x"]["var"], args["y"]["var"]
        left, right = name(x), name(y)
        if x == y:
            right = "mmpairsecond"
            body = translate(args["ph"], operators, free, {**bound, x: left})
            diagonal = f"(mmEqual (mmLift {left}) (mmLift {right}))"
            body = f"(and {diagonal} {body})"
        else:
            body = translate(args["ph"], operators, free, {**bound, x: left, y: right})
        return f"(mmPairClassOf ({left} => {right} => {body}))"
    if op == "cmpo":
        x, y = args["x"]["var"], args["y"]["var"]
        left, right = name(x), name(y)
        inside = {**bound, x: left, y: right}
        domain_x = translate(args["A"], operators, free, inside)
        domain_y = translate(args["B"], operators, free, inside)
        body = translate(args["C"], operators, free, inside)
        guard = f"(and (mmMember (mmLift {left}) {domain_x}) (mmMember (mmLift {right}) {domain_y}))"
        if x == y:
            key = f"(mmPair (mmLift {left}) (mmLift {left}))"
            return f"(mmMapGraph ({left} => {guard}) ({left} => {key}) ({left} => {body}))"
        return f"(mmBinaryMapGraph ({left} => {right} => {guard}) ({left} => {right} => {body}))"
    if op == "csb":
        index = args["x"]["var"]
        var = name(index)
        replacement = translate(args["A"], operators, free, bound)
        body = translate(args["B"], operators, free, {**bound, index: var})
        return f"(godClassSubstitution {replacement} ({var} => {body}))"
    if op in ("wnf", "wnfc"):
        index = args["x"]["var"]
        var = name(index)
        inside = {**bound, index: var}
        if op == "wnf":
            body = translate(args["ph"], operators, free, inside)
        else:
            # A class is independent of the index when each membership is.
            member = f"mmnfmember{len(bound)}"
            collection = translate(args["A"], operators, free, inside)
            body = f"(mmMember (mmLift {member}) {collection})"
        constant = f"(if (exists mmSet ({var} => {body})) (forall mmSet ({var} => {body})))"
        return constant if op == "wnf" else f"(forall mmSet ({member} => {constant}))"
    if op in ("wal", "wex", "weu", "wral", "wrex", "wreu", "wmo", "wrmo", "cmpt", "crio", "cab", "crab", "cixp", "ciin", "ciun", "wdisj"):
        v = args["x"]["var"]
        var = name(v)
        # The native definitions bind the index in the membership guard too.
        inside = {**bound, v: var}
        domain = translate(args["A"], operators, free, inside) if "A" in args else None
        member = f"(mmMember (mmLift {var}) {domain})"
        body_tree = args["B"] if op in ("cmpt", "cixp", "ciin", "ciun", "wdisj") else args["ph"]
        body = translate(body_tree, operators, free, inside)
        if op == "cixp":
            return f"(mmIndexedProduct ({var} => {member}) ({var} => {body}))"
        if op == "ciin":
            return f"(mmIndexedIntersection ({var} => {member}) ({var} => {body}))"
        if op == "ciun":
            return f"(mmIndexedUnion ({var} => {member}) ({var} => {body}))"
        if op == "wdisj":
            return f"(mmDisjointFamily ({var} => {member}) ({var} => {body}))"
        if op == "cmpt":
            if re.search(rf"\b{re.escape(var)}\b", domain):
                return f"(mmMapGraph ({var} => {member}) ({var} => (mmLift {var})) ({var} => {body}))"
            return f"(mmMapsTo {domain} ({var} => {body}))"
        if op == "crio":
            return f"(mmDescribe ({var} => (and {member} {body})))"
        if op in ("cab", "crab"):
            predicate = f"(and {member} {body})" if domain is not None else body
            return f"(mmClassOf ({var} => {predicate}))"
        if op in ("weu", "wreu", "wmo", "wrmo"):
            other = "mmu" + str(len(bound)) + "x" + v.encode().hex()
            while other in bound.values():
                other += "x"
            other_scope = {**bound, v: other}
            competing = translate(body_tree, operators, free, other_scope)
            equal = f"(mmEqual (mmLift {other}) (mmLift {var}))"
            if op == "wmo":
                unique = f"(forall mmSet ({other} => (if (and {body} {competing}) {equal})))"
                return f"(forall mmSet ({var} => {unique}))"
            if op == "weu":
                unique = f"(forall mmSet ({other} => (if {competing} {equal})))"
                return f"(exists mmSet ({var} => (and {body} {unique})))"
            other_domain = translate(args["A"], operators, free, other_scope)
            candidate = f"(mmMember (mmLift {other}) {other_domain})"
            unique = f"(forall mmSet ({other} => (if (and {candidate} {competing}) {equal})))"
            if op == "wrmo":
                return f"(forall mmSet ({var} => (if (and {member} {body}) {unique})))"
            return f"(exists mmSet ({var} => (and (and {member} {body}) {unique})))"
        universal = op in ("wal", "wral")
        if domain is not None:
            body = f"({'if' if universal else 'and'} {member} {body})"
        return f"({'forall' if universal else 'exists'} mmSet ({var} => {body}))"
    if op not in operators:
        raise ValueError(f"Unworded syntax {op}. Add its projection, type and symbol-table entry.")
    template = operators[op]
    fields, parts = operator_template(template)
    if fields != args.keys():
        raise ValueError(f"{op} expects syntax parameters {sorted(args)}, mapping uses {sorted(fields)}")
    if not fields:
        return template
    values = {k: translate(x, operators, free, bound) for k, x in args.items()}
    result = list(parts)
    result[1::2] = (values[key] for key in parts[1::2])
    return "".join(result)


def declaration(key, hypotheses, conclusion, variables, ops):
    return declaration_with_term(key, hypotheses, conclusion, variables, ops)[0]


def declaration_with_term(key, hypotheses, conclusion, variables, ops):
    free = {}
    terms = [translate(f["tree"], ops, free, {}) for f in [*hypotheses, conclusion]]
    ordered = dict(variables)
    ordered.update(free)
    binders = [f"({name(k)} : {TYPES[t]})" for k, t in ordered.items() if k in free]
    signature = key + " : " + " -> ".join(binders + [f"Proof ({t})" for t in terms]) + "."
    return signature, terms[-1]


def run(out, flags, dk, timeout=None):
    env = {**os.environ, "INFORMATH_ROOT": str(INFORMATH)}
    env["LD_LIBRARY_PATH"] = os.pathsep.join([str(LOCAL / "compat/lib/x86_64-linux-gnu"),
        str(LOCAL / "gf/usr/lib"), env.get("LD_LIBRARY_PATH", "")]).rstrip(os.pathsep)
    cmd = [LOCAL / "bin/RunInformath", "-base=" + str(out / "base.dk"),
           "-add-symboltables=" + str(out / "table.dkgf"), *flags, dk]
    proc = subprocess.run(cmd, cwd=out, capture_output=True, text=True, env=env, timeout=timeout)
    if proc.returncode:
        raise ValueError(f"RunInformath failed on {dk}: {proc.stderr[-2000:]}")
    if proc.stderr.strip():
        with (out / "informath.log").open("a") as f:
            f.write(proc.stderr)
        if re.search(r"(?i)cannot parse|unknown GF|not parsed|no parse|error", proc.stderr):
            raise ValueError("Informath diagnostic: " + proc.stderr[-2000:])
    return proc.stdout


def proof_heading(label):
    return r"\subsection*{\texttt{" + label.replace("_", r"\_") + "}}"


def english_variants(out, declarations, renderer, previous_renderer=None):
    """Enumerate readings in independent batches, retaining candidate order."""
    flags = ["-trees", "-nbest=50", "-godement", ENGLISH_ANNOTATIONS]
    cached = load_render_cache(out, "english", previous_renderer or renderer)
    variants = {}
    groups = {False: [], True: []}
    for key, term in declarations.items():
        previous = cached.get(key)
        if isinstance(previous, list) and len(previous) == 2 and previous[0] == term:
            variants[key] = previous[1]
        else:
            groups[len(term) >= LONG_DECLARATION].append((key, term))
    workers = min(RENDER_WORKERS, sum(map(len, groups.values())), os.cpu_count() or 1)
    with TemporaryDirectory(dir=out) as temp:
        batches = []
        for symbolic, entries in groups.items():
            for index in range(min(workers, len(entries))):
                batch = entries[index::workers]
                batch_path = Path(temp) / f"english-{symbolic}-{index}.dk"
                batch_path.write_text("\n".join(term for _, term in batch) + "\n")
                batch_flags = [*flags, "-force-symbolic"] if symbolic else flags
                batches.append((batch_path, {key for key, _ in batch}, batch_flags))
        if batches:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                results = pool.map(lambda batch: run(out, batch[2], batch[0]), batches)
                for (_, keys, _), result in zip(batches, results, strict=True):
                    readings = upstream.variants_of(result.splitlines())
                    if readings.keys() != keys:
                        raise ValueError("Informath English batch did not align to its declarations")
                    variants.update(readings)
    ordered = {key: variants[key] for key in declarations}
    save_render_cache(out, "english", renderer,
                      {key: [declarations[key], readings] for key, readings in ordered.items()})
    return ordered


LATEX_TEXT_TOKEN = re.compile(r"\\(?:[$_]|detokenize\{[^}]*\})|[$_]")
PROOF_ROW = re.compile(r"^\d+\. & (.*) & (\\texttt\{.*\} \\\\)$")
VERBATIM_ESCAPES = str.maketrans({**{c: "\\" + c for c in "_&#%${}"},
                                "\\": r"\textbackslash{}"})


def escape_symbolic_text(line):
    """Apply Informath's document-mode escaping to one symbolic line."""
    math = False
    parts = []
    start = 0
    for token in LATEX_TEXT_TOKEN.finditer(line):
        parts.append(line[start:token.start()])
        entry = token[0]
        if entry == "$":
            math = not math
        parts.append(r"\_" if entry == "_" and not math else entry)
        start = token.end()
    parts.append(line[start:])
    return "".join(parts)


def symbolic_document(out, declarations, renderer=None, previous_renderer=None):
    """Render each signature once and attach its reading to every native label."""
    flags = ["-to-symbolic-latex"]
    by_signature = {}
    signature_of = {}
    representatives = {}
    for key, declaration in declarations.items():
        name, signature = declaration.split(" : ", 1)
        if name != key:
            raise ValueError("Symbolic input label did not match " + key)
        owner = by_signature.setdefault(signature, key)
        representatives[key] = owner
        signature_of[key] = signature
    cached = load_render_cache(out, "symbolic", previous_renderer or renderer) if renderer else {}
    old_lines = cached.get("lines", {})
    preamble, ending = cached.get("preamble"), cached.get("ending")
    lines = {key: old_lines[signature] for signature, key in by_signature.items()
             if signature in old_lines}
    entries = [key for key in by_signature.values() if key not in lines]
    if previous_renderer and cached and not entries:
        entries = [next(iter(by_signature.values()))]
    if entries:
        header, closing, new_lines = render_symbolic_lines(out, flags, declarations, entries)
        if previous_renderer and cached and (closing != ending or not extends_macros(preamble, header)):
            return symbolic_document(out, declarations, renderer)
        preamble, ending = header, closing
        lines.update(new_lines)

    if renderer:
        save_render_cache(out, "symbolic", renderer, {
            "preamble": preamble, "ending": ending,
            "lines": {signature_of[key]: line for key, line in lines.items()},
        })

    def line_for(key):
        head, tail = lines[representatives[key]]
        return head + key + tail

    return preamble + "\n\n".join(map(line_for, declarations)) + ending


def render_symbolic_lines(out, flags, declarations, entries):
    workers = min(RENDER_WORKERS, len(entries), os.cpu_count() or 1)
    batch_count = max(workers, (len(entries) + SYMBOLIC_BATCH_SIZE - 1) // SYMBOLIC_BATCH_SIZE)
    ordered = sorted(entries, key=lambda key: len(declarations[key]), reverse=True)
    lines = {}
    with TemporaryDirectory(dir=out) as temp:
        # Request Informath's full macros once. Its document mode runs a
        # quadratic duplicate scan, so render large batches in line mode.
        probe = Path(temp) / "preamble.dk"
        probe.write_text(declarations[entries[0]] + "\n")
        document = run(out, [*flags, "-to-latex-doc"], probe)
        begin = re.search(r"(?m)^\\textbf\{Axiom\}", document)
        end = document.rfind("\n\\end{document}")
        if not begin or end < begin.end():
            raise ValueError("Informath did not return a complete symbolic document")
        preamble, ending = document[:begin.start()], document[end:]

        batches = []
        for index in range(batch_count):
            batch = Path(temp) / f"{index}.dk"
            keys = ordered[index::batch_count]
            batch.write_text("\n".join(declarations[key] for key in keys) + "\n")
            batches.append((batch, keys))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            responses = pool.map(lambda batch: run(out, flags, batch[0]), batches)
            for (_, keys), rendered in zip(batches, responses, strict=True):
                actual = [line for line in rendered.splitlines() if line.strip()]
                for key, line in zip(keys, actual, strict=True):
                    match = upstream.SYMBOLIC_LABEL.match(line)
                    if not match or match[2] != key:
                        raise ValueError("Informath symbolic batch did not align to " + key)
                    escaped = escape_symbolic_text(line)
                    label_end = match.end(2)
                    label_start = match.start(2)
                    lines[key] = (escaped[:label_start], escaped[label_end:])

        head, tail = lines[entries[0]]
        if head + entries[0] + tail != document[begin.start():end]:
            raise ValueError("Informath symbolic line and document modes disagreed")
    return preamble, ending, lines


def renderer_inputs(out):
    files = [out / "base.dk", out / "table.dkgf", LOCAL / "bin/RunInformath"]
    files.extend(path for path in sorted((INFORMATH / "share").iterdir())
                 if path.is_file() and path.suffix in (".dk", ".dkgf", ".pgf"))
    return tuple(bytes.fromhex(file_digest(path)) for path in files)


def renderer_fingerprint(inputs, adapter_digest=ADAPTER_DIGEST):
    digest = hashlib.sha256()
    digest.update(adapter_digest)
    for value in inputs:
        digest.update(value)
    digest.update(os.environ.get("LD_LIBRARY_PATH", "").encode())
    return digest.hexdigest()


def renderer_key(out):
    return renderer_fingerprint(renderer_inputs(out))


def compatible_previous_renderer(out):
    """Return compatible cache fingerprints for declarations and for proofs."""
    previous = (out.parent / "current").resolve()
    try:
        old_base, new_base = [p.read_text() for p in (previous / "base.dk", out / "base.dk")]
        old_table, new_table = [p.read_text() for p in (previous / "table.dkgf", out / "table.dkgf")]
        manifest = json.loads((previous / "symbolic-render.json").read_text())
    except (OSError, ValueError):
        return None, None
    prior = manifest.get("renderer") if isinstance(manifest, dict) else None
    inputs = renderer_inputs(previous)
    same_adapter = renderer_fingerprint(inputs)
    compatible_inputs = [inputs]
    if inputs[2].hex() == OPTIMIZED_INFORMATH_DIGEST:
        compatible_inputs.append((*inputs[:2], bytes.fromhex(ORIGINAL_INFORMATH_DIGEST), *inputs[3:]))
    adapter_digests = [ADAPTER_DIGEST, *(bytes.fromhex(value) for value in PREVIOUS_ADAPTER_DIGESTS)]
    if not any(prior == renderer_fingerprint(valid_inputs, adapter)
               for valid_inputs in compatible_inputs for adapter in adapter_digests):
        return None, None
    if (old_base, old_table) == (new_base, new_table):
        cached = prior if prior != same_adapter else None
        return cached, cached
    if not (old_base.endswith("\n") and old_table.endswith("\n")
            and new_base.startswith(old_base) and new_table.startswith(old_table)):
        return None, None
    declarations = [line for line in new_base[len(old_base):].splitlines() if line.strip()]
    entries = [line for line in new_table[len(old_table):].splitlines() if line.strip()]
    constant = r"(god[A-Za-z0-9_]+)\s*:"
    types = [re.fullmatch(constant + r"\s*(?:(?:Elem mm(?:Class|Set)|Prop) -> )*(?:Elem mm(?:Class|Set)|Prop)\.", line)
             for line in declarations]
    symbols = [re.fullmatch(constant + r'\s*(?:"([^"\\|$]+)"\s*\|\s*)?\$[^$|]+\$', line)
               for line in entries]
    if not types or not all(types) or not all(symbols):
        return None, None
    names = [match[1] for match in types]
    if names != [match[1] for match in symbols] or len(names) != len(set(names)):
        return None, None
    for declaration, symbol in zip(declarations, symbols, strict=True):
        phrase = symbol[2]
        if phrase is None:
            continue
        arity = declaration.count(" -> ")
        if not set(re.findall(r"#(\d+)", phrase)) <= {str(i) for i in range(1, arity + 1)}:
            return None, None
    previous_names = set(re.findall(r"\b[A-Za-z][A-Za-z0-9_]*\b", old_base + old_table))
    for path in (INFORMATH / "share").iterdir():
        if path.suffix in (".dk", ".dkgf"):
            previous_names.update(re.findall(r"\b[A-Za-z][A-Za-z0-9_]*\b", path.read_text()))
    if previous_names.intersection(names):
        return None, None
    # Readings of identical proof inputs remain valid after adding independent
    # vocabulary. Informath selects the argument profile by constant name, so
    # a new English abbreviation only affects occurrences of its new constant.
    # The caller checks the old LaTeX macros against the new ones.
    return prior, prior


def extends_macros(old, new):
    """Check the new LaTeX preamble preserves every cached macro and document option."""
    def parts(header):
        macros, other = {}, []
        for line in header.splitlines():
            match = re.match(r"^\\newcommand\{(\\[A-Za-z]+)\}", line)
            if match:
                macros[match[1]] = line
            else:
                other.append(line)
        return macros, other

    old_macros, old_options = parts(old)
    new_macros, new_options = parts(new)
    return old_options == new_options and old_macros.items() <= new_macros.items()


def load_render_cache(out, name, renderer):
    previous = (out.parent / "current").resolve()
    try:
        manifest = json.loads((previous / f"{name}-render.json").read_text())
        if manifest["renderer"] != renderer:
            return {}
        data = (previous / f"{name}-cache.json").read_bytes()
        if hashlib.sha256(data).hexdigest() == manifest["cache"]:
            return json.loads(data)
    except (OSError, KeyError, ValueError, TypeError):
        pass
    return {}


def save_render_cache(out, name, renderer, entries):
    data = json.dumps(entries, ensure_ascii=False).encode()
    (out / f"{name}-cache.json").write_bytes(data)
    (out / f"{name}-render.json").write_text(json.dumps({
        "renderer": renderer, "cache": hashlib.sha256(data).hexdigest(),
    }) + "\n")


def proof_parts(latex):
    body, marker, tail = latex.partition(r"\end{document}")
    if not marker or tail.strip():
        raise ValueError("Informath did not return a complete proof document")
    preamble, *sections = re.split(r"(?m)(?=^\\subsection\*\{)", body)
    return preamble, sections, marker + tail


def previous_proof_tables(out, renderer, proofs):
    """Reuse a checked reading only when its complete Informath input matches."""
    previous = (out.parent / "current").resolve()
    try:
        manifest = json.loads((previous / "proof-render.json").read_text())
        if manifest["renderer"] != renderer:
            return None, {}, None
        inputs = (previous / "proof-units.json").read_bytes()
        if hashlib.sha256(inputs).hexdigest() != manifest["units"]:
            return None, {}, None
        latex = (previous / "proofs.tex").read_bytes()
        if hashlib.sha256(latex).hexdigest() != manifest["latex"]:
            return None, {}, None
        preamble, sections, ending = proof_parts(latex.decode())
        del latex
        requested = {proof["name"]: proof for proof in proofs}
        tables = {}
        for old, section in zip(json.loads(inputs), sections, strict=True):
            label = old["name"]
            if old != requested.get(label):
                continue
            heading, _, rest = section.partition("\n")
            if heading != proof_heading(label):
                raise ValueError("Cached proof table has a different heading")
            if rest.startswith(r"Distinct-variable pairs: \texttt{"):
                rest = rest.split("\n", 1)[1]
            tables[label] = heading + "\n" + rest
        return preamble, tables, ending
    except (OSError, ValueError, KeyError, IndexError, TypeError):
        return None, {}, None


def proof_document(out, proofs, renderer, previous_renderer=None):
    """Render independent Informath proof tables and restore declaration order."""
    preamble, tables, ending = previous_proof_tables(out, previous_renderer or renderer, proofs)
    missing = [proof for proof in proofs if proof["name"] not in tables]
    previous_header = (preamble, ending) if previous_renderer and preamble is not None else None
    if previous_header:
        preamble, ending = None, None
        if not missing:
            missing = proofs[:1]
    if not missing:
        return preamble + "".join(tables[p["name"]] for p in proofs) + ending
    workers = min(RENDER_WORKERS, len(missing), os.cpu_count() or 1)
    pending_rows = sum(len(proof["steps"]) for proof in missing)
    with (out / "informath.log").open("a") as log:
        log.write(f"Reused {len(proofs) - len(missing)} proof tables. "
                  f"Rendering {len(missing)} tables with {pending_rows} rows on {workers} workers.\n")
    symbolic_workload = pending_rows > workers * ANNOTATION_ROWS_PER_WORKER
    if symbolic_workload:
        with (out / "informath.log").open("a") as log:
            log.write(f"Rendering {pending_rows} pending proof rows with symbolic terms.\n")

    def render(batch):
        batch_path, entries, symbolic = batch
        batch_path.write_text(json.dumps(entries))
        flags = ["-tactic-proof", ENGLISH_ANNOTATIONS]
        if not symbolic:
            try:
                return run(out, flags, batch_path, timeout=PROOF_ANNOTATION_SECONDS)
            except subprocess.TimeoutExpired:
                with (out / "informath.log").open("a") as log:
                    log.write(f"Proof annotation search exceeded {PROOF_ANNOTATION_SECONDS} seconds "
                              f"for {len(entries)} tables. Retrying with symbolic terms.\n")
        return run(out, [*flags, "-mathcore", "-force-symbolic"], batch_path)

    weighted = {False: [], True: []}
    unique = {False: set(), True: set()}
    originals, keys_by_proof, sections_by_name, rendered_rows = {}, {}, {}, {}
    for proof in missing:
        sizes = [len(step["prop"]) for step in proof["steps"] if "prop" in step]
        sizes.extend(len(term) for step in proof["steps"] for _, term in step.get("hypos", []))
        symbolic = symbolic_workload or max(sizes, default=0) >= LONG_PROOF_FORMULA
        label = proof["name"]
        originals[label] = proof
        keys = []
        selected = []
        for index, step in enumerate(proof["steps"]):
            # Informath reads a tactic row independently. The final "by"
            # column is literal metadata and does not affect its wording.
            key = (symbolic, json.dumps({k: v for k, v in step.items() if k != "by"},
                                        sort_keys=True, separators=(",", ":")))
            keys.append(key)
            if index == 0 or key not in unique[symbolic]:
                selected.append((key, step))
                unique[symbolic].add(key)
        keys_by_proof[label] = (keys, [key for key, _ in selected])
        steps = [step for _, step in selected]
        cost = sum(len(step.get("prop", "")) ** 2 +
                   sum(len(term) ** 2 for _, term in step.get("hypos", [])) for step in steps)
        weighted[symbolic].append((cost, {"name": label, "steps": steps}))

    groups = []
    for symbolic, proofs_by_weight in weighted.items():
        count = min(workers, len(proofs_by_weight))
        entries = [[] for _ in range(count)]
        loads = [0] * count
        for cost, proof in sorted(proofs_by_weight, key=lambda item: item[0], reverse=True):
            group = min(range(count), key=loads.__getitem__)
            entries[group].append(proof)
            loads[group] += cost
        groups.extend((group, symbolic) for group in entries)

    with TemporaryDirectory(dir=out) as temp:
        batches = [(Path(temp) / f"{i}.json", entries, symbolic)
                   for i, (entries, symbolic) in enumerate(groups)]
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for (_, entries, _), latex in zip(batches, pool.map(render, batches), strict=True):
                header, sections, closing = proof_parts(latex)
                if preamble is None:
                    preamble, ending = header, closing
                elif (header, closing) != (preamble, ending):
                    raise ValueError("Informath proof tables have inconsistent symbol tables")
                for entry, section in zip(entries, sections, strict=True):
                    label = entry["name"]
                    if section.splitlines()[0] != proof_heading(label):
                        raise ValueError("Informath proof table did not align to " + label)
                    lines = section.splitlines(keepends=True)
                    rows = [(index, match) for index, line in enumerate(lines)
                            if (match := PROOF_ROW.fullmatch(line.rstrip("\n")))]
                    keys, selected = keys_by_proof[label]
                    for (index, match), key, step in zip(rows, selected, entry["steps"], strict=True):
                        expected = r"\texttt{" + step["by"].translate(VERBATIM_ESCAPES) + r"} \\"
                        if match[2] != expected or match[1] != rendered_rows.setdefault(key, match[1]):
                            raise ValueError("Informath proof row did not align to " + step["by"])
                    if [index for index, _ in rows] != list(range(rows[0][0], rows[-1][0]+1)):
                        raise ValueError("Informath proof rows were not consecutive")
                    sections_by_name[label] = ("".join(lines[:rows[0][0]]), "".join(lines[rows[-1][0]+1:]))

    if previous_header and (ending != previous_header[1] or not extends_macros(previous_header[0], preamble)):
        return proof_document(out, proofs, renderer)
    for label, (head, tail) in sections_by_name.items():
        keys, _ = keys_by_proof[label]
        rows = []
        for index, (key, step) in enumerate(zip(keys, originals[label]["steps"], strict=True), 1):
            by = step["by"].translate(VERBATIM_ESCAPES)
            rows.append(f"{index}. & {rendered_rows[key]} & \\texttt{{{by}}} \\\\\n")
        tables[label] = head + "".join(rows) + tail
    return preamble + "".join(tables[p["name"]] for p in proofs) + ending


def proof_texts(out, records, proofs, renderer, previous_renderer=None):
    """Use the same proof-unit reader as Informath's Rocq and Lean projects."""
    if not proofs:
        return
    path = out / "proof-units.json"
    with path.open("w") as handle:
        json.dump(proofs, handle, indent=2)
    tex = proof_document(out, proofs, renderer, previous_renderer)
    notes = {}
    for label, r in records.items():
        if r.get("steps") and r["disjoint"]:
            header = proof_heading(label)
            pairs = ", ".join(a + " / " + b for a, b in r["disjoint"])
            note = r"Distinct-variable pairs: \texttt{\detokenize{" + pairs + "}}."
            notes[header] = header + "\n" + note
    tex = re.sub(r"(?m)^\\subsection\*\{\\texttt\{[^}\n]+\}\}$",
                 lambda match: notes.get(match[0], match[0]), tex)
    rendered_path = out / "proofs.tex"
    rendered_path.write_text(tex)
    if tex.count(r"\begin{tabular}") != len(proofs):
        raise ValueError("Missing Informath proof table")
    rendered = (match[1] for match in re.finditer(r"(?m)^\d+\. & (.*?) & ", tex))
    steps = (step for r in records.values() for step in r.get("steps", []))
    for step, line in zip(steps, rendered, strict=True):
        if not line.strip() or line.strip().lower() == "it is obvious.":
            raise ValueError("Informath could not read proof step " + step["rule"])
        step["proof_english"] = line
    (out / "proof-render.json").write_text(json.dumps({
        "renderer": renderer,
        "units": file_digest(path),
        "latex": file_digest(rendered_path),
    }) + "\n")


def prepare_readings(project, out):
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


def write_symbolic_formulas(path, symbolic, records):
    heading = re.compile(r"\\textbf\{Axiom\} \\texttt\{\\detokenize\{mmth([a-f0-9]+)(?:s([0-9]+))?\}\}\. ")
    macro = re.compile(r"^\\newcommand\{\\(\w+)\}(?:\[(\d+)\])?\{(.*)\}\s*$")
    formula, macros = {}, {}

    def native_heading(match):
        label = bytes.fromhex(match[1]).decode()
        record = records[label]
        if match[2] is None:
            kind = "Theorem" if record["kind"] == "$p" else "Assertion"
        else:
            kind = "Proof line"
            label += " / " + record["steps"][int(match[2]) - 1]["id"]
        dvs = record["disjoint"]
        dv = (r" \textit{Distinct-variable pairs} \texttt{\detokenize{" +
              ", ".join(a + " / " + b for a, b in dvs) + "}}. ") if dvs else " "
        return r"\textbf{" + kind + r"} \texttt{\detokenize{" + label + "}}." + dv

    with path.open("w") as handle:
        start = 0
        while start < len(symbolic):
            end = symbolic.find("\n", start)
            end = len(symbolic) if end == -1 else end + 1
            line = symbolic[start:end]
            match = upstream.SYMBOLIC_LABEL.match(line)
            if match and match[2]:
                formula[match[2]] = line[match.end():].strip()
            elif match := macro.match(line):
                macros[match[1]] = [match[3], int(match[2])] if match[2] else match[3]
            handle.write(heading.sub(native_heading, line))
            start = end
    return formula, macros


def readings(project, out, records, syntax_labels, items, source):
    ops = json.loads((KIT / "operators.json").read_text())
    extra = project / "operators.local.json"
    if extra.exists():
        ops.update(json.loads(extra.read_text()))
    defs, rows = {}, {}
    proofs = []
    assertion_keys = {}
    for label, r in records.items():
        if label in syntax_labels:
            continue
        key = "mmth" + label.encode().hex()
        assertion_keys[label] = key
        defs[key] = declaration(key, r["hypotheses"], r["assertion"], r["variables"], ops)
        rows[key] = r
        units = []
        for j, step in enumerate(r.get("steps", []), 1):
            step_key = key + "s" + str(j)
            defs[step_key], term = declaration_with_term(step_key, [], step, r["variables"], ops)
            rows[step_key] = step
            unit = {"by": f"{step['id']} {step['rule']}"}
            if step["hyp"]:
                unit.update(unit="hypos", hypos=[["h", "Proof (" + term + ")"]])
            else:
                unit.update(unit="conclusion", prop=term, uses=[step["rule"]],
                            cites=step["premises"])
            units.append(unit)
        if units:
            proofs.append({"name": label, "steps": units})
    if not defs:
        return {}
    dk = out / "readings.dk"
    with dk.open("w") as handle:
        handle.writelines(declaration + "\n" for declaration in defs.values())
    # Compare candidate wordings only for book-facing assertions. The proof
    # renderer already generates an English reading for each proof line.
    assertions_dk = out / "assertions.dk"
    assertion_declarations = {key: defs[key] for key in assertion_keys.values()}
    assertions_dk.write_text("\n".join(assertion_declarations.values()) + "\n")
    # Informath keeps both verbal and symbolic endpoints within this bound.
    # Restrict combinations within a formula before generating wording variants.
    renderer = renderer_key(out)
    previous_renderer, previous_proof_renderer = compatible_previous_renderer(out)
    variants = english_variants(out, assertion_declarations, renderer, previous_renderer)
    symbolic = symbolic_document(out, defs, renderer, previous_renderer)
    # Use the native labels in the standalone document and extract the same
    # formula bodies for the index without copying the whole document again.
    formula, macros = write_symbolic_formulas(out / "formulas.tex", symbolic, records)
    del symbolic
    if set(assertion_keys.values()) != set(variants) or set(defs) != set(formula):
        misaligned = (set(assertion_keys.values()) ^ set(variants)) | (set(defs) ^ set(formula))
        raise ValueError("Informath output did not align to declarations: " + str(sorted(misaligned)[:8]))
    proof_texts(out, records, proofs, renderer, previous_proof_renderer)
    for k, r in rows.items():
        r["english"] = upstream.sentence(variants[k][0]) if k in variants else r["proof_english"]
        r["symbolic"] = formula[k]
        r["dk"] = defs[k]
    for item in items:
        for label in item.get("labels", []):
            k = assertion_keys[label]
            a, b = item["span"]
            reading, score = upstream.closest(variants[k], source[a:b])
            item.setdefault("closest", {})[label] = [upstream.sentence(reading), round(score, 3)]
    return macros
