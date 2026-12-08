"""Check successful alignment and rejection of the failures that invalidate a book build."""
import json
import subprocess
import sys
from fcntl import LOCK_EX, flock
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from native import KIT, assemble, verify
import reading
from reading import translate
from source import read_items, read_project

fixture = KIT / "fixtures/smoke"
out = fixture / "build/current"
with (out.parent / ".lock").open("a") as lock:
    flock(lock, LOCK_EX)
    for flags in ([], ["--complete"]):
        proc = subprocess.run(
            [sys.executable, str(KIT / "tools/project.py"), "--project", str(fixture), "build", *flags],
            capture_output=True, text=True, check=False,
        )
        assert proc.returncode == 2 and "A build is already running" in proc.stderr

index = json.loads((out / "index.json").read_text())
rows = index["assertions"]
assert set(rows) == {"fixture-chain", "fixture-reflex", "fixture-fresh", "df-fixture", "df-ov"}
chain = rows["fixture-chain"]
assert len(chain["hypotheses"]) == 3
assert [s["rule"] for s in chain["steps"]][-2:] == ["ax-mp", "ax-mp"]
assert chain["steps"][-1]["premises"] == ["53", "52"]
assert rows["fixture-fresh"]["disjoint"] == [["ph", "x"]]
assert rows["fixture-reflex"]["steps"][-1]["rule"] == "eqid"
assert rows["df-fixture"]["kind"] == "$a"
assert all(s["english"] and s["symbolic"] for r in rows.values() for s in [r, *r.get("steps", [])])
assert all(i.get("closest") for i in index["items"] if i["status"] == "checked")
assert not index["sections"]["1"]["unreviewed_spans"]
reuse = next(i for i in index["items"] if i.get("labels") == ["df-ov"])
assert "ordered pair" in reuse["closest"]["df-ov"][0]
assert "sufficient" in rows["df-fixture"]["english"]
assert (out / "mathjax.js").is_file()
assert "mmj2 verified every proof." in (out / "mmj2.log").read_text()
assert "Distinct-variable pairs" in (out / "proofs.tex").read_text()
assert "Distinct-variable pairs" in (out / "formulas.tex").read_text()
assert "disjoint variable sets" in (out / "sec01.html").read_text()

# A timed-out annotation search must keep every proof row and native citation.
proof = json.loads((out / "proof-units.json").read_text())[:1]
with TemporaryDirectory() as tmp:
    target = Path(tmp)
    for name in ("base.dk", "table.dkgf"):
        (target / name).symlink_to(out / name)
    run = reading.run
    modes = []

    def simulate_annotation_timeout(directory, flags, source, timeout=None):
        modes.append((flags, timeout))
        if timeout is not None:
            raise subprocess.TimeoutExpired("RunInformath", timeout)
        return run(directory, flags, source)

    with patch.object(reading, "run", simulate_annotation_timeout):
        recovered = reading.proof_document(target, proof, "test")
    assert len(modes) == 2 and modes[0][1] == reading.PROOF_ANNOTATION_SECONDS
    assert "-force-symbolic" not in modes[0][0] and "-force-symbolic" in modes[1][0]
    assert "Retrying with symbolic terms" in (target / "informath.log").read_text()
    with patch.object(reading, "LONG_PROOF_FORMULA", 0):
        assert recovered == reading.proof_document(target, proof, "test")

# The native restricted binders bind the domain guard and the body together.
x = {"var": "x", "type": "setvar"}
as_class = {"op": "cv", "args": {"x": x}}
maps_to = {"op": "cmpt", "args": {"x": x, "A": as_class, "B": as_class}}
ops = json.loads((KIT / "operators.json").read_text())
free = {}
assert translate(maps_to, ops, free, {}) == (
    "(mmMapGraph (x => (mmMember (mmLift x) (mmLift x))) (x => (mmLift x)) (x => (mmLift x)))"
)
assert not free
equal = {"op": "wceq", "args": {"A": as_class, "B": as_class}}
unique = {"op": "wreu", "args": {"x": x, "A": as_class, "ph": equal}}
free = {}
expanded = translate(unique, ops, free, {})
assert "(mmMember (mmLift mmu0x78) (mmLift mmu0x78))" in expanded and not free
assert "(mmEqual (mmLift mmu0x78) (mmLift x))" in expanded
global_unique = {"op": "weu", "args": {"x": x, "ph": equal}}
assert translate(global_unique, ops, free, {}) == (
    "(exists mmSet (x => (and (mmEqual (mmLift x) (mmLift x)) "
    "(forall mmSet (mmu0x78 => (if (mmEqual (mmLift mmu0x78) (mmLift mmu0x78)) "
    "(mmEqual (mmLift mmu0x78) (mmLift x))))))))"
)
assert not free
y = {"var": "y", "type": "setvar"}
y_as_class = {"op": "cv", "args": {"x": y}}
binary_map = {"op": "cmpo", "args": {"x": x, "y": y, "A": y_as_class, "B": as_class, "C": as_class}}
assert translate(binary_map, ops, free, {}) == (
    "(mmBinaryMapGraph (x => y => (and (mmMember (mmLift x) (mmLift y)) "
    "(mmMember (mmLift y) (mmLift x)))) (x => y => (mmLift x)))"
)
assert not free

y_equal = {"op": "wceq", "args": {"A": as_class, "B": y_as_class}}
class_of_pairs = {"op": "copab", "args": {"x": x, "y": y, "ph": y_equal}}
assert translate(class_of_pairs, ops, free, {}) == (
    "(mmPairClassOf (x => y => (mmEqual (mmLift x) (mmLift y))))"
)
diagonal = {"op": "copab", "args": {"x": x, "y": x, "ph": equal}}
assert translate(diagonal, ops, free, {}) == (
    "(mmPairClassOf (x => mmpairsecond => (and (mmEqual (mmLift x) (mmLift mmpairsecond)) "
    "(mmEqual (mmLift x) (mmLift x)))))"
)
at_most_one = {"op": "wmo", "args": {"x": x, "ph": y_equal}}
class_of_sets = {"op": "cab", "args": {"x": y, "ph": at_most_one}}
expanded = translate(class_of_sets, ops, free, {})
assert "(mmClassOf (y => (forall mmSet (x => (forall mmSet (" in expanded
assert "(mmEqual (mmLift mmu1x78) (mmLift y))" in expanded
assert "(mmEqual (mmLift mmu1x78) (mmLift x))" in expanded
assert expanded.count("(") == expanded.count(")")
assert not free
indexed = {"op": "cixp", "args": {"x": x, "A": as_class, "B": as_class}}
assert translate(indexed, ops, free, {}) == (
    "(mmIndexedProduct (x => (mmMember (mmLift x) (mmLift x))) (x => (mmLift x)))"
)
assert not free
indexed_intersection = {"op": "ciin", "args": {"x": x, "A": as_class, "B": as_class}}
assert translate(indexed_intersection, ops, free, {}) == (
    "(mmIndexedIntersection (x => (mmMember (mmLift x) (mmLift x))) (x => (mmLift x)))"
)
assert not free
indexed_union = {"op": "ciun", "args": {"x": x, "A": as_class, "B": as_class}}
assert translate(indexed_union, ops, free, {}) == (
    "(mmIndexedUnion (x => (mmMember (mmLift x) (mmLift x))) (x => (mmLift x)))"
)
assert not free
disjoint_family = {"op": "wdisj", "args": {"x": x, "A": as_class, "B": as_class}}
assert translate(disjoint_family, ops, free, {}) == (
    "(mmDisjointFamily (x => (mmMember (mmLift x) (mmLift x))) (x => (mmLift x)))"
)
assert not free
indexed_sum = {"op": "csu", "args": {"k": x, "A": as_class, "B": as_class}}
assert translate(indexed_sum, ops, free, {}) == "(mmIndexedSum (mmLift x) (x => (mmLift x)))"
assert free == {"x": "setvar"}

free = {}
indexed_numeric_product = {"op": "cprod", "args": {"k": x, "A": as_class, "B": as_class}}
assert translate(indexed_numeric_product, ops, free, {}) == (
    "(mmIndexedNumericProduct (mmLift x) (x => (mmLift x)))"
)
assert free == {"x": "setvar"}

free = {}
constant_class = {"op": "wnfc", "args": {"x": x, "A": as_class}}
assert translate(constant_class, ops, free, {}) == (
    "(forall mmSet (mmnfmember0 => "
    "(if (exists mmSet (x => (mmMember (mmLift mmnfmember0) (mmLift x)))) "
    "(forall mmSet (x => (mmMember (mmLift mmnfmember0) (mmLift x)))))))"
)
assert not free
constant_proposition = {"op": "wnf", "args": {"x": x, "ph": y_equal}}
assert translate(constant_proposition, ops, free, {}) == (
    "(if (exists mmSet (x => (mmEqual (mmLift x) (mmLift y)))) "
    "(forall mmSet (x => (mmEqual (mmLift x) (mmLift y)))))"
)
assert free == {"y": "setvar"}

with TemporaryDirectory() as tmp:
    p = Path(tmp)
    (p / "mm").mkdir()
    for i, (code, message) in enumerate([
        ("unproved $p |- ph $= ? $.", "incomplete proof"),
        ("arbitrary $a |- ph $.", "Unregistered"),
    ]):
        work = p / str(i)
        work.mkdir()
        (p / "mm/bad.mm").write_text(code)
        try:
            assemble(p, work)
        except ValueError as e:
            assert message in str(e), str(e)
        else:
            raise AssertionError("Accepted " + code)
    # The CLI can return zero on failure. Exercise the actual verifier against a bad proof.
    (p / "formal.mm").write_text("$c |- a b $. fact $a |- a $. wrong $p |- b $= fact $.")
    try:
        verify(p)
    except ValueError as e:
        assert "verification failed" in str(e)
    else:
        raise AssertionError("Accepted an invalid proof")
    # Source offsets and their content must still agree.
    (p / "ledger").mkdir()
    config, source, units = read_project(fixture)
    item = dict(index["items"][1], sha256="0" * 64)
    (p / "ledger/bad.json").write_text(json.dumps([item]))
    try:
        read_items(p, source, units)
    except ValueError as e:
        assert "Stale text" in str(e)
    else:
        raise AssertionError("Accepted a stale anchor")
print("Smoke checks passed, including invalid-proof, new-axiom and stale-source controls.")
