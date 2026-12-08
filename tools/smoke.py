"""Check successful alignment and rejection of the failures that invalidate a book build."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from native import KIT, assemble, verify
from source import read_items, read_project

fixture = KIT / "fixtures/smoke"
out = fixture / "build/current"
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
