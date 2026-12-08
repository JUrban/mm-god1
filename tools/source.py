"""Exact character spans in the supplied UTF-8 TeX, including its OCR peculiarities."""
import hashlib
import json
import re
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_project(project):
    config = json.loads((project / "project.json").read_text())
    data = (project / config["source"]).read_bytes()
    if digest(data) != config["sha256"]:
        raise ValueError("Source fingerprint changed. Reconcile the source anchors first.")
    source = data.decode("utf-8")
    begin = source.index(r"\begin{document}") + len(r"\begin{document}")
    end = source.index(r"\end{document}", begin)
    headings = list(re.finditer(r"^\\section\*\{§\s*(\d+)\.\s*([^\n]+)\}\s*$", source, re.M))
    starts = [(0, "Opening text", begin)] + [(int(m[1]), m[2], m.start()) for m in headings]
    if len({n for n, _, _ in starts}) != len(starts):
        raise ValueError("Duplicate section number")
    units = {n: (title, start, stop) for (n, title, start), stop in
             zip(starts, [t[2] for t in starts[1:]] + [end]) if source[start:stop].strip()}
    return config, source, units


def read_items(project, source, units):
    items = []
    for path in sorted((project / "ledger").glob("*.json")):
        items.extend(json.loads(path.read_text()))
    for item in items:
        n, a, b = item["unit"], *item["span"]
        _, start, end = units[n]
        if not (start <= a < b <= end and source[a:b].strip()):
            raise ValueError(f"Invalid span in {item}")
        if digest(source[a:b].encode()) != item["sha256"]:
            raise ValueError(f"Stale text at {a}:{b}")
        kind = item["kind"]
        if kind not in ("definition", "result", "exercise", "proof", "example", "context"):
            raise ValueError(f"Unknown item kind {kind}")
        status = item["status"]
        if status not in ("pending", "checked", "context") or not item["note"].strip():
            raise ValueError(f"Missing disposition or explanation at {a}")
        if (status == "context") != (kind == "context"):
            raise ValueError(f"Use context only for nonmathematical material at {a}")
        if status == "checked" and not item.get("labels"):
            raise ValueError(f"Checked item without a Metamath label at {a}")
        if status == "context" and item.get("labels"):
            raise ValueError(f"Context item has a formalization label at {a}")
    return sorted(items, key=lambda i: (i["span"], i["kind"]))


def gaps(source, unit, items):
    _, cursor, end = unit
    missing = []
    for item in items:
        a, b = item["span"]
        if source[cursor:a].strip():
            missing.append([cursor, a])
        cursor = max(cursor, b)
    if source[cursor:end].strip():
        missing.append([cursor, end])
    return missing
