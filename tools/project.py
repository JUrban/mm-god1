#!/usr/bin/env python3
"""Build and audit the Godement Metamath + Informath project or an isolated fixture."""
import argparse
import json
import os
import sys
import tempfile
from pathlib import Path
from native import KIT, assemble, check_defs, export, verify
from pages import publish
from reading import readings
from source import digest, read_items, read_project


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--project", type=Path, default=KIT)
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("units")
    span = sub.add_parser("anchor")
    group = span.add_mutually_exclusive_group(required=True)
    group.add_argument("--lines", nargs=2, type=int, metavar=("FIRST", "LAST"))
    group.add_argument("--chars", nargs=2, type=int, metavar=("START", "END"))
    build = sub.add_parser("build")
    build.add_argument("--complete", action="store_true")
    args = parser.parse_args()
    project = args.project.resolve()
    config, source, units = read_project(project)
    if args.cmd == "units":
        for n, (title, start, end) in units.items():
            print(f"{n:02}\t{start}:{end}\t{title}")
        return
    if args.cmd == "anchor":
        if args.lines:
            lines = source.splitlines(keepends=True)
            first, last = args.lines
            if not 1 <= first <= last <= len(lines):
                parser.error("Invalid line range")
            a, b = len("".join(lines[:first-1])), len("".join(lines[:last]))
        else:
            a, b = args.chars
        n = next((n for n, (_, start, end) in units.items() if start <= a < b <= end), None)
        if n is None:
            parser.error("Anchor must fit in one source unit")
        print(json.dumps({"unit": n, "span": [a, b], "sha256": digest(source[a:b].encode())}))
        print(source[a:b])
        return

    items = read_items(project, source, units)
    builds = project / "build"
    builds.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="run-", dir=builds))
    try:
        declarations, definitions = assemble(project, out)
        linked = {label for i in items for label in i.get("labels", [])}
        if linked.intersection(definitions):
            raise ValueError("Link the defining assertion, not its syntax constructor")
        orphan = set(declarations) - set(definitions) - linked
        if orphan:
            raise ValueError("Unlinked project assertions: " + ", ".join(sorted(orphan)))
        verify(out)
        records = export(out, sorted(linked), args.complete)
        check_defs(records, definitions)
        for label in linked.intersection(declarations):
            kind, body, filename = declarations[label]
            records[label].update(module=filename, native_source=f"{label} {kind} {' '.join(body)} $.")
        for item in items:
            for label, ids in item.get("proof_steps", {}).items():
                if label not in item.get("labels", []) or not ids:
                    raise ValueError(f"Bad proof alignment for {label}")
                steps = {s["id"] for s in records[label].get("steps", [])}
                if not set(ids) <= steps:
                    raise ValueError(f"Stale proof-step anchor at {item['span']} for {label}")
            if item["kind"] == "proof" and item["status"] == "checked" and not item.get("proof_steps"):
                raise ValueError(f"Proof text needs a step alignment at {item['span']}")
        if any(r["assertion"]["mm"].split()[0] != "|-" for r in records.values()):
            raise ValueError("An item needs a logical assertion")
        macros = readings(project, out, records, definitions, items, source)
        report = publish(out, config, source, units, items, records, macros)
        if args.complete and (not linked or any(r["pending"] or r["unreviewed_spans"] for r in report.values())):
            raise ValueError("The source has pending items or unreviewed material")
        # Publish only a finished, consistent set of outputs. Keep the last good run on failure.
        link = builds / (out.name + ".link")
        link.symlink_to(out.name)
        os.replace(link, builds / "current")
        print(f"{len(records)} logical assertions; {sum(len(r.get('steps', [])) for r in records.values())} proof lines. "
              f"Index: {builds / 'current/index.html'}")
    except BaseException:
        # Keep diagnostic logs, including checker failures, but never publish this run.
        if not any(out.iterdir()):
            out.rmdir()
        else:
            print("Unpublished build:", out, file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
