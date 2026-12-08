"""Local review pages with source anchors, proof references and explicit coverage gaps."""
import csv
import html
import json
import re
from pathlib import Path
from native import LOCAL
from source import gaps

esc = html.escape


def document(title, body, macros):
    config = json.dumps({"tex": {"inlineMath": [["$", "$"], [r"\(", r"\)"]], "macros": macros}}).replace("<", r"\u003c")
    return f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>{esc(title)}</title>
<style>body{{max-width:82ch;margin:2rem auto;padding:0 1rem;font:17px/1.55 system-ui}}
pre,code{{white-space:pre-wrap;overflow-wrap:anywhere}}section,li{{margin:.6em 0}}
blockquote{{margin:.5em 0;border-left:3px solid #aaa;padding-left:1em;white-space:pre-wrap}}
table{{border-collapse:collapse}}td,th{{text-align:left;padding:.25em .75em;border-bottom:1px solid #ccc}}
details{{margin:.45em 0}}a{{color:#174882}}</style><script>window.MathJax={config}</script>
<script defer src="mathjax.js"></script><h1>{esc(title)}</h1>{body}</html>"""


def assertion(r, english):
    frame = [f"{t} {v}" for v, t in r["variables"]]
    frame += [h["label"] + " $e " + h["mm"] for h in r["hypotheses"]]
    dvs = [f"$d {a} {b} $." for a, b in r["disjoint"]]
    frame += dvs + [r["label"] + " " + r["kind"] + " " + r["assertion"]["mm"]]
    dv_text = ", ".join(f"{a} / {b}" for a, b in r["disjoint"])
    restriction = (f"<p>Substitutions for these pairs must have disjoint variable sets: "
                   f"<code>{esc(dv_text)}</code>.</p>" if dvs else "")
    steps = []
    for s in r.get("steps", []):
        rule = s["rule"]
        refs = ", ".join(s["premises"])
        reason = ("Hypothesis " if s["hyp"] else "By ") + rule + (f" using {refs}" if refs else "")
        prose = re.sub(r"\\texttt\{([^{}]*)\}", r"<code>\1</code>", esc(s["proof_english"]))
        steps.append(f"<li><code>{esc(s['id'])}</code> {prose} "
                     f"<details><summary>Metamath step</summary><small>{esc(reason)}</small><br>"
                     f"<code>{esc(s['mm'])}</code></details></li>")
    proof = f"<details><summary>Proof ({len(steps)} lines)</summary><ol>{''.join(steps)}</ol></details>" if steps else ""
    native = (f"<pre>{esc(r['module'])}\n{esc(r['native_source'])}</pre>"
              if "native_source" in r else "<p>Pinned set.mm library assertion.</p>")
    return (f"<h3>{esc(r['label'])}</h3><p>{esc(english)}</p>{restriction}<p>{esc(r['symbolic'])}</p>"
            f"<details><summary>Metamath frame and Informath input</summary><pre>{esc(chr(10).join(frame))}</pre>"
            f"<pre>{esc(r['dk'])}</pre>{native}</details>{proof}")


def publish(out, config, source, units, items, records, macros):
    (out / "mathjax.js").symlink_to(LOCAL / "dist/tex-svg-full.js")
    overview, report = [], {}
    for n, (title, start, end) in units.items():
        group = [i for i in items if i["unit"] == n]
        missing = gaps(source, units[n], group)
        pending = sum(i["status"] == "pending" for i in group)
        checked = sum(i["status"] == "checked" for i in group)
        report[n] = {"unreviewed_spans": missing, "pending": pending, "checked_items": checked,
                     "source_span": [start, end]}
        page = f"sec{n:02}.html"
        title = f"§{n} · {title}" if n else title
        overview.append(f'<tr><td><a href="{page}">{esc(title)}</a></td><td>{checked}</td><td>{pending}</td>'
                        f'<td>{len(missing)}</td></tr>')
        body = ['<a href="index.html">All sections</a>']
        for i in group:
            a, b = i["span"]
            body.extend([f'<section id="c{a}"><h2>{esc(i["kind"])} · {esc(i["status"])}</h2>',
                         f'<small>Source characters {a}–{b}</small><blockquote>{esc(source[a:b])}</blockquote>',
                         "<p>" + esc(i["note"]) + "</p>"])
            for label in i.get("labels", []):
                best, similarity = i["closest"][label]
                r = records[label]
                body.append(assertion(r, best))
                if best != r["english"]:
                    body.append(f"<details><summary>Default Informath reading</summary>{esc(r['english'])}</details>")
                if label in i.get("proof_steps", {}):
                    body.append("<p>Source-aligned proof lines: " + esc(", ".join(i["proof_steps"][label])) + "</p>")
                body.append(f"<small>Closest wording score {similarity:.3f}</small>")
            body.append("</section>")
        if missing:
            body.append("<p>Unreviewed character spans: " + ", ".join(f"{a}–{b}" for a, b in missing) + "</p>")
        (out / page).write_text(document(title, "".join(body), macros))
    (out / "index.html").write_text(document(config["title"], "<table><tr><th>Section</th><th>Checked items</th>"
        "<th>Pending items</th><th>Unreviewed spans</th></tr>" + "".join(overview) + "</table>", macros))
    (out / "index.json").write_text(json.dumps({"source": config, "sections": report, "items": items,
        "assertions": records}, ensure_ascii=False, indent=2) + "\n")
    with (out / "readings.tsv").open("w") as file:
        rows = csv.writer(file, delimiter="\t")
        rows.writerow(["label", "english", "symbolic", "mandatory_distinct_pairs"])
        for r in records.values():
            if "english" in r:
                rows.writerow([r["label"], r["english"], r["symbolic"], json.dumps(r["disjoint"])])
    with (out / "closest.tsv").open("w") as file:
        rows = csv.writer(file, delimiter="\t")
        rows.writerow(["start", "end", "label", "english", "similarity"])
        for item in items:
            for label, (best, score) in item.get("closest", {}).items():
                rows.writerow([*item["span"], label, best, score])
    return report
