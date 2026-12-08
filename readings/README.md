# Audited Informath readings

These artifacts preserve the November 27, 2026 publication audited as `build/run-7sks5cv2`. It includes the complete main text and the exercise progress through §31 Exercise 8(e). The audit matched 5,556 logical assertion records, 5,443 project proofs, and 472,555 aligned proof lines. The project database in this repository has since gained eleven verified lemmas for Exercise 8(f). [Publication audit](../STATUS.md#main-text-audit-before-pausing-on-2026-11-27)

Commit `41f1ce4` preserves the publication inputs. Its assembled `formal.mm` matches the audited database byte for byte, with SHA-256 `273823b2a48e50aa82b7a13b96ffd4ee9734a2fb10e0af7cde19ebcecc7d4e3c`.

| File | Contents |
| --- | --- |
| [`statements.tsv`](statements.tsv) | The published `readings.tsv`, with the assertion label, English reading, symbolic LaTeX, and mandatory distinct-variable pairs. Parse it as a quoted, tab-delimited UTF-8 table |
| [`proofs.tex.gz`](proofs.tex.gz) | The published `proofs.tex`, gzip-compressed. It contains generated proof text in assertion order |
| [`mathjax-config.js`](mathjax-config.js) | The shared macro configuration for rendering the generated LaTeX with MathJax |

Look up a statement by its Metamath label. For example, `gd-neutral-element-eq` has a reading in the table and a proof in the [§7 formalization](../mm/sec07.mm). The symbolic column and the proof text use the project’s generated LaTeX macros. Generate the section index to see them rendered with source excerpts and proof-step links. [Index build instructions](../README.md#rebuild-the-informath-index)

To extract the proof texts from the repository root, run the following. The expanded file is about 581 MiB.

```sh
mkdir -p build
gzip -dc readings/proofs.tex.gz > build/audited-proofs.tex
```

A successful `make build` writes the corresponding files at `build/current/readings.tsv`, `build/current/proofs.tex`, and `build/current/mathjax-config.js` for the current formal sources. The full HTML and JSON index are local build outputs containing excerpts from the separately supplied `god1.tex`.
