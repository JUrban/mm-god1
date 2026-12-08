# Godement’s Algebra in Metamath

This project formalizes the main mathematical development of Godement’s algebra text in Metamath. It uses Informath to generate English and symbolic readings from the formal statements and proof steps. The source ledger connects the original TeX passages to Metamath labels and individual proof steps.

The main-text audit covers 32 source units and 1,383 checked definition, result, and proof passages. Examples and exercises were deferred where the main text could proceed without them. The current formalization contains 5,454 project proofs. The bundled readings come from the audited publication with 5,443 project proofs and 472,555 aligned proof lines. Eleven additional lemmas for §31 Exercise 8(f) are already in the formal sources. [Audit and remaining work](STATUS.md#main-text-audit-before-pausing-on-2026-11-27) · [Reading snapshot](readings/README.md)

## Verify the proofs

From the repository root, run the following on Linux with Python 3.11+, GNU Make, and a Metamath executable on `PATH`. The driver also finds the workspace executable at `../.local/bin/metamath`. [Metamath executable and installation instructions](https://github.com/metamath/metamath-exe)

```sh
make verify
```

This assembles [`mm/`](mm/) in dependency order and replays every proof against the bundled [`vendor/set.mm`](vendor/set.mm). It needs only the clone and the verifier. The library is pinned to SHA-256 `f7049883bd7eaba65fa79e9d7fa25fc6b8c04ec8777589d81fec9561352b93b9`. Its upstream notices are preserved in the file. [Upstream set.mm](https://github.com/metamath/set.mm)

## Read the formalization

| Path | Contents |
| --- | --- |
| [`mm/`](mm/) | Definitions, assertions, and proofs grouped by section |
| [`ledger/`](ledger/) | Exact TeX character spans and hashes, linked assertion labels, proof-step anchors, and pending items |
| [`readings/`](readings/README.md) | Published English and symbolic statement tables, generated LaTeX proof texts, and MathJax macros |
| [`dkgf/`](dkgf/), [`operators.json`](operators.json), [`operators.local.json`](operators.local.json) | Dedukti vocabulary, GF wording and notation, and mappings from Metamath syntax |
| [`definitions.json`](definitions.json) | New syntax axioms paired with their checked defining assertions |
| [`tools/`](tools/), [`fixtures/smoke/`](fixtures/smoke/) | Native exporter, source and definition audits, Informath pipeline, and an end-to-end fixture |

The statement table records mandatory distinct-variable pairs. These restrict which variables may occur together in a Metamath substitution. Read the native assertion and its hypotheses when checking the exact theorem. Metamath establishes proof validity, and Informath provides a view of the verified derivation.

## Rebuild the Informath index

The full build aligns readings with the original book. Place your exact UTF-8 copy of `god1.tex` next to the repository as `../god1.tex`. The file is supplied separately and the builder checks the SHA-256 in [`project.json`](project.json). An edited or re-encoded copy needs a new source alignment.

```text
workspace/
  god1.tex
  godement/      this repository
  informath/     pinned Informath checkout
  .local/       workspace tools installed by make setup
```

On Ubuntu 24.04 x86-64, install Python 3.11+, a JDK, GCC, GNU Make, curl, unzip, `dpkg-deb`, and the usual Linux build utilities. Have the Metamath executable on `PATH` or place the original workspace `metamath.tar.gz` beside the repository for the installer to compile. If the sibling Informath checkout and tools are already there, reuse them. For a fresh setup, run the following from the repository root.

```sh
git clone https://github.com/GrammaticalFramework/informath ../informath
git -C ../informath checkout --detach f76532354dccccfc119da7f5a2ae3f0f91a79d81
make setup
make smoke
```

`make setup` installs the pinned build dependencies under `../.local` and builds Informath with its grammar. `make smoke` exercises the full pipeline on a small synthetic source and tests its rejection paths. For direct use of the installed tools, load `env.sh` in Bash.

Run `make build` and open `build/current/index.html` for the section pages with source excerpts, statement readings, and numbered proof steps. The pipeline verifies the assembled database in Metamath, exports syntax trees and instantiated proof steps with mmj2, runs the definition and source-frame audits, and renders the Dedukti projection with Informath. It publishes only after all checks pass. The local `build/` directory can use several gigabytes. The builder admits one publication at a time, uses up to four Informath workers, and reuses compatible native records, readings, and section pages from the preceding publication.

| Command | Purpose |
| --- | --- |
| `make units` | List the source units and their character ranges |
| `python3 tools/project.py anchor --lines 47 47` | Show an exact excerpt and its ledger fields using one-based inclusive lines |
| `python3 tools/project.py anchor --chars START END` | Use zero-based Unicode character offsets and an exclusive end |
| `make complete` | Independently replay the database in mmj2 as well as Metamath and require complete mathematical coverage. Pending exercises and examples still prevent completion |
| `make checkpoint` | Archive the editable project and print its checksum |

Generated build trees, tool installs, and checkpoint archives are local. The checked-in readings can be inspected without rebuilding the index. [Reading files and provenance](readings/README.md)

## Continue the formalization

Use [`AGENTS.md`](AGENTS.md) for proof engineering, source anchoring, and the publication workflow. [`STATUS.md`](STATUS.md) records source decisions and the verified pause point. The repository history preserves the initial project, the main-text audit, and the verified exercise work at the pause.

When ready to resume in Codex with the workspace layout above, use this goal.

```text
/goal Continue the Godement Metamath formalization from godement/STATUS.md. Follow godement/AGENTS.md and the exact god1.tex source. Maintain the native proofs, source ledger, and Informath publication as you close the remaining examples and exercises. Finish when every mathematical passage is audited and make -C godement complete passes.
```
