# Godement’s Algebra in Metamath

The project joins checked Metamath statements and proofs to the exact UTF-8 source of the book. Informath reads a projection of the native syntax trees and instantiated proof steps. Its English and symbolic LaTeX appear alongside the source in a local index. The project fits the exporter → Dedukti → Informath workflow used for Rocq and Agda in the supplied checkout. The entry point here is the project driver.

## Commands

From `/project/godement` run the following.

| Command | Result |
|---|---|
| `make units` | Titles and character ranges from the TeX headings |
| `python3 tools/project.py anchor --lines 47 47` | An exact excerpt and ledger fields, using one-based inclusive lines |
| `python3 tools/project.py anchor --chars START END` | A finer excerpt, using zero-based Unicode character offsets and an exclusive end |
| `make build` | Native verification, frame audit, Informath readings and the local review index |
| `make smoke` | Full end-to-end test on an unrelated synthetic text, including rejection tests |
| `make complete` | Fresh native and independent mmj2 replay of the full database, plus the source coverage gate |
| `make checkpoint` | Timestamped archive and checksum of editable project files and progress notes |
| `make setup` | Rebuild the local tools on Linux x86-64 from the supplied archive, checkout and pinned downloads |

Use `source env.sh` in Bash for direct access to `metamath`, `RunInformath`, `gf`, and the private Stack environment. The setup builds the executable and English/LaTeX PGF from the same Informath sources. The build requires Python 3, GCC, make, Java 8+ (including javac), curl, unzip, dpkg-deb and the usual Linux build utilities. Tool downloads, Haskell packages and the compiler live under `../.local`. `make build` discovers these paths itself.

The builder runs one publication at a time and uses up to four Informath workers. It checks the reading vocabulary before starting proof verification and export. It reuses native records for append-only changes in compatible scopes. A verified conservative grammar extension rebuilds the parser table and can reuse the existing proof records. It also reuses unchanged readings when new independent vocabulary is appended and the old LaTeX macros match. Section pages share a MathJax configuration file so adding a macro can preserve pages whose contents are unchanged. MMJ2 uses a heap limit of 6 GB when rebuilding its parser and 4 GB when it can reuse the parser. The exporter writes each parsed proof step as it goes, so large JSON records do not need a second in-memory representation.

## Starting the long-term goal

Paste this in Codex with `/project` as the workspace when ready to begin.

```text
/goal Formalize all mathematical content of /project/god1.tex in Metamath using /project/godement/AGENTS.md. Work through the actual source in book order, prioritizing main results before independent exercises. Reuse pinned set.mm, follow the book’s proofs, and record any necessary corrections against exact source spans. Maintain the Informath English and symbolic readings, proof texts, section index and resumable checkpoints as you go. Finish when every mathematical item, including the exercises, has an audited formal counterpart, all source spans are accounted for, and make -C /project/godement complete passes.
```

## Inputs and outputs

- `project.json` pins the source. `mm/*.mm` are read in lexicographic dependency order. The generated database includes the fingerprinted `set.mm`. Write standalone, scope-balanced units and put local premises inside scopes.
- `ledger/*.json` contains arrays of items. The fixture provides working examples, including several anchored passages pointing to the same theorem. Each item has `unit`, `span`, `sha256`, `kind`, `status`, `labels` and `note`. Kinds are `definition`, `result`, `example`, `exercise`, `proof` and `context`. Use `checked` for an audited mathematical passage with verified labels, `pending` for an open item, and `context` for headings or explanatory prose with a reason. A checked proof passage also carries `proof_steps`, a map from label to native proof-line IDs (including `qed`). The final gate requires coverage of the entire non-whitespace document body. Review the inventory against the text to catch partial or misclassified claims.
- `operators.json` maps mmj2 syntax labels to Dedukti expressions. Argument names match those in the native syntax axiom. `operators.local.json` extends it. The driver preserves scope for quantification, restricted descriptions, and unary and binary maps-to expressions. The native restricted binders bind occurrences in the membership guard as well as in the body. The unique existential reading expands into a witness and an explicit equality with every competing witness. Each mapped ordinary constructor must account for every argument. For other binders add an explicit scope-aware translation with a fixture. Unmapped syntax stops the build and names the label.
- `dkgf/*.dk` declares the types of display constants. `dkgf/*.dkgf` gives the verbal GF readings and symbolic forms. They build together across units. Start with existing GF functions. Consult the local Informath guides on symbol tables, grammar extensions and checking wording. The initial vocabulary covers propositional logic, basic set/class relations, ordered pairs, Cartesian products, functions and binary operation values. Extend it as the book introduces notation.
- `definitions.json` optionally maps a new syntax axiom to its immediately following defining assertion. The checker admits explicit class equalities or wff biconditionals for a fresh constructor applied to distinct parameters. The body uses previously available operators and the constructor’s parameters. It may introduce dummy set variables bound by the standard universal or existential quantifiers. The definition must declare every dummy distinct from the other dummies and all parameters. More general binding forms require an explicit justification in the checker or an existing set.mm encoding. Keep unfinished mathematics in the ledger.
- `build/current/formal.mm` and its adjacent `set.mm` symlink form the loadable database. `verify.log` records the proof check. `native.jsonl` contains mmj2’s frames, parse trees, premises and proof derivations. Informath uses `assertions.dk` to generate and rank candidate wordings for statements and `readings.dk` to generate symbolic readings for statements and proof lines. Its standard proof-text renderer reads `proof-units.json` in independent batches. The driver checks the table labels and assembles `proofs.tex` in declaration order. It limits English annotation combinations to eight per expression to bound the cost of rendering deeply nested proof steps. The views also use `base.dk`, `table.dkgf`, `readings.tsv`, `closest.tsv` and `formulas.tex`. `table-check.log` records the table audit and `mmj2.log` records independent full verification in a completion build. The LaTeX in the TSV uses the macros in `formulas.tex`.
- `build/current/index.html` links each section. `index.json` includes the exact source ranges, each project assertion, reusable library labels, English and symbolic readings, per-item closest wording, scores and numbered proof lines with their dependencies. The browser renders math with a local MathJax bundle. Failed runs leave the last successful index in place. Timestamped checkpoints are independent of generated build output.

A Metamath schema has a frame as well as an expression. Both the English and formula views are accompanied by the mandatory distinct-variable pairs. Such a pair restricts variable occurrences in substitutions. It does not assert that two mathematical objects are unequal. Read the exact native frame when auditing binders. The Dedukti projection is a reading aid. Metamath and mmj2 establish proof validity.

## References

- For working conventions and selecting existing proofs, use the [set.mm contribution guide](https://github.com/metamath/set.mm/blob/develop/CONTRIBUTING.md) and [Proof Explorer conventions](https://us.metamath.org/mpeuni/conventions.html).
- For interactive proof construction and export, use the [Metamath program and manual](https://github.com/metamath/metamath-exe) and [mmj2](https://github.com/digama0/mmj2). The project uses mmj2’s public Java classes to parse the native syntax and obtain logical derivation steps for ordinary and compressed proofs.
- For research on automated proof search in Metamath, see [Polu and Sutskever’s GPT-f paper](https://arxiv.org/abs/2009.03393). Proof search can help after the intended statement and source alignment have been established.
- The local [Informath pipeline](../informath/doc/informalization-pipeline.md), [autoformalization template](../informath/autoformalize/README.md), and [Rocq exporter](../informath/scripts/rocq/README.md) explain the comparable stages in other projects.
