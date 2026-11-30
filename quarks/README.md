# Quarks: the Lean library of the quark construction sequence

The Lean 4 library `Quarks` (`[[lean_lib]] name = "Quarks"`, `srcDir = "quarks"` in `lakefile.toml`) holds the certified modules of the quark construction sequence. This release holds units QS-02A to QS-07. Build it from the package root with `lake build Quarks`.

## The units

Each line quotes the record of the root module, `Quarks.lean`. Each unit's reports are in `reports/<unit>/`.

| Unit | Modules | The root's record |
|---|---|---|
| QS-02A | none (the root and the guard) | "writes this root with no import: no certified module exists yet, and no physics is written before the guard." |
| QS-02B | `Quarks/Core/Types.lean`, `Quarks/Core/Premises.lean`, `Quarks/Core/Evidence.lean` | "They hold definitions only: the separate state types, the premise atoms (statements, assumed by nothing here) and the evidence predicate." |
| QS-03 | `Quarks/Up/Electric.lean` | "the up quark's electric wave, 19 closures of the QS-03 claims and 31 lemmas, standard axioms only." |
| QS-04 | `Quarks/Up/Colour.lean` | "the colour step of the up construction, the colour wave of the prepared whole on the marked loop, 6 closures of the QS-04 claims and 69 lemmas, standard axioms only." |
| QS-05 | `Quarks/Up/Flavour.lean` | "the up quark's flavour wave, 8 closures of the QS-05 claims and 74 lemmas, standard axioms only." |
| QS-06 | `Quarks/Up/Spin.lean` | "the spin wave of the prepared whole, one coefficient pair and no separate up spin reading, 7 closures of the QS-06 claims and 30 lemmas, standard axioms only." |
| QS-07 | `Quarks/Up/Inertia.lean` | "the up quark's inertia wave on the centre's own clock and the centre response of its carried stores, one carried total fixed and its allocation stopped at the ownership map, 4 closures of the QS-07 claims and 51 lemmas, standard axioms only." |

`Quarks/Up/Targets/` holds the target statements of the sequence. They are goals, not certified, and the root does not import them.

## The folders

- `reports/`: one folder per unit (its build log, axiom scan, guard output, gaps, laws, numerical checks, receipt, review and disposition, as each unit has them), and the files of the sequence: `contract.json`, `claims.json`, `freeze.json`, `freeze_spec.json` and `observations.json`. `reports/DOMAIN-1/` holds the reports of DOMAIN-1, whose modules are in [`collapse/collapse-from-observation`](../collapse/collapse-from-observation/DOMAIN.md).
- `tools/`: the sequence's guard (`guard_quarks.py`), its prompt assembler and the assembler's independent audit (`assemble.py`, `audit_assembler.py`), the re-audit runner (`reaudit.py`) and two brief writers (`header_for_copy.py`, `make_int_brief.py`).
- `evidence/`: the observation files. Each data folder names its source and licence (`MANIFEST.txt`, `summary.md`, `sources.md` or `README.md`). The downloaded source files (`raw/`) and the working files (`work/`) are not published.

## Paths and hashes

Hashes in these reports refer to the author's working copies; paths were made relative for publication.

Licence: Apache 2.0 for the code (the repository's `LICENSE`); the data keep the licences named in their folders. Author: Chris Bergstrom.
