# Reproducing the verification (agent A's share, LEAN-2A)

## Pinned versions

| Item | Value | Where it is pinned |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` (Lean 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`) | `lean-toolchain` |
| Lake | 5.0.0-src+0b77e12 | ships with the toolchain |
| mathlib | tag `v4.37.0-rc1`, commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` | `lakefile.toml` (`rev = "v4.37.0-rc1"`), `lake-manifest.json` |
| Project | `~/lean\patterns`, library `Patterns` | `lakefile.toml` |
| Python (data generators only) | CPython 3.12, standard library only | `reports/scripts/*.py` |

The prebuilt mathlib library is in `.lake/packages/mathlib`. No network access is needed. The project configuration (`lakefile.toml`), dependency manifest (`lake-manifest.json`) and toolchain file were not changed by this run.

## Modules of this share

All in `Patterns/Finite/`. Each imports only `Mathlib` and is checked on its own; none imports another module of the project.

| Module | Certified | Theorems | Data generator (writes the block between `-- BEGIN GENERATED DATA` and `-- END GENERATED DATA`) |
|---|---|---:|---|
| `Algebra.lean` | yes | 81 | none |
| `Flavour.lean` | yes | 39 | `reports/scripts/gen_flavour_windows.py` |
| `Ranks.lean` | yes | 35 | none |
| `Census.lean` | yes | 25 | `reports/scripts/gen_census.py` |
| `Roster.lean` | yes | 15 | `reports/scripts/gen_roster.py` |
| `Joint.lean` | yes | 13 | none |
| `Historical.lean` | yes | 26 | `reports/scripts/gen_historical.py` |
| `Gravity.lean` | yes | 8 | `reports/scripts/gen_gravity.py` |
| `Numerics.lean` | yes | 25 | `reports/scripts/gen_numerics.py` |
| `Targets.lean` | **no** (15 `def …_goal : Prop`, no theorem) | 0 | none |

## Exact commands

From a shell (Git Bash shown; PowerShell works with the same `lake` and `python` lines):

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd ~/lean/patterns
PKG="~/Desktop/Claude Code Handoff docs/Internal_dimension_to_particles"
EV="$PKG/evidence/III-pat"

# 1. Regenerate the data blocks from the frozen package (idempotent).
python -I reports/scripts/gen_flavour_windows.py "$EV" Patterns/Finite/Flavour.lean  > reports/logs/gen_flavour_windows.log
python -I reports/scripts/gen_census.py         "$EV" Patterns/Finite/Census.lean   > reports/logs/gen_census.log
python -I reports/scripts/gen_roster.py         "$PKG" Patterns/Finite/Roster.lean  > reports/logs/gen_roster.log
python -I reports/scripts/gen_historical.py     "$EV" Patterns/Finite/Historical.lean > reports/logs/gen_historical.log
python -I reports/scripts/gen_gravity.py        "$PKG" Patterns/Finite/Gravity.lean > reports/logs/gen_gravity.log
python -I reports/scripts/gen_numerics.py       "$EV" Patterns/Finite/Numerics.lean > reports/logs/gen_numerics.log

# 2. Check every module (full output kept).
for M in Algebra Flavour Ranks Census Roster Joint Historical Gravity Numerics Targets; do
  lake env lean Patterns/Finite/$M.lean > reports/logs/Finite_$M.log 2>&1; echo "$M exit=$?"
done

# 3. Certification hygiene: every theorem has a `#print axioms` line, no forbidden token,
#    no error and no axiom outside propext, Classical.choice, Quot.sound in the logs.
python -I reports/scripts/check_certified.py Patterns/Finite/*.lean
```

Expected: every `exit=0`; `check_certified.py` reports for each certified module `0 errors, 0 sorry warnings` and no line `AXIOMS OUTSIDE FOUNDATIONS`, and for `Targets` "not certified; 15 goal definitions". The first check of a session spends about 10-60 s loading mathlib; `Census.lean` then needs about two minutes of kernel evaluation (`decide +kernel` over the 1,280 listing rows), every other module well under a minute.

## Notes for the session's one `lake build`

- The root module `Patterns.lean` is the session's to assemble (this run did not change it). To include this share, add `import Patterns.Finite.<Name>` for the nine certified modules; `Targets` may be imported too, since it contains only definitions of propositions.
- The namespaces are `Patterns.Finite.<Name>`, so the modules can be imported together without name clashes (two small lemmas are deliberately repeated under different namespaces: `sqrt_bracket` in `Historical`, `sqrt_between` in `Numerics`).
- `decide +kernel` evaluates the decision procedure in the kernel and adds no axiom; it is not `native_decide` and uses no compiled code. Every `#print axioms` line in the logs lists only `propext`, `Classical.choice`, `Quot.sound` or nothing.
- The generators read only the frozen package files named in their headers and must be run with the package paths above; their output files are written with `\n` line ends and UTF-8.
