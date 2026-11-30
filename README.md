# Particle Reconstruction: the Lean proofs of the internal spaces

**DOI (all versions):** [10.5281/zenodo.24670941](https://doi.org/10.5281/zenodo.24670941) · **v1.1.0:** [10.5281/zenodo.24671728](https://doi.org/10.5281/zenodo.24671728) · **v1.0.0:** [10.5281/zenodo.24670942](https://doi.org/10.5281/zenodo.24670942)

This repository holds the Lean 4 verification of the seven internal spaces of *Physics: Particle Reconstruction and General Relativity*, and of the manuscript that ties them together. Each space's document is published on the site, [chrisbergstrombeamish.github.io/general-relativity](https://chrisbergstrombeamish.github.io/general-relativity/), under Internal Spaces. This repository holds its mathematics, checked by Lean's kernel.

| Space | Claims page | Document |
|---|---|---|
| Electric charge | [internal-spaces/Electric-Charge](internal-spaces/Electric-Charge/README.md) | [Patterns page](https://chrisbergstrombeamish.github.io/general-relativity/Internal-Spaces/Electric-Charge/Patterns.html) |
| Colour | [internal-spaces/Color](internal-spaces/Color/README.md) | [Patterns page](https://chrisbergstrombeamish.github.io/general-relativity/Internal-Spaces/Color/Patterns.html) |
| Flavour | [internal-spaces/Flavor](internal-spaces/Flavor/README.md) | [Patterns page](https://chrisbergstrombeamish.github.io/general-relativity/Internal-Spaces/Flavor/Patterns.html) |
| Spin | [internal-spaces/Spin-from-Internal-Geometry](internal-spaces/Spin-from-Internal-Geometry/README.md) | [Patterns page](https://chrisbergstrombeamish.github.io/general-relativity/Internal-Spaces/Spin-from-Internal-Geometry/Patterns.html) |
| Inertia | [internal-spaces/Inertia](internal-spaces/Inertia/README.md) | [Patterns page](https://chrisbergstrombeamish.github.io/general-relativity/Internal-Spaces/Inertia/Patterns.html) |
| Gravitational coupling | [internal-spaces/Gravitational-Coupling](internal-spaces/Gravitational-Coupling/README.md) | [Patterns page](https://chrisbergstrombeamish.github.io/general-relativity/Internal-Spaces/Gravitational-Coupling/Patterns.html) |
| Charge coupling | [internal-spaces/Charge-Coupling](internal-spaces/Charge-Coupling/README.md) | [Patterns page](https://chrisbergstrombeamish.github.io/general-relativity/Internal-Spaces/Charge-Coupling/Patterns.html) |
| The seven together | [manuscript](manuscript/README.md) | published last, on the site |

## Collapse from observation

[collapse/collapse-from-observation](collapse/collapse-from-observation/README.md) tests in Lean the author's hypothesis on why observing something makes a collapse definite. A photon that overlaps the observed wave in the internal dimensions makes each part a separate, complete wave; the Granularity lets a complete wave carry only whole units; conservation fixes the total; so one unit lands in one part.
- **Proved:** without an observation, conservation alone leaves uncountably many ways to split the whole. With complete parts, N units among k parts have exactly C(N+k−1, k−1) placements, and one unit has exactly k, each with the whole unit in one part.
- **Proved from the overlap:** once the photon's outcomes for different parts have zero pairing, the observed wave's data on its own space is the sum of the parts' data, with no cross term, and blind to every relative phase between them.
- **For one unit,** the outcome is one of the k placements, proved on named premises and one missing relationship, FIBRE-DATA: the outcome's data on the observed space is made of admitted complete waves. Lean proves that FIBRE-DATA does not follow from the other premises, so it is exactly what is not yet understood; the page names the derivation and the observations that would settle it.
- 91 theorems certified; 5 goals stated and not certified.

## What is verified, and what Lean does not do

Every claim of every document has one status, from the independent audit (`reports/LEAN-3_audit.md`), claim by claim:
- **verified under stated premises**: a faithful formal statement with a checked proof, conditional on the premises it names at their labels;
- **blocked**: the document derives it, and the exact missing Lean definition, bridge or computation is named;
- **non-formal**: empirical, historical or interpretive, outside a mathematical verification.

The audit also found 43 formalization mismatches: places where the Lean theorem offered proved a different statement. All 43 now have a faithful statement proved by the repair round (`Pilot/R`), and the claims pages say so. Those 43 have not yet been re-audited.

The audit also found 16 literal slips in the documents: rounded displays printed as exact values, two counts, labels, and one statement written more broadly than its algebra carries. They are corrected in the published editions, and no derivation of the documents was found false.

**What Lean does not do.** Lean checks the mathematics. It does not by itself establish empirical truth, and it does not check the translation of prose into mathematics; that is what the audit did.

**What the observations on file fix** (`Pilot/P`, `reports/pilot/P/REPORT.md`):
- of the 27 constants of the seven spaces, 3 are fixed by the observations on file;
- the other 24 are proved not yet fixed for every observed value: every set of values that fits the observed data has a partner that also fits and differs in that constant;
- the 24 observations the documents name would fix all 24; together they give full rank, and none can be dropped.

In the author's words: "it's possible that the geometry cannot be completely numerically defined based on the constraints in the scope of this document."

## Check it yourself

Every certified theorem rests only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no added axiom. The toolchain and mathlib are pinned (`lean-toolchain`, `lake-manifest.json`). GitHub rebuilds the whole library from a clean machine on every change (the Lean workflow, `.github/workflows/lean.yml`). To rebuild it on your own machine:

```sh
lake exe cache get
lake build Patterns Pilot CollapseFromObservation
```

You can ask an AI agent to check these Lean derivations. Point it to this repository, to a space's claims page and to the audit. The full mathematics and physics are in the Lean files. The full appendices will be written once our AI usage resets.

## The layout

- `Patterns/`: the formalization of the documents. `Patterns/Finite` holds the finite, algebraic and numerical claims; `Patterns/Analysis` holds the claims of analysis. The two `Targets` modules hold the blocked claims as stated goals, and are not certified.
- `Pilot/`: the decomposition of the open goals, in Lean:
  - `Pilot/P`: the constants, which are fixed and which not yet, with the observation that would fix each;
  - `Pilot/MF` and `Pilot/MA`: the goals of the two `Targets` modules, closed or split into proved pieces;
  - `Pilot/R`: the faithful statements of the 43 mismatches.
- `collapse/collapse-from-observation/`: the collapse-from-observation proof, its Lean library `CollapseFromObservation` and its page.
- `reports/`: the audit, the build notes and the pilot's reports.

Licence: Apache 2.0. Author: Chris Bergstrom.
