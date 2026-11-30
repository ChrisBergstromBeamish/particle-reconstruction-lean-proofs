# LEAN-3 · Independent audit of the pattern sequence's Lean package

The author's Lean prompt 3, 29 November 2026 (`msg_797`). Auditor: a Claude agent that took no part in prompts 1 and 2. Audited: the document package `~/Desktop\Claude Code Handoff docs\Internal_dimension_to_particles` (the eight target documents, their 58 dependencies, the frozen evidence and the frozen contract `LEAN-1_verification_contract.md`) and the Lean project `~/lean\patterns` (`Patterns\Finite\`, `Patterns\Analysis\`, the root `Patterns.lean`, the generators in `reports\scripts\`). `Pilot\` and `reports\pilot\` were not read. The machine-readable index is `reports/LEAN-3_claims.json`; the logs are `reports/logs/LEAN-3_*.log`.

Document aliases: Q `work/III-pat-q.md`, C `work/III-pat-col.md`, F `work/III-pat-fl.md`, S `work/III-pat-sp.md`, I `work/III-pat-in.md`, G `work/III-pat-gc.md`, E `work/III-pat-ec.md`, T `work/III-patterns.md`; `Q272` is line 272 of Q. Status words: **V** VERIFIED UNDER STATED PREMISES, **B** BLOCKED, **M** FORMALIZATION MISMATCH, **N** NON-FORMAL CLAIM. Lean module abbreviations: `Alg`, `Cen`, `Fla`, `Gra`, `His`, `Joi`, `Num`, `Ran`, `Ros`, `FT` for `Patterns.Finite.{Algebra, Census, Flavour, Gravity, Historical, Joint, Numerics, Ranks, Roster, Targets}`; `Col`, `Ele`, `AFl`, `IVP`, `Ine`, `Rec`, `Spe`, `Spi`, `Var`, `AT` for `Patterns.Analysis.{Colour, Electric, Flavour, IVP, Inertia, Receivers, Spectra, Spin, Variation, Targets}`. The JSON index gives every name fully qualified.

Every status below is a statement about the **Lean package**. Where a claim is B or M, the document derives it at the stated lines; B means that Lean does not yet carry the derivation, and M means that the Lean theorem offered for it states something else. No result of any document is weakened by this audit (rule 9).

## 0. For the author

**In one paragraph.** The package builds from its pinned configuration. It has no placeholder, no added axiom and no unchecked computation: every theorem rests only on Lean's three standard foundations. Of the 918 claims of the eight documents, 370 have a faithful formal statement with a checked proof under their stated premises. 335 are blocked: the document derives them, and the exact missing Lean definition, bridge or computation is named. 43 are formalization mismatches: a Lean theorem offered for the claim proves a different statement. 170 are empirical, historical or interpretive statements outside this verification. By the completion rule, the mathematical package is **not fully verified**; section 8 says exactly which part is.

| Document | V | B | M | N | Claims |
|---|---:|---:|---:|---:|---:|
| Q, electric charge | 46 | 38 | 3 | 9 | 96 |
| C, colour | 34 | 43 | 4 | 19 | 100 |
| F, flavour | 41 | 35 | 7 | 16 | 99 |
| S, spin | 30 | 47 | 6 | 16 | 99 |
| I, inertia | 31 | 53 | 6 | 18 | 108 |
| G, gravitational coupling | 28 | 33 | 2 | 18 | 81 |
| E, charge coupling | 27 | 30 | 7 | 25 | 89 |
| T, the seven spaces (draft) | 133 | 56 | 8 | 49 | 246 |
| **Total** | **370** | **335** | **43** | **170** | **918** |

A row family (for example the 110 rows `Q.ROW.1-110`, or the 770 cells `T.ROW.1-110.s`) is counted once.

**The 43 mismatches, and what they change.** None of them shows a statement of a document to be false. In every case the document's own derivation stands as written, and the recomputations made in this audit agree with it. What changes is what a document may say is *verified in Lean*: for these 43 claims it may not, until the formal statement is corrected. They are of two kinds.

(a) The claimed step sits in an assumption or a definition, so the Lean theorem carries no content for that step (19 claims):

1. `S.EVENT.momentum` (S389), `T.EVENT.momentum` (T305), `E2.P3.T.endstate` (T703): `Joi.ce_branch_balances` defines both momenta as `0` and both angular totals as `S + (-S)`, so ΔP = 0 and the angular balance hold by definition. C-JUMP (UNTRACED), the source's ground, is not stated.
2. `F.CLOCK.phase` (F499-503): `AFl.flight_phase` uses `ownTime := √(1 − V²/c²)·ℓ/V`, a definition. It is not composed with `AFl.carried_flavour_clock`, which derives that clock, and carries no MX-P06 hypothesis.
3. `T.PARTNER.squeeze` (T337): `Ros.xi_cc_squeeze` assumes 3 + 8 cosh 2u = 12. The squeezed-energy formula and |u| = arcosh(9/8)/2 = 0.24746646 are not proved.
4. `T.CONNECT.HD` (T293-295) and `T.PAIR.fl-sp` (T267): `Rec.hd_weight` is a ring identity that starts from the result of the complete-analyser sum.
5. `E.IMAGE.twomode` (E421-425): `Alg.ec_two_mode_samples` is the identity (−1/2, 1/2) = (−1/2, 1/2); the circulations ±1 of the two-mode wave are given, not derived.
6. `E.IMAGE.ratio` (E427): the ratio law −a² (MG-P9, UNTRACED; the label is absent) is a hypothesis of `Alg.ec_moment_ratio`; the alternative −3a²/2 is not derived.
7. `E.VAR.modeeq` (E323-327): κ_E(z″ + ω_n²z) = F_z is a hypothesis of `Rec.receiver_power`, not derived from the coupled variation.
8. `I.OWNER.higgs.occupancy` (I349): e_H = D_H, which I349 derives, is the hypothesis `hE` of `Alg.higgs_preparation_combination`.
9. `I.OWNER.carriage` (I347): in `Alg.inertia_two_carriage`, P and H are `let` definitions, not derivatives of the centre term −qE_I − E_F.
10. `S.OWNER.eq8` (S399-406): `Alg.whole_difference_split` writes the whole energy as the sum of stores, so the additivity that equation (8) asserts is built in.
11. `S.CHART.scalar` (S320): `Spi.bounded_scalar` takes φ″ = 0 and zero gradient energy as hypotheses; S320 derives both from equation (1).
12. `S.CHART.curv` (S303): `Spi.chart_curvature_integral` integrates a supplied density (Q/2) sin θ; the step from Q da_c is not in the spin module.
13. `S.CHART.orbit` (S309): `Spi.three_halves_orbit` is a binomial identity with typed-in weights; the orbit test 3Q/s_* ∈ ℤ is not stated.
14. `F.PREP.neutrino` (F546): `Alg.f_neutrino_witness` takes the printed windows 31.17, 31.92 and 33.22 as inputs; the ratios 32.17 and 33.16 are not derived from S067DM3 and S067DM1, and 34.45 is unused.
15. `V.I.sign` (I197) and `T.EXTRA.242.positive` (T242): `Cen.point_counts` counts point cells only. The positivity its docstring states is not in the statement, and the generated `central` field carries no sign.

(b) Lean proves a narrower or a different statement (24 claims):

1. `Q.VAR.euler`, `Q.VAR.Jdot`, `F.WAVE.var`: the variation, the Euler equation and dJ_Q/dτ = 0 are proved for fields smooth on all of ℝ²; a state given only on the closed interval with fixed ends needs an extension that is not formalized and is not a stated goal.
2. `Q.SCALE.family.general` (Q431-437): `Num.q_scaling_family` covers the single-mode ellipse only, not general modal data, every test, and the 4- and 3-direction restrictions.
3. `F.WAVE.modalE` (F437): `Var.flavour_energy_const` proves the total energy constant; F437 claims each modal energy E_n constant, which a pure index's persistence needs.
4. `F.PORT.copy` (F552-558): `AFl.registered_neutral_copy` holds at one clock reading; that the copy solves the electric wave equation (F557) is not stated.
5. `F.PORT.reflect` (F560): the profile sign is proved; the transport to the coefficients z₁, z₂ is not.
6. `F.PREP.bij` (F550): only 6! = 720 and 3!·3! = 36; the counts of bijections are not stated.
7. `C.SPECT.twosquares` (C358-361): E± are defined as coefficient sums; the function-level identity E± = (M/4)∫(p ∓ νw_θ)² dμ is absent, and with it the bound E ≥ ν|J| on the whole function space.
8. `C.SPECT.freq` (C331): only ω² = ν²m² ⇔ ω = ν|m|; the substitution into the free equation is not stated.
9. `C.LIFT.scale` (C443): `Col.no_least_action` scales the action by 1/2; the λ² scaling of E, I and J is not stated.
10. `C.COMP.det` (C722): `Alg.det_swap_rows` gives the sign change under a row swap, not the transformation of an alternating tensor with det U.
11. `S.CHART.forms` (S303): a_S is not computed from u_S, so "the two forms differ by dφ" is not derived.
12. `I.TEST.heldout.roots` (I278): `Num.held_out_roots` proves only that the two roots solve 3(b + x²) = 2(u + x)², not that they are all the solutions.
13. `I.MODE.cycles` (I379): the final arithmetic 3s/4 and s only; the two loop integrals of one returning wave are not formalized.
14. `I.OWNER.coherent` (I341-343): the integrand identity at a point, not the integral identity.
15. `G.CENTRE.proper` (G283-285): `Rec.proper_time_derivative` has one scalar internal velocity; the manuscript contracts over the internal coordinates.
16. `G.CENTRE.vector` (G304-309): `Rec.monopole_release` is one-dimensional; the boxed law a_mono = −c²∇ln f in local orthonormal axes is not stated.
17. `E.VAR.phase` (E328), `E.VAR.power` (E328-334), `T.EXTRA.284-287` (T284): `Rec.receiver_power` has one electric mode and one receiver mode; the whole electric wave, every modal determinant under the coupling and Φ′ = Ω are not stated.
18. `E.EXT.witness` (E336-342): `Rec.receiver_force_image` gives one z for each value; the family z_{k,±}, its Cauchy data, H_E and I_n are not stated.
19. `E.IMAGE.energies` (E348): the docstring of `Alg.ec_three_phases` says "at equal free energy"; the statement has no energy.
20. `T.REG.blocks` (T372-378): the block sizes 5, 3, 3, 2, 4, 5, 5 are a numeral identity; no map from constants to spaces exists.

**Literal discrepancies that the exact checks expose in the documents.** No physical input changes in any of them.

1. `F.PRINT.SET`, `F.PRINT.SPEED` (contract E1; F14, F540-544, F650, T236). The exact largest spacing is 508.7/96 = 5087/960 = 5.298958333… rad ns⁻¹, and it passes. The literal set ending at 5.2989583 omits the passing interval (5.2989583, 5087/960]. The exact bound is v_F/L_F ≤ 5087/(960π) = 1.68671082397598… ns⁻¹; the literal "≤ 1.68671" fails at the endpoint. F14 carries the same decimals and is not among E1's listed locations. Closure: read the decimals as rounded displays, or print 508.7/96 and 5087/(960π).
2. `Q.REVERSE.UNIT` (contract E1; Q350, Q458, Q681, Q748). Under u − d = 1, Q_p̄ = −(2u + d) = 1 − 3u, which is −1 only at u = 2/3; u = 1, d = 0 gives −2. What holds for every share value is Q_p̄ = −Q_p. The fixed value −1 needs the measured proton total 2u + d = 1 or the DN-4 thirds.
3. `G.WIDTH.ONE` (contract E1; G325). Five comparisons lie outside one quoted width (−1.300, 1.520, 1.138, 3.944, −1.213), one outside two and three. "The one comparison that differs at its quoted width" holds for the two- or three-width predicate.
4. Q447: the printed s_* = 1.0545718176461565·10⁻³⁴ J s; h/(2π) = 1.05457181764615639…·10⁻³⁴, so the correctly rounded display ends …564.
5. F537, F544: the upper end 35.1991 is an outward rounding of 35.19904932…; the nearest rounding is 35.1990.
6. T446: "the separate total-state column averages 0.005384". 0.005384 is the paper's printed bottom row; the 13 printed entries average 0.0053813 (0.0053816 weighted by n). Lean takes 0.005384 as an input.
7. T222: "changes 15 roster vectors". Fifteen entries change; they carry 14 distinct vectors (Λ⁰ and Σ⁰ share (0, 1, −1, 0, 0)). Lean proves both numbers.
8. T341: the evidence links point to `properties_baryons.md` and `decays_baryons.md`, which do not contain S065; the data are in `properties_exotics.md` lines 96-110 and `decays_exotics.md` lines 51-59, and every number agrees with them.
9. G253-263: six quoted values of section V are not among the 34 comparisons, and no rule is stated for leaving them out (G173 gives one only for the 1.5 values; G259 counts five quoted intervals in 1.5-1.7 and G260 evaluates the 2.4 combined value). With them the counts outside one, two and three widths stay 5, 1, 1, the 34 becomes 40, and 10.8, 1.5, 0.09 become 12.69, 1.82, 0.108. The antihydrogen value lies outside one width only with errors combined in quadrature, as G328 states; under the linear envelope that G263 also prints the counts would be 4, 1, 1.
10. G258: Be/Al toward the Sun is called "the same comparison in different units", but −3.1/2.4 = −1.2917 and −5.2/4.0 = −1.300. No count changes.
11. G364-367: the tensor display holds as written in the Frobenius pairing of 3 × 3 matrices; differentiating in the independent components of a symmetric T doubles the off-diagonal entries.
12. E464: "two of the five directions of N3": the two directions named are combinations, not N3's one-at-a-time directions. N − r = 5 is unchanged.
13. C167: the colour-word inventory omits two hits, `properties_baryons.md` line 1054 ("CVC-SU(3) weak magnetism") and `sources.md` line 35 ("technicolor"); neither reads a colour value.
14. T203: the label "−2, each sign separately" is followed by a separate "+2" row with identical values.
15. I205, I274, I278, I644: six "at most" bounds are printed rounded upward (for example 0.16451 for 0.164500395); they remain valid as bounds.
16. F540 describes an enumeration of k = 1…295 that F's program does not run; its tail step is true (5.302/295 = 0.017973 < 0.018), and the Lean proof of the set needs neither.

**Blockers** (section 7 gives each with its location, why it matters, present status and the relationship needed):

- L1, the energy-space bridge `W.TRACE.QCFIGE` (Q, C, F, I, G, E): the finite-energy statements are proved on modal, coefficient or smooth data only. The stated goals carry the energy identity on C¹ data and omit J, the other readings and the evolution, so they would not close the claims even if proved.
- L2, the closed-interval versions (fixed-end spectrum and fields).
- L3, the round spin space and its phase bundle (`S.ROUND`, `S.BUNDLE`, relations (4), witness (7), the left weights): mathlib has no Laplacian on S³.
- L4, the row transcriptions: seven 110-row tables and the 770 cells of T2 have no generator; `FT.row_join_goal` is a template that any choice of functions satisfies.
- L5, data not yet generated from the frozen evidence (the colour census and comparison values, the Σ_c and Coleman-Glashow inputs, the 34 gravity comparisons, per-label spin counts, identifier lists).
- L6, validated numerics (the stroke and pulse endpoint digits, the Gaussian expectations, the eight-place program outputs).
- L7, vector and multi-store forms (the vector centre law of I and G, the Routhian step, additivity over stores, the multi-mode charge-coupling power law).
- L8, the inverses, invariance families and resolutions of the N sections of every space, including the 24 directions of T6 N6.
- L9, what is not yet understood: the physical admission comparisons G_C, G_F, A_I, Adm_G, A_ec, the ownership map and the event maps. These are open in the documents themselves; no rule is proposed for them (rule 10).
- L10, single-step arithmetic and algebra (interval checks, propagated uncertainties, inequalities), each named in its row.
- L11, goals that must be corrected before they can be proved: `FT.sigma_c_spacing_goal` is false on the data (it states d13 + d14 = 2.420; I280 computes d13 − 2·d14 = 0.220 − 2(−1.10) = 2.420), and `FT.spin_metric_family_goal` has no hypothesis.

**Unreviewed laws and imports the verified results rest on (rule 7).** IMPORT: the IP3 clock q = √(1 − V²/C²) (`Ine.CoupledAction`, `Alg.inertia_two_carriage`); the G1 moving-clock comparison (`Rec.centre_momentum_force`, `Rec.monopole_release`); MX-P05 with RP premise 2, γ (`AFl.carried_flavour_clock`, `AFl.RegisteredTimelikeFlight`); RP premise 2 (`Spi.spin_clock_energy_derivative`); the physical canonical evolution, Hamilton's equations (`Rec.receiver_power`, the pulse system of `IVP`); the evaluated listing values (`Cen`, `Num`, `Alg.spin_owner_differences`); the apparatus laws of the historical reductions and OPL-0286 (`His`, `Ran.historical`); the SI defining values (`Num.q_si_values`); the BN signed counts. UNTRACED: Q0, P5, H-ADD and the exhaustion hypothesis; C0 (CC-P01-P05); F0 (I-fl P1-P5), MX-P03/P04, MX-P06, MX-P07/P08, AS-P11; S0, C-LIFT/C-DOMAIN; I0 (IP1, IP2, IP4) and the uniform coupling; G2, GP2-GP6, WM carriage; EQP1-EQP6, MG-P9; DY's encounter models; the primitive identification. HINT: the author's collapse setup (OPL-0006, `msg_714`). Labels missing where the premise enters: P5 in `Rec.receiver_power` and `Alg.f_matched_ceiling`; MG-P9 in `Alg.ec_moment_ratio`; WM carriage in `Rec.carried_residual`; CC-P05 (J_* = Mν/8) in `Alg.three_harmonics`; the spin event inputs (C-TRIG and the buffer maps) in `Alg`; CU-P02/P13, OPL-0286 and the primitive identification in `Ran.historical` and the `His` header (which also calls CU-P01/P12 the "identification"); the CAL labels in `Ran.s_ranks`. CU-P11 is named as a hypothesis in docstrings and in the 2B report, but no formal statement contains it. No law beyond mathematics is used inside any proof.

**General relativity (rule 8).** No Lean statement of the package contains a metric, a geodesic, an equivalence principle, an event horizon, a continuation across L, a body or frame held at rest, or a propagation speed for the update of the collapse. The differences the documents state are kept exactly: equal monopole fall is a conclusion of L = −Eq for every E ≠ 0 (`Rec.monopole_release`, one ruler direction), not a premise; λ_G stays a free constant (`Alg.gc_orientation_ratios`, `Alg.gc_ratio_30_60`: 1 + λχ and 7/5 at the GP6 trial, where a common metric coupling gives 1); the two carriages give 6.36631 and 5 at V = 0.9C (`Alg.inertia_two_carriage_value`); the joint fixtures keep 64 of 128 and the independent-draw share 3/8 against the premise of independent draws on a product space. General relativity's universality premise for the kinds with no fall determination in the evidence (G756, T248) carries the burden there, and the observations that would decide are named in G756, G335 and G768. The step under attack, merging the frames' values into one event horizon, is not touched by any statement of this package, and the documents say their observables do not test it (G758, contract D.GR).

## 1. Scope, independence and method

- **Independence.** The two implementation reports and the contract were used only to find the claims, the formal statements and the stated differences. Every status rests on a reading of the source passage and of the Lean code. Their status labels were not used.
- **Who read what.** Nine helper agents, each reading one document in full (T in two parts) with the Lean code that formalizes it, applied one common brief: the author's rules 7 to 10, the unfounded objections and the Iron Man protocol word for word (by pointer to `RUN_LEAN-3_message.md` lines 1-185), the four statuses with one decision policy, and prompt 3's items 2, 3, 4, 6 and 7. The auditor rebuilt the project, ran the axiom and placeholder audit and the data regeneration, re-read the Lean statements of the mismatches of section 0 (all confirmed), harmonized one status, and wrote this report. The helpers' recomputations from the frozen evidence (scripts kept in the session's scratchpad) agree with every printed number except the literal discrepancies of section 0.
- **Decision policy.** V: the Lean statement, read with its definitions, says the manuscript claim at the strength its derivation carries, or implies it with only notational differences, and its physical premises are explicit hypotheses or documented definitions or fields with their rule-7 labels; numbers are checked by exact arithmetic or strict rounding brackets from generated evidence or the document's own stated inputs. B: no faithful theorem, and the difference is an exact missing definition, dependency or goal (a stated `_goal`, or one named here). M: a theorem offered for the claim (by its docstring, a report row or the contract's signature) states something materially different, and the difference is not a goal that the package itself states. N: empirical, historical or interpretive; its arithmetic, if any, is a separate claim. A claim is split only where the manuscript itself states the sub-step separately.
- **Harmonization.** The flavour helper marked `F.WAVE.var` V while the electric-charge helper marked the same difference in `Q.VAR.euler` M. Both are fixed-end intervals whose fields Lean requires to be smooth past the ends; `F.WAVE.var` is M here. On the periodic and twisted loops (C, I, G, E) the spatial carrier is exact and the claims stay V.
- **Not done.** No file under `Patterns\` was changed. No `lake update`, `lake clean` or `lake exe cache` was run. No outside service was contacted.

## 2. Deliverable C: reproducible project and build instructions, and what the rebuild showed

**Pinned configuration** (unchanged by this audit): `lean-toolchain` = `leanprover/lean4:v4.37.0-rc1` (Lean 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`); `lakefile.toml` requires mathlib at `rev = "v4.37.0-rc1"`, and `lake-manifest.json` pins it to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (with plausible, LeanSearchClient, importGraph, ProofWidgets4, aesop, Qq, batteries and Cli at their manifest commits). The prebuilt mathlib is in `.lake/packages/mathlib`; no network access is needed. `lakefile.toml` also declares the library `Pilot`, which is not part of the package and is not imported by `Patterns.lean`.

**Package integrity.** `sha256sum -c SHA256SUMS.txt` in the package folder: all 124 entries match, including the eight reading pages that the contract (A1) listed as absent; they are present now.

**Commands** (Git Bash, from `~/lean/patterns`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build Patterns                                    # log: reports/logs/LEAN-3_build.log
for f in Patterns/Basic.lean Patterns/Finite/*.lean Patterns/Analysis/*.lean Patterns.lean; do
  lake env lean "$f"                                   # logs: reports/logs/LEAN-3_elab_<path>.log
done                                                   # summary: reports/logs/LEAN-3_elab_summary.log
lake env lean reports/LEAN-3_axiom_audit.lean          # log: reports/logs/LEAN-3_axiom_audit.log
# data regeneration on scratch copies, compared byte for byte with the modules (log: reports/logs/LEAN-3_regenerate.log):
PKG="~/Desktop/Claude Code Handoff docs/Internal_dimension_to_particles"; EV="$PKG/evidence/III-pat"
python -I reports/scripts/gen_flavour_windows.py "$EV" <copy of Patterns/Finite/Flavour.lean>
python -I reports/scripts/gen_census.py "$EV" <copy of Census.lean>;   python -I reports/scripts/gen_roster.py "$PKG" <copy of Roster.lean>
python -I reports/scripts/gen_historical.py "$EV" <copy of Historical.lean>; python -I reports/scripts/gen_gravity.py "$PKG" <copy of Gravity.lean>
python -I reports/scripts/gen_numerics.py "$EV" <copy of Numerics.lean>
```

**Results.**

| Check | Result |
|---|---|
| `lake build Patterns` | "Build completed successfully (18335 jobs)", exit 0. Lake replayed the project modules from traces that match the current sources (about 10 s). The 1,502 warning lines are linter notices (unused tactics, `<;>` style, two deprecations) and the module-system notice "imports `Mathlib` … consider adding `module`"; there is no error. |
| Re-elaboration from source, 22 files (`Patterns/Basic.lean`, the 10 `Finite` and 10 `Analysis` modules, `Patterns.lean`) | every file exit 0, no error. `Census.lean` takes 148 s (kernel `decide +kernel` over the 1,280 listing rows), every other file under 20 s. This is the from-source check that `lake clean`, which is not permitted here, would otherwise give. |
| Inclusion | `Patterns.lean` imports `Patterns.Basic` and all 20 modules; these are exactly the 21 files under `Patterns/`. No intended proof module is present on disk without being imported. `Patterns.Basic` holds only `def hello := "world"`. |
| Axiom audit (`reports/LEAN-3_axiom_audit.lean`, a new file: it walks every constant of the 22 `Patterns` modules with `Lean.collectAxioms`) | 1,483 theorems (644 with names not marked internal, which still include structure lemmas such as `mk.inj` and `sizeOf_spec`), 612 definitions, 87 other constants. **0** `axiom` declarations; **0** constants whose axioms leave {`propext`, `Classical.choice`, `Quot.sound`} (so no `sorryAx` and no `Lean.ofReduceBool`, that is no `native_decide`); **0** theorems whose statement or proof refers to a `…_goal` definition. The two `Targets` modules contain only goal definitions and compiler-generated lemmas. |
| Source scan | no `sorry`, `admit`, `native_decide`, `#exit`, `axiom`, `opaque`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, `run_cmd`, `elab`, `set_option debug`. Two local tactic macros `close_convert` (`IVP.lean` line 32, `Receivers.lean` line 31) expand to `funext`, `simp only`, `field_simp`, `ring_nf`; they add no trust. |
| Data blocks | the six generators regenerate the data blocks of `Fla`, `Cen`, `Ros`, `His`, `Gra`, `Num` byte for byte from the frozen package. The generators read the frozen evidence and, where a target states its own inputs, those inputs: the roster block of `work/III-search.md`, the T6 program's lists in T, and the GC program's `@groups` and `@distinct` lists in G. |

So **every theorem outside the two `Targets` modules has an accepted proof**, checked by the kernel on the three standard foundations. What the proofs mean is the subject of sections 3 to 8: a successful build is not verification of the package while claims are omitted or mistranslated.

## 3. Deliverable A: the claim-by-claim verification report

One row per claim, in the order of the JSON index. The last column names the Lean theorems for a V row, the difference for an M row (section 0 gives each in full), the missing relationship and its ledger entry (section 7) for a B row, and the kind of statement for an N row. "True" in a B row means that the audit's recomputation outside Lean confirms the document; it is not a Lean result.

### 3.1 Q, the electric-charge space (96 claims: V 46, B 38, M 3, N 9)

| ID | Lines | St | Lean, or what is missing |
|---|---|---|---|
| V.Q.bins | Q11, Q187-192, Q590, Q593 | V | `Cen.charge_histograms`, `charges_known`, `row_counts`, `row_25_is_Q123`: (3,22,3,3,44,3,3,25,3) and (26,259,3,3,565,3,3,282,26) |
| V.Q.whole | Q5, Q12, Q198 | V | `Cen.fractional_and_whole`: 97 whole rows in five positions; 12 fractional rows, three per bin |
| V.Q.fracids | Q12, Q198, Q223-226, Q592, Q595 | B | L5: that the 12 fractional rows are Q001-Q005, Q007 and their conjugates is not stated (a `decide` over the `Cen` rows) |
| V.Q.pairs.counts | Q12, Q221, Q591, Q594, Q757 | V | `Cen.conjugate_census`, `conjugate_values`, `all_paired_narrow`, `all_paired_wide`: 48/500 pairs found by entry and MC, never by charge; opposite charge on all 548 |
| V.Q.pairs.ids | Q221 | B | L5: Q's own unpaired categories and the five names are not stated (Lean uses T214's categories; the counts agree on the data) |
| Q.ROW.1-110 | Q72-181 | B | L4: `FT.row_join_goal`; only the source side is proved (`Cen.frozen_lines`) |
| Q.OBS | Q43-68, Q72-181, Q183, Q229, Q350 | N | instrument readings, reductions, channels, tag identifications |
| Q.EXTRA.52 | Q52 | B | L10: −2.5·10⁻²² e and 1.1·10⁻²¹/√2 = 7.78·10⁻²² e (true) |
| Q.EXTRA.57 | Q57 | B | L10: √(0.02² + 0.08²) = 0.08246 (true) |
| Q.EXTRA.200 | Q200, Q456, Q584, Q607 | B | L10: [−1.5, 0.7] and [−1.0, 3.2] contain 0 (true) |
| Q.EXTRA.204-215 | Q204-215 | B | L10: 70 and 76, Q_mol = 70(q_p + q_e) + 76q_n and its bound on the additive reduction (IMPORT) (true) |
| Q.EXTRA.217 | Q217, Q372 | B | L10: \|mΔ\| ≤ B < Δ gives m = 0 (true) |
| Q.EXTRA.227 | Q227 | B | L10: \|0.64 − 2/3\|/0.08246 = 0.3234 ≤ 0.33 (true) |
| Q.VAR.euler | Q241-246 | M | `Var.electric_variation`, `electric_euler`: fields smooth on all of ℝ² (0 (b) 1) |
| Q.VAR.momentum | Q246 | V | `Var.momentum_density`: π = αu_τ |
| Q.VAR.Jdot | Q248-252 | M | `Var.electricJ_hasDerivAt_zero`: the wave equation imposed on all of ℝ² (0 (b) 1) |
| Q.VAR.Jdot.modal | Q252 | V | `Ele.free_evolution_conserves`, `evolveMode_invariants`, `oscillator_invariants`: the convergent modal argument |
| Q.SPECT.spectrum | Q254 | B | L2: `AT.dirichlet_spectrum_interval_goal`; proved for eigenfunctions on ℝ (`Spe.dirichlet_spectrum`) |
| Q.SPECT.orth | Q260, Q732 | V | `Spe.sine_orthogonality`, `sine_derivative_orthogonality` |
| Q.SPECT.modalsums | Q256-266 | B | L1: no theorem derives J_Q = ΣJ_n, E_Q = ΣE_n from α∫ε(u, u_τ), even for finite sums |
| Q.SPECT.osc | Q267 | V | `Ele.oscillator_invariants` |
| Q.SPECT.bound | Q268-272 | V | `Ele.mode_bound`, `electric_energy_bound`, `Alg.ellipse_floor`: on summable modal data, the passage's own sums |
| W.TRACE.QCFIGE.Q | Q243, Q252, Q273, Q308, Q342 | B | L1: H¹₀ × L² ↔ modal data with the energy identity and the transport of J_Q, J[g_k] and the evolution |
| Q.SPECT.equality | Q308 | V | `Ele.electric_equality_case`, `mode_bound_eq_iff` |
| Q.ELL.eq1 | Q275-279 | V | `Alg.modeX_hasDerivAt`, `single_mode_readings` |
| Q.ELL.senses | Q280, Q308 | V | `Alg.three_senses` |
| Q.ELL.range | Q280, Q629 | V | `Alg.circular_witness`, `three_senses`, `single_mode_realizable` |
| Q.TURN.integral | Q284-290 | V | `Ele.signed_turn_integral`: 2πJ_Q for every modal state |
| Q.TURN.eq2 | Q291-296 | V | `Ele.signed_return_iff`, `whole_turn_charge`: the first equivalence is mathematics; P5 (UNTRACED) is a separate hypothesis; CU-P11 enters no statement |
| Q.TURN.image | Q5, Q13, Q296, Q356, Q679 | B | L10: R(A_q) = Δℤ on `ModalState`; only the inclusion follows from `whole_turn_charge` |
| Q.TURN.return | Q296, Q664 | B | L10: R_{2π} is the identity on every mode, so ordinary return cannot select the lattice |
| Q.ELL.sectors | Q298-308, Q618 | V | `Alg.sector_scaling`, `sector_rows`, `circular_witness` |
| Q.PHOTON | Q310, Q358, Q747 | B | L10: fixed-end zero energy gives u = 0 (only the periodic mean-zero version exists, `Var.zero_of_energy_zero`) |
| Q.SHARE.budget | Q314 | B | L10: \|j\| + \|J_Q − j\| ≤ ΣE_n/ω_n |
| Q.SHARE.range | Q314-318, Q622, Q759 | V | `Alg.signed_shares`, `share_realization`, `single_mode_realizable` |
| Q.SHARE.cross | Q318 | V | `Alg.eps_add` |
| Q.SHARE.example | Q322-333, Q759 | V | `Alg.three_mode_example`, `reflection_reverses` |
| Q.SHARE.mult | Q333 | V | `Ele.third_phase_multipliers`, `Num.phase_multipliers` |
| Q.SHARE.mult.neg | Q333 | B | L10: the conjugate multipliers for −1/3 and −2/3 are not 1 |
| Q.SHARE.ordinary | Q335, Q654, Q683 | V | `Alg.ordinary_action_counterexample` |
| Q.MOM.finite | Q337-341, Q373 | V | `Spe.signed_cosine_readout`, `periodAverage_cross`, `cosine_moment_integral`: every finite superposition, every k ≥ 1 |
| Q.MOM.FE | Q342 | B | L1: `AT.signed_cosine_readout_finite_energy_goal`, and the identification of J[g_k] with the modal series |
| Q.DELTA.identity | Q346-348 | V | `Alg.delta_share_identity` (H-ADD, UNTRACED) |
| Q.DELTA.exhaustion | Q350 | V | `Alg.delta_exhaustion` (exhaustion, UNTRACED, an explicit hypothesis) |
| Q.DELTA.tests | Q350, Q458 | V | `Alg.nucleon_inverse`, `pion_relations` |
| Q.REVERSE | Q350, Q458, Q653 | V | `Alg.reversed_proton`, `reversed_proton_unit` |
| Q.REVERSE.UNIT | Q350, Q458, Q681, Q748, Q468 | V | E1 established exactly: `Alg.difference_alone_counterexample`, `difference_alone_value`, `antiproton_closure`, `signed_circle_inverse` |
| Q.DELTA.bottom | Q350 | B | L5: `FT.bottom_share_family_goal`, with the III-bottom family supplied as data |
| D.PARTICLE.Q | Q352-362 | N | outcome dispositions per object |
| Q.A.370 | Q370 | B | L8: κs = \|q_b − q_a\|/d_m |
| Q.A.371 | Q371, Q422 | V | `Alg.oil_voltage_inverse` |
| Q.A.constraints | Q372-381, Q399-414 | N | eligibility of evidence; QED and GR content of reductions |
| Q.EXTRA.414 | Q414 | B | L10: [1.7, 2.3]·10⁻¹² contains no integer (true) |
| Q.SCALE.register | Q389-397 | N | register of the five constants |
| Q.EXTRA.397 | Q397 | B | L8: u → bu, α → α/b² leaves S_Q unchanged |
| Q.SCALE.rows | Q418-422, Q464-470, Q553-560 | B | L8: the design rows are entered by hand (correct; equal to the program's matrix at Q560), not derived as log-derivatives |
| Q.SCALE.ranks | Q422, Q462, Q596-599, Q665, Q761 | V | `Ran.q_ratio_rank`, `q_absolute_rank`, `q_abs_stop_rank`, `q_resolving_det`, `q_resolving_rank`, `q_design_ranks`: 0, 1, 2, 5 |
| Q.SCALE.family.eq1 | Q426-436 | V | `Num.q_scaling_family` on single-mode preparations |
| Q.SCALE.family.general | Q431-437 | M | `Num.q_scaling_family`: single-mode ellipse only (0 (b) 2) |
| q-O3 | Q680 | B | L8: the observable map F on reference-unit readings and its fibre theorem |
| Q.SCALE.N4 | Q443 | B | L10: Δ/q_p = 1 on m_p = 1 |
| Q.SCALE.SI.kappa | Q445-452 | V | `Num.q_si_values` (SI defining values, IMPORT) |
| Q.SCALE.SI.sstar | Q447 | V | `Num.q_si_values`, to the fifteenth decimal |
| Q.PRINT.SSTAR | Q447 | V | `Num.q_si_values`: the correctly rounded display ends …564 |
| Q.SCALE.tests | Q456 | V | `Num.q_separate_tests` (inputs equal the evidence; no rule-7 label) |
| Q.SCALE.tests.D | Q458 | B | L10: the closing residual D = q₂J₁ − q₁J₂ and its variance |
| Q.SCALE.inverse | Q464-471 | V | `Num.q_resolving_inverse`, `Ran.q_resolving_rank` |
| Q.EXTRA.471 | Q471 | B | L8: ω_n(λL, λv) = ω_n(L, v) |
| Q.SCALE.resolution | Q473 | V | `Num.resolution_criterion`, `resolution_instances` |
| Q.SCALE.logsens | Q473 | V | `Num.log_sensitivity_sums` |
| Q.SCALE.secondtests | Q473 | B | L8: forward predictions for a second mode and a second ellipse |
| Q.PROG | Q479-607 | V | the program's output lines equal the theorems (lines 592, 595, 607 are B rows above) |
| Q.L.sectors | Q618, Q362 | V | `Alg.circular_witness`, `sector_scaling`, `three_senses` |
| Q.L.noninteger | Q621 | V | `Ele.whole_turn_charge`, `signed_turn_integral`, `Alg.circular_witness` |
| Q.L.setdiff | Q624-629, Q762 | B | L10: R(A_q) \ ΔK = {mκs : \|m\| ≥ 3}, on Q.TURN.image |
| Q.L.S027 | Q631 | B | L5: `FT.colour_census_goal` |
| Q.L.eq5 | Q639-644, Q668 | V | `Rec.empty_signal` |
| Q.L.CMS | Q644 | B | L10: 1 fb × 5.0 fb⁻¹ = 5⟨aε⟩ |
| Q.L.Lee.count | Q644 | B | L10: 70.1 mg gives 4.22·10²² nucleons (true); the input of `Num.lee_expectation` |
| Q.L.Lee.mean | Q644 | V | `Num.lee_expectation` |
| Q.L.search | Q646 | V | `Ros.five_mode_counts`, `blind_daughters`, `Cen.charge_histograms` |
| D.RATE.Q | Q612-647 | N | selections, exposures, confidence procedures |
| Q.C.SM | Q652 | B | L10: comparison arithmetic on IMPORT premises |
| Q.C.conj | Q653 | V | `Alg.reflection_reverses` |
| Q.C.quant | Q654 | V | `Alg.single_mode_realizable`, `ordinary_action_counterexample` |
| Q.C.EM | Q656 | V | `Ele.electric_energy_bound`, `Alg.single_mode_realizable`, `Ele.whole_turn_charge`: E_Q is no function of q (modal data) |
| D.MET.Q | Q49-57, Q404, Q652-656, Q703-704 | N | calibrations, QED and GR content of reductions, the GR-dependent pulsar bound (comparison only) |
| Q.D.gaps | Q664-668 | N | Appendix D gap statements |
| q-O1 | Q678 | B | L4: witness readings inside acceptance regions, on Q.ROW |
| q-O2 | Q679 | B | L10: P ⊆ R(A_q) and R(A_q) \ P, on Q.TURN.image |
| q-O4 | Q681 | B | L10: Q's anchor and test identifier sets and their disjointness |
| Q.SCOPE.notrequired | Q683 | N | obligations not required |
| Q.PREMISES | Q689-728 | N | premise register and law list |
| Q.S4.clock | Q732 | B | L10: a clock change dτ = f dt multiplies frequencies and Hamiltonian energies by f |
| Q.ALIAS.verified | Q5, Q9-15, Q687, Q738, Q744-749, Q756-761, Q766-768 | V | restatements of V rows above with no new endpoint or quantifier |
| Q.ALIAS.blocked | Q13-14, Q750, Q762 | B | restatements of Q.TURN.image, Q.L.setdiff, Q.EXTRA.217 |

### 3.2 C, the colour space (100 claims: V 34, B 43, M 4, N 19)

| ID | Lines | St | Lean, or what is missing |
|---|---|---|---|
| V.C.populations | C5, C165, C673, C826 | V | `Cen.row_counts`, `row_25_is_Q123`, `frozen_lines` |
| V.C.counts | C183, C220, C222-246, C252, C299, C673-675, C827 | B | L5: 1,400 points, 45 series, 876, 16, 9 and 29+8+70+61+50 (true); `FT.colour_census_goal` is a template on free numbers |
| V.C.spin10 | C289, C673 | B | L5: the ten B033/S024 rows with j = 3/2 (true) |
| V.C.schema | C5, C11, C45-50, C167, C177 | B | L5: no colour column in either listing (true) |
| V.C.inventory | C167, C177-179, C183, C309 | N | reading of notes and templates (see the C167 discrepancy, section 0) |
| V.C.codes | C45-48, C165 | B | L5: 96 W, 12 Q, 1 G, 1 X and the keyed lines 40-116 (true) |
| C.ROW.1-110 | C54-163 | B | L4: `FT.row_join_goal` (the audit's join agrees with all 110 rows) |
| C.OBS | C45-50, C54-163 | N | absence of a calibrated colour instrument; classification assignments IMPORT |
| C.CONE.scalar | C373-378 | V | `Alg.colour_cone`, `colour_directional_unique` |
| C.CONE.witness | C379-384, C694-696 | V | `Col.colour_fibre` (the ⊇ direction with unit vectors), on coefficients |
| C.CONE.image | C386-388, C690, C699, C853 | B | L1: R(S \| E = e) = [−e/ν, e/ν] on the function space S; needs the function-level two-squares bound and a smooth witness |
| C.CONE.examples | C397-401, C405 | V | `Alg.colour_examples` |
| C.EXTRA.397 | C397-403 | B | L10: the standing-wave functions and E± = 1/4 from the integrals |
| C.EXTRA.403 | C403, C697 | B | L10: E = 0 forces w = p = 0 on the twisted loop |
| C.EXTRA.405 | C405, C695 | B | L10: the marked reflection maps a_m to a_{−m}, interchanges E₊, E₋, reverses J |
| C.FIBRE.coeff | C384 | V | `Col.colour_fibre`, `direction_vector`, `directional_sums`: the coefficient statement of the source |
| C.FIBRE.space | C321, C363-369, C384 | B | L1: "this exhausts the fibre" on H¹_tw × L²_tw; the stated goals carry the energy only |
| C.FIBRE.factor | C420 | V | `Alg.factors_on_fibres` |
| C.FIBRE.neutral | C420 | V | `Alg.common_neutral_no_function` (BN counts IMPORT) |
| C.EXTRA.420 | C420 | V | `Ros.classified_residual`, `roster_size` |
| C.SPLIT.fixed | C390-395 | V | `Col.colour_fixed_action`, `Alg.colour_two_band_realization`, `colour_fixed_action_floor`: the source's own two-band construction |
| C.EXTRA.390 | C390-392 | B | L10: I = Σ\|b_m\|² as the oscillator cycle action and its basis invariance |
| C.SPLIT.three | C411-416 | V | `Alg.three_harmonics` (J_* = Mν/8 enters as an unlabelled CC-P05 input) |
| C.SPLIT.k | C416, C830 | V | `Alg.k_harmonics`, `Col.directional_sums` |
| C.SPLIT.five | C418 | V | `Alg.band_signed_action`, `sixth_compensates` |
| C.VAR.boundary | C329 | V | `Var.twisted_product_periodic` |
| C.VAR.euler | C325-329 | V | `Var.colour_variation`, `colour_euler` (the twisted spatial carrier is exact) |
| C.VAR.power | C343-352 | V | `Var.colour_energy_power`, `colour_J_power` |
| C.VAR.drives | C352-355 | V | `Col.opposite_drives_power` |
| C.EXTRA.348 | C348 | B | L10: J and its sign as the generator of w(θ) ↦ w(θ − δ) (J is a definition) |
| C.SPECT.return | C331 | V | `Col.harmonic_twisted_iff`, `Spe.twisted_spectrum` |
| C.SPECT.freq | C331 | M | `Col.harmonic_frequency`: the substitution into the free equation is not stated (0 (b) 8) |
| C.SPECT.reduction | C331 | V | `Col.twisted_to_periodic` |
| C.SPECT.complete | C331 | B | L1: completeness of e^{imθ}, m ∈ ℤ + 1/2, in L²_tw |
| C.SPECT.inverse | C333-341 | V | `Col.twisted_reconstruction` |
| C.SPECT.solution | C339-341, C369 | B | L1: the synthesis as the complete free solution; directed ∘ synth = id and reality |
| C.SPECT.twosquares | C358-361 | M | `Col.directional_sums`: E± are coefficient sums by definition (0 (b) 7) |
| C.SPECT.modal | C363-368 | B | L1: the integrals equal the modal sums ("orthogonality gives") |
| C.SPECT.isometry | C369 | V | `Col.free_evolution_isometry` (coefficient carrier) |
| C.LIFT.leaf | C428-431 | V | `Col.leaf_reading` |
| C.EXTRA.433 | C433-435 | B | L10: the chart forms obtained by removing the phase χ |
| C.LIFT.forms | C435-439 | V | `Col.chart_forms` (chart components) |
| C.LIFT.period | C439-443 | V | `Col.chart_period` |
| C.LIFT.return | C443 | V | `Col.chart_return_iff`, `leaf_reading_range` |
| C.LIFT.noleast | C443, C725 | V | `Col.no_least_action` (coefficient carrier) |
| C.LIFT.scale | C443 | M | `Col.no_least_action`: factor 1/2 for the action only (0 (b) 9) |
| C.LIFT.overlap | C405 | V | `Col.registered_overlap`, `Num.colour_overlap` |
| C.EXTRA.445 | C445-449, C462 | N | the stated stop: G_C is not yet understood |
| W.TRACE.QCFIGE.C | C319-323, C331, C363-369, C384 | B | L1 |
| C.COMP.light | C207-214 | B | L10: R = N_cΣQ_f², 2/3, N_eff = 3R/2 |
| C.COMP.BAI | C214 | B | L5: 3.570, 0.090, 0.225 (true); `FT.colour_comparison_values_goal` unproved |
| C.COMP.peak | C216, C220 | B | L5: 16 points between 3455.6 and 3540.1, 166-170 × 20.785 (true) |
| C.COMP.pion | C268-283 | B | L5: 8.33716·10⁻¹⁷ s, N_c/3, (N_c/3)² (true) |
| C.COMP.binom | C291 | V | `Alg.alternating_three_count` |
| C.COMP.alt | C291 | B | L10: C(d, 3) independent alternating three-tensors |
| C.COMP.tensor | C295 | B | L10: track-tensor eigenvalues (1,0,0) and (1/2,1/2,0) |
| C.COMP.rebin | C295 | B | L10: aligned four-cell rebinning |
| C.COMP.herm8 | C721 | B | L10: `FT.traceless_hermitian_dimension_goal` (stated exactly) |
| C.COMP.det | C722 | M | `Alg.det_swap_rows`: not the det U law (0 (b) 10) |
| C.EXTRA.297 | C297 | B | L10: the daughter electric sums |
| C.EXTRA.196 | C194-205 | B | L10: the reductions from n_x − b_x = Lε_xC_xσ_x |
| C.RANK.eligible | C515, C676 | V | `Ran.c_ranks`, `rank_no_rows` (the empty eligible set is the evidence judgment) |
| C.RANK.prospective | C509-514, C676 | V | `Ran.c_ranks`: det 1, rank 3 of the printed matrix |
| C.RANK.matrix | C502-512 | B | L8: the prospective entries are copied from the printed matrix, not derived |
| C.RANK.family | C515-519, C738 | B | L8: the three positive multiplier directions |
| C.EXTRA.502 | C502-507 | B | L8: the forward equations ℓ = 2πa, ω_h = νh, E_ref = Mν²h²A₀² |
| C.EXTRA.521 | C521-526 | B | L8: the inverses and the (sw, M/s²) invariance |
| C.EXTRA.530 | C530-536 | B | L8: the resolutions |
| C.EXTRA.487 | C487-500 | N | the N1 register |
| C.EXTRA.528 | C466-481, C528, C538 | N | anchor eligibility |
| C.EXTRA.708 | C703-708 | V | `Rec.empty_signal` |
| C.EXTRA.710.lee | C303, C710 | V | `Num.lee_expectation` |
| C.EXTRA.710.exposure | C710 | B | L10: 138σBAε; 0.01426; 4.22·10²² (true) |
| C.EXTRA.722 | C722-723 | B | L10: zero separation derivative at fixed preparation |
| D.LIST.C | C181-312 | N | apparatus and provenance |
| D.PARTICLE.C | C453-462 | N | outcome dispositions |
| D.RATE.C | C688-712 | N | search reach |
| D.MET.C | C716-726 | N | Appendix C comparisons |
| C.O1 | C749 | B | L5: D_whole = ∅ and the vacuous placement |
| C.O2 | C750 | B | L9: ∅ ⊆ R(A_C); the image stops at G_C |
| C.O3 | C751 | B | L8: rank 0 is verified; the three surviving families are not stated |
| C.O4 | C752 | N | empty anchor and holdout sets |
| E2.M1.C | C331-395 | B | L1 |
| E2.P1.C | C730-739 | N | G_C undetermined |
| E2.P2.C | C735-737 | N | tagged measurements |
| E2.P4.C | C737-739 | N | candidate yields |
| E2.P9.C | C220-249, C737 | N | absent primary products |
| C.PROG.rows | C673 | V | `Cen.row_counts`, `row_25_is_Q123` |
| C.PROG.counts | C673-675 | B | L5: as V.C.counts |
| C.PROG.rank | C676-677 | V | `Ran.c_ranks` |
| C.PROG.fixtures | C646-667, C678-681 | V | `Alg.colour_examples`, `three_harmonics` |
| C.ABS | C5-16 | B | alias block; the interval on S is C.CONE.image |
| C.TRACE6 | C812-820 | B | alias block |
| C.TEST7 | C822-833 | B | alias block |
| C.SUM8 | C835-862 | B | alias block; the image E ≥ ν\|J\| of the twisted Cauchy domain |
| C.APPD | C730-739 | N | Appendix D gap statements |
| C.EXTRA.754 | C743-760 | N | scope and obligations not required |
| C.PREM | C762-810 | N | premise register |
| C.EXTRA.33 | C18-35, C315 | N | the author's setup (HINT) and definitions |
| C.EXTRA.173 | C173 | N | definitions of D_whole and D_share |

### 3.3 F, the flavour space (99 claims: V 41, B 35, M 7, N 16)

| ID | Lines | St | Lean, or what is missing |
|---|---|---|---|
| V.F.isospin | F378-383, F769-770 | V | `Cen.isospin_histograms` |
| V.F.timing | F200, F211, F771 | V | `Fla.timing_measurement_lines`: 18, 32, 51, 35 |
| V.F.join | F41, F385, F768, F904, F914 | V | `Cen.row_counts`, `frozen_join` |
| V.F.types | F185, F370-374, F393-394 | B | L5: the type, tag and name counts per list |
| V.F.isolabels | F385 | B | L5: the identities of the `0,1` row and the five `?` rows |
| V.F.noindex | F375-376, F397, F674 | N | evidence schema |
| V.F.rates | F191-200, F395 | V | `Fla.lamV`, `delV`, `lamAC`, `delAC`, `window_endpoints`, `window_ac_endpoints`, `kaon_no_cpt_endpoints` (exact ħ s⁻¹ → rad ns⁻¹) |
| V.F.fcol | F195-198 | B | L10: the f = λ/(2π) column |
| F.EXTRA.211 | F204-207, F211-352 | B | L4: the 136-line transcription and its unit rule |
| F.EXTRA.179 | F179 | B | L10: 4.2·10⁻¹³ × 7.5·10¹⁴ = 315 |
| F.EXTRA.364 | F364 | B | L5: dE_*Ω = σ/(2ħ) with an ħ that F does not state |
| D.LIST.F, D.CHANNEL.F | F45-50, F169-185, F189-209, F356-364, F396 | N | tags, selections, evaluated listings |
| F.ROW.1-110 | F56-165 | B | L4: `FT.row_join_goal` |
| F.OBS | F56-165, F171-183, F356-364 | N | instrument and channel conventions |
| F.EXTRA.395 | F395 | V | `Fla.window_endpoints`, `windows_disjoint` |
| F.EXTRA.395-533.noCPT | F395, F533 | B | L10: 5.299 < 8.81, and 5.279 ≤ 5.290 ≤ 5.299 |
| F.EXTRA.398 | F398 | V | `Ros.classified_residual`, `roster_distinct` (AS-P11) |
| F.EXTRA.400 | F400 | V | `Ros.blind_daughters` |
| F.WAVE.var | F414-421, F877 | M | `Var.flavour_variation`, `flavour_euler`: fields smooth on all of ℝ² (0 (b) 1; harmonized with Q.VAR.euler) |
| F.WAVE.spectrum | F423-426, F905 | B | L2: `AT.dirichlet_spectrum_interval_goal` |
| F.WAVE.modes | F425 | V | `Spe.flavour_modes_orthonormal` |
| W.TRACE.QCFIGE.F | F406, F414, F428-431, F444 | B | L1 |
| E2.M1.F | F406-447 | B | L1 |
| F.WAVE.modalE | F13, F437, F444, F482, F879, F934 | M | `Var.flavour_energy_const`: total, not modal, energy (0 (b) 3) |
| F.WAVE.action | F433-442, F454 | B | L10: E_n = 𝓘ω²A²/2 along the orbit and J_n = E_n/ω_n |
| F.WAVE.reading | F408, F444, F579, F926 | B | L10: \|r_n\| = ω_nA_n at q_n = 0; E_F = 0 forces every quadrature to zero |
| F.WAVE.witness | F450-458, F533 | V | `AFl.two_line_witness` |
| F.WAVE.return | F5, F13, F475, F905, F914 | B | L1: `AFl.flavour_period_iff`, `shortest_return` hold on the quadrature carrier with the evolution defined; the state level needs L1 and the modal-evolution lemma |
| F.PORT.expand | F464-468 | B | L10: \|z_j\|² = E_j and the modal ODE behind `AFl.evolveF` |
| F.PORT.fringe | F470-475, F930, F934 | V | `AFl.two_line_fringe` |
| F.PORT.single | F475 | V | `AFl.single_line_constant` |
| F.PORT.cross | F475, F477-482, F576, F598, F674 | B | L10: a changing count needs a surviving cross term after integrating exposure and receiver |
| F.PORT.count | F477-482, F861-862, F881 | N | the count model (MX-P03/P04, UNTRACED) |
| F.PORT.pair | F13, F786, F926, F934 | B | L10: the beat \|m − n\|v/(2L) for an arbitrary pair |
| F.PORT.copy | F552-558 | M | `AFl.registered_neutral_copy`: one clock reading (0 (b) 4) |
| F.EXTRA.558 | F558 | V | `AFl.pure_wave_energy` |
| F.PORT.phase | F560 | V | `AFl.phase_witness_constant` |
| F.PORT.reflect | F560 | M | `AFl.reflection_sign`, `reflection_reverses_witness`: no coefficient transport (0 (b) 5) |
| F.CLOCK.lagrangian | F492-495 | B | L10: the change of variables to ∫L_F dt (a definition in `AFl.CarriedAction`) |
| F.CLOCK.momentum | F497 | V | `AFl.CarriedAction.momentum_hamiltonian` |
| F.CLOCK.g | F497, F818, F864, F882 | V | `AFl.carried_flavour_clock`: MX-P06 gives the equation g − Vg′ = γ, not the conclusion; F497's own route |
| F.CLOCK.phase | F13, F499-503, F518, F907 | M | `AFl.flight_phase`: the clock is a definition (0 (a) 2) |
| F.CLOCK.labrate | F486, F518, F818 | B | L10: the laboratory-clock alternative g = 1 and its rate γdΩ |
| F.CLOCK.highspeed | F504 | V | `AFl.flight_high_speed` (inherits the definition of F.CLOCK.phase) |
| F.CLOCK.inverse | F505-509, F591, F627 | V | `AFl.flight_inverse` |
| F.CLOCK.inverse-other | F506, F508, F591, F670 | B | L8: the like-extremum spacing, the high-speed inverse, v/L = 2/(dΔτ_F) |
| F.CLOCK.timelike | F510 | B | L10: τ_F > 0 iff \|V\| < c |
| F.CLOCK.reversal | F562-564, F600, F816, F828 | V | `AFl.zero_reversal_rate` |
| F.CLOCK.twomode | F828 | V | `AFl.two_mode_exchange`, `two_mode_circulation_conserved` |
| F.EXTRA.564 | F564, F828 | B | L10: opposite endpoints at fixed modal energies, and the driven path |
| D.ALARM.F | F562-564, F816 | N | the alarm on the measured tag correlations |
| F.GAPS.def | F518-524 | V | `Fla.win`, `window`, `passesW`, `passes`, `mul_mem_Icc_iff`: ∀ window ∃ positive gap, closed intervals |
| F.GAPS.witness | F526-533, F772-774, F922, F934 | V | `Fla.four_gap_witness`, `witness_residuals`, `witness_interval`, `witness_interval_display` |
| F.ALIAS.bottom | F537 | V | `Fla.no_common_bottom_gap`, `bottom_ratios` |
| F.ALIAS.dilation | F538, F642, F922, F934 | V | `Fla.dilation_preserves_rates`, `translation_preserves_gap` |
| F.ALIAS.small | F539, F934 | V | `Fla.small_spacing` |
| F.GAPS.set | F5, F540-544, F646-650, F914 | V | `Fla.four_window_set`, `passes_iff_general`: the exact set over all positive gaps |
| F.GAPS.tail | F540 | B | L10: the enumeration route k ≤ 295 and its tail (not needed by F.GAPS.set) |
| F.GAPS.ratio-values | F544 | V | `Fla.gap_ratio_windows`, `bottom_ratios` |
| F.GAPS.ratio-obey | F544 | B | L10: every solution's gap ratios lie in those windows |
| F.GAPS.branch | F544 | V | `Fla.kaon_one_bound`, `kaon_one_branch`, `kaon_one_branch_attained` |
| F.GAPS.max | F544, F650 | V | `Fla.exact_maximum`, `flavour_scale_bound` |
| F.GAPS.floor | F544 | V | `Fla.flavour_index_floor`: the B_s gap is at least 3352 |
| F.GAPS.index | F544, F585 | B | L10: the occupied index is at least 3353 (needs m = n + d, n ≥ 1) |
| F.GAPS.altK | F544 | V | `Fla.no_cpt_window_set`, `no_cpt_windows_are_data` |
| F.GAPS.AC | F544 | V | `Fla.ac_window_set`, `ac_windows_are_data` |
| F.PRINT.SET | F14, F540-544, F650 | V | E1 established: `Fla.literalSet`, `literal_set_omits`, `flavour_display_endpoint`, `endpoint_rounding` |
| F.PRINT.SPEED | F14, F544, F650 | V | E1 established: `Fla.literal_speed_bound_fails`, `speed_bound_digits` |
| F.PREP.neutrino | F546, F576 | M | `Alg.f_neutrino_witness`: printed windows as inputs (0 (a) 14) |
| F.PREP.bij | F550 | M | `Alg.f_prep_counts`: factorials only (0 (b) 6) |
| F.PREP.pure | F550, F585, F785, F787 | V | `AFl.pure_wave_energy` |
| F.L.allowed | F785, F787, F825 | B | L10: each pure mode and finite blend solves the fixed-end wave equation |
| F.EXTRA.570 | F570, F908 | B | L10: a² scaling, and J₁ = s₀/2 gives exp(2πiJ₁/s₀) = −1 |
| D.PARTICLE.F | F566-579 | N | outcome dispositions |
| F.PREP.ceiling | F581-583 | V | `Alg.f_matched_ceiling` (P5, UNTRACED, unlabelled) |
| F.PREP.count | F584-585 | B | L10: the pigeonhole step N_ceiling ≥ t |
| F.ANCHOR.eligible | F591-603, F617-632, F654-658, F674 | N | eligibility judgments |
| F.RANK.ranks | F15, F636, F754-760, F775-776, F909, F914, F934 | V | `Ran.f_successive_ranks`, `f_frequency_row_same` |
| F.RANK.inverses | F614-615, F630, F654, F660, F672 | B | L8 |
| F.ALIAS.families | F640-641 | B | L8: the two continuous invariance families |
| F.ALIAS.N3set | F644-650 | V | `Fla.four_window_set`, `small_spacing` |
| F.PROGRAM | F680-777 | V | every printed output line equals a proved value |
| F.L.orders | F786 | B | L10: the window orders at 5.290 are exactly {1}, {2}, {96}, {3358, 3359} |
| F.L.blends | F787 | B | L10: equal shares with different phases give different readings |
| F.O2 | F570, F788, F825, F840 | B | L9: G_F and its domain are not yet understood |
| D.RATE.F | F790-806 | N | search inputs |
| F.EXTRA.806 | F806 | B | L10: μ_sig = 140σ_fb⟨Bε⟩ |
| F.EXTRA.808 | F808 | N | restatement and interpretation |
| D.GR.F, D.MET.F, D.WORD.F | F810-818 | N | Appendix C comparisons |
| E2.P1.F | F820-829 | B | L9: complete-packet admission G_F |
| E2.P2.F | F824-829 | N | tagged-placement measurements |
| E2.P4.F | F829 | N | candidate yields |
| E2.P5.F | F607-676, F826 | V | `Ran.f_successive_ranks`, `Fla.four_window_set`, `dilation_preserves_rates`: the stated current end state |
| E2.P9.F | F827 | N | absent detector products |
| F.O1.formal | F824, F839 | V | `Fla.four_gap_witness`, `AFl.two_line_witness`, `two_line_fringe`, `pure_wave_energy` |
| F.O1.physical | F824, F839 | N | physical placement |
| F.O3 | F841 | V | `Ran.f_successive_ranks` |
| F.O4 | F842 | N | empty anchor and test sets |
| F.PREMISES | F33-35, F846-898 | N | premises and law list |

### 3.4 S, the spin space (99 claims: V 30, B 47, M 6, N 16)

| ID | Lines | St | Lean, or what is missing |
|---|---|---|---|
| V.S.frozen | S11, S190-201, S207-211, S619-638, S821, S832 | V | `Cen.frozen_spin_counts`, `spin_vacancies`, `row_counts`, `row_25_is_Q123` |
| V.S.wide | S5, S12, S217, S639, S672, S822 | V | `Cen.wide_spin_counts`, `spin_vacancies` |
| V.S.table | S190-201, S620-638 | B | L5: the per-label wider counts (true) |
| V.S.unknown | S211, S645, S693 | B | L5: the six `?` rows are 70, 71, 106, 108, 109, 110 (true) |
| V.S.tokens | S217, S565 | B | L5: the five other cells are M082 and four B068 (true) |
| V.S.list | S219-221 | B | L5: the 327 wider row numbers outside L_f (true) |
| V.S.match | S160, S578-583, S821 | B | L5: the join on entry, name and J (`Cen.frozen_join` has no J) |
| V.S.elem | S213, S215 | B | L5: the 30 lepton, quark and boson rows and the 97-row counts (true) |
| T.SPIN.S.77 | S213 | V | `Ros.roster_spin_counts` |
| T.SPIN.S.41 | S213, S606-611, S644, S821 | B | L5: `FT.roster_name_spin_goal`; S606-607 supplies the name map its docstring says is missing |
| T.SPIN.S.parity | S12, S213, S358, S419 | V | `Ros.roster_spin_parity`, `Alg.spin_character_parity` |
| T.SPIN.S.helium | S358 | B | L10: j ≥ \|B\|/2 from k = B and the two helium comparisons |
| S.ROW.1-110 | S49-158 | B | L4: `FT.row_join_goal` (the audit's check agrees with all 110 rows) |
| S.OBS.1-110 | S11, S38-45, S49-158, S162-177, S425-445 | N | instrument, channel and provenance |
| S.EXTRA.179 | S179-184 | B | L10: the Noether identity for the rotation-invariant apparatus |
| S.HOPF.chart | S231, S235-238 | B | L3: the chart is the unit round metric and normalized Haar measure |
| S.HOPF.norm | S238-240 | V | `Spi.hopfIntegral` (S238's coordinate density), `hopf_normalization` |
| S.EXTRA.240 | S240 | B | L3: return at 2π gives k ∈ ℤ |
| S.EXTRA.249 | S242-249, S786 | B | L3: the variation on S³ giving (1), and conservation of Q and E |
| S.ROUND.spectrum | S251, S259-264, S311-345, S470, S476, S834 | B | L3: `FT.round_character_spectrum_goal` |
| S.ROUND.mult | S255-258, S470 | B | L3: `FT.round_character_multiplicity_goal` |
| S.ROUND.complete | S258 | B | L3: `FT.round_character_complete_goal` |
| S.ROUND.weights | S258, S265, S280, S352-353 | B | L3: the left weights m = −j…j, T_{2π} = (−1)^ℓ (no goal) |
| S.EXTRA.265 | S265 | B | L3: the monomial is harmonic |
| S.DEG.lattice | S252-256, S354-355, S669, S834 | V | `Alg.spin_degree_lattice` |
| S.DEG.dim | S255, S353, S470 | V | `Alg.spin_bidegree_count` (arithmetic; its reading as a dimension is S.ROUND.mult) |
| S.DEG.parity | S265, S358, S419, S703, S832 | V | `Alg.spin_character_parity` |
| S.DEG.weights | S265 | V | `Alg.spin_weight_count` |
| S.DEG.rows | S326-346, S642 | V | `Alg.spin_witness_rows` |
| S.DEG.j32 | S346, S604, S642, S823 | V | `Alg.spin_three_halves_normalization` |
| S.HOPF.beta | S265 | V | `Spi.beta_integral` |
| S.HOPF.monomial | S259-265, S267 | V | `Spi.spin_highest_norm` |
| S.EXTRA.274 | S272-278, S299 | B | L3: relations (4) (`AT.spin_axis_witness_goal` covers the highest weight only) |
| S.READ.vector | S280, S320 | V | `Alg.bloch_identity`, `doublet_vector_square` |
| S.READ.operator | S280 | V | `Alg.doublet_operator_square` |
| S.FRINGE | S282-287, S470, S830 | V | `Spi.doublet_fringe`, `doublet_fringe_values` |
| S.EXTRA.295 | S295 | B | L10: linearity, Q[cΦ] = \|c\|²Q[Φ] |
| S.EXTRA.301 | S299-301 | B | L10: −Im(b†db) = Q(dχ − a_c) |
| S.CHART.forms | S302-303 | M | `Spi.chart_connection_forms`: a_S not computed (0 (b) 11) |
| S.CHART.curv | S303 | M | `Spi.chart_curvature_integral`: supplied density (0 (a) 12) |
| S.CHART.return | S295, S303-307, S317, S715, S834 | V | `Spi.complete_action_return` (C-LIFT, UNTRACED, as the compared phase) |
| S.BUNDLE | S303, S309, S708-717, S730 | B | L3: `FT.projective_phase_lift_goal` |
| S.CHART.orbit | S309 | M | `Spi.three_halves_orbit`: typed-in weights (0 (a) 13) |
| S.CHART.weaker | S309 | V | `Spi.three_halves_weaker` |
| S.CHART.witness.alg | S311-316, S477-478 | V | `Spi.spin_witness_values`: the step (4) ⇒ (7), with (4) stated as its premise |
| S.CHART.witness | S311-318, S320, S326, S356, S475, S700, S834 | B | L3: (7) for every degree and weight (`AT.spin_axis_witness_goal`; the k = 2 premise of S326 is not named) |
| S.CHART.scalar | S5, S320, S330, S357, S364, S524, S715, S824, S832 | M | `Spi.bounded_scalar`: the wave-equation consequences are hypotheses (0 (a) 11) |
| S.CHART.scalar.const | S320 | V | `Spi.invariant_is_constant` |
| S.CHART.scalar.bound | S320 | V | `Spi.bounded_scalar_velocity` |
| S.EXTRA.346 | S346 | B | L10: the axial Q and the zero analyser matrix element |
| S.EXTRA.353 | S353 | B | L10: the factors 1 ± 1/9 |
| S.EXTRA.359 | S359 | B | L10: 2S_n/Q = P for the stated doublet |
| S.EXTRA.471 | S471 | V | `Rec.projector_expectation` |
| S.EXTRA.364 | S364, S702 | B | L10: rank Π⊥ = 2, the circular phase, E² − c²P² ≥ (Qω)² (WM MS-P3, IMPORT) |
| S.EVENT.map | S379-386 | B | L10: the projectors, ‖P_σb‖²/p_σ = Q and S′_σ = σQn/2 |
| S.EVENT.alloc | S379, S385 | V | `Alg.doublet_allocations` |
| S.EVENT.numbers | S387-389 | V | `Alg.spin_event_numbers`, `Joi.ce_capacity`, `Rec.projector_expectation` (stated inputs unlabelled) |
| S.EVENT.balance | S386, S389 | V | `Alg.spin_event_balance` |
| S.EVENT.momentum | S389 | M | `Joi.ce_branch_balances`: ΔP = 0 by definition (0 (a) 1) |
| S.EVENT.zerodrive | S387 | B | L10: W = 0 gives no crossing |
| S.EVENT.phase | S387 | B | L10: the C-VOL interval measures are p± |
| S.EVENT.setup | S370-375, S389, S788 | N | the author's setup (HINT); no formal statement has a propagation time, a finite-speed spread or a merged map |
| S.OWNER.diff | S397, S413, S605, S643 | V | `Alg.spin_owner_differences` (evaluated inputs, IMPORT) |
| S.OWNER.eq8 | S399-405, S430, S474, S716 | M | `Alg.whole_difference_split`: additivity built in (0 (a) 10) |
| S.OWNER.own | S406 | B | L7: ∂_f[fL₀(y, ẏ/f)] = −E_own for each distinct term, and additivity |
| S.OWNER.eq9 | S408-413 | V | `Alg.spin_store_difference` |
| S.OWNER.pair | S413 | B | L5: the search over the classified quark content (IMPORT data not in Lean) |
| S.OWNER.stop | S397, S413, S716 | N | provenance and scope |
| S.FIN.ranks | S5, S15, S483-496, S514, S601, S640, S825, S832 | V | `Ran.s_ranks`, `sCal`, `sProspective` |
| S.FIN.family | S486-490, S472 | B | L8: the invariance family (10) |
| S.FIN.Iconv | S15, S464, S514, S520 | B | L8: (A, I) → (λA, I/λ²) |
| S.FIN.inverse | S457-459, S470-479, S496, S510, S518-522 | B | L8 |
| S.FIN.N4 | S500-506, S602, S641 | B | L10: h/(2π) and its half to the printed digits |
| S.FIN.vacancy | S650-669, S672, S826 | V | `Cen.spin_vacancies`, `Alg.spin_degree_lattice` |
| S.FIN.ext | S665-668 | B | L10: the rows j = 17/2 and j = 7 and the general p, q |
| S.FIN.image | S654-661, S725, S730 | B | L3 |
| S.READ.interval | S661 | B | L10: the coherent means fill [−jQ, jQ] |
| S.READ.orient | S524, S669 | B | L10: real dimension 2d − 2; ℓ + 1 right characters |
| S.EXTRA.447 | S426, S447, S701, S703 | B | L10: four restated identities |
| S.FIN.metric | S717 | B | L10: `FT.spin_metric_family_goal` has no hypothesis; needs the dispersion of I-sp 693-698 |
| S.EXTRA.693 | S693 | V | `Ros.blind_daughters` |
| S.EXTRA.704 | S704 | B | L7: the gradient form for the spin packet (only one direction exists, `Rec.monopole_release`) |
| D.RATE.S | S674-692, S719 | N | search assumptions |
| D.PARTICLE.S | S45, S348-362, S419, S524 | N | dispositions and preparation counts |
| D.GR.S | S695-706, S792 | N | comparison premises (IMPORT) |
| S.O1 | S725, S729 | B | L3 |
| S.O2 | S730 | B | L3: the conditional family image (11) |
| S.O3 | S731 | B | L8: the family (10) and dim ker M = N − r |
| S.O4 | S732 | N | empty anchor set |
| E2.M2.S | S251-266, S291-318 | B | L3 |
| E2.P1.S | S714-719 | N | physical identification of the spin comparison |
| E2.P2.S | S714 | N | a registered turn or mechanical receipt |
| E2.P3.S | S375-389 | N | seven-space membership |
| E2.P4.S | S719 | N | candidate yields |
| E2.P5.S | S719 | N | the fixing readings |
| E2.P8.S | S397-413 | N | Δ(ΣE_other + U) |
| E2.P9.S | S714 | N | detector-level products |
| S.GAP.D1-D6 | S712-719 | N | gap statements |
| S.TEXT | S18-32, S318, S362, S721-815, S830-834 | N | setup, labels and summaries |

### 3.5 I, the inertia space (108 claims: V 31, B 53, M 6, N 18)

| ID | Lines | St | Lean, or what is missing |
|---|---|---|---|
| I.EXTRA.31 | I18-33 | N | the author's setup (HINT) and the I-03 end states |
| I.EXTRA.43 | I43-51 | B | L10: (ΣH_d)² − C²\|Σp_d\|² ≥ (ΣD_d)² (RP premise 2, IMPORT) |
| I.ROW.1-110 | I57-166 | B | L4: `FT.row_join_goal` (the audit's rerun agrees with the w column) |
| I.OBS | I57-166, I170, I238, I242 | N | apparatus and evaluation types |
| D.LIST.I | I195-285 | N | dispositions and the choice of comparison relations (IMPORT) |
| I.EXTRA.172 | I172-189 | B | L5: the width and mean-life register joined to the property extracts |
| V.I.zeroocc | I168 | B | L5: zero wider occurrences of four values (true) |
| I.DECAY.exp | I191 | V | `Ine.survival_exponential` (DY branch, UNTRACED; the hypothesis is two-sided on ℝ) |
| I.DECAY.mean | I191 | V | `Ine.survival_mean` |
| I.DECAY.discrete | I191 | V | `Ine.discrete_mean` |
| I.DECAY.S004T | I191 | B | L10: 455170.05 ± 0.46 s⁻¹ (true) |
| V.I.kinds | I5, I603-604 | V | `Cen.energy_kinds` (the program's tests in its order) |
| V.I.points | I5, I197 | V | `Cen.point_counts`: the count of point cells |
| V.I.sign | I197 | M | `Cen.point_counts`: no positivity test (0 (a) 15) |
| V.I.central | I197, I605 | V | `Cen.central_matches`, `central_consistent`: 41, 1000, 87, 913 |
| V.I.exceptions | I197 | V | `Cen.central_consistent`, `energy_kinds` |
| V.I.rowlist | I197, I199 | B | L5: the row list of the 87 matches and the two limit identifiers (true) |
| V.I.range | I11, I197, I624 | B | L5: every centre lies between the electron and the scalar entries (true) |
| I.RANK.m39 | I12, I606, I750 | B | L5: m = 39 distinct point centres is not derived from `Cen` (true) |
| I.DIFF.leptons | I205 | B | L10: the two differences and bounds (true) |
| I.DIFF.order | I207 | B | L5: the roster-group orderings and H24 (inputs not generated) |
| I.DIFF.bound | I209 | B | L10: σ_Σ ≤ Σ\|g_j\|σ_j |
| I.DIFF.24 | I211-236, I238 | B | L5: the 24 difference rows (true) |
| I.DIFF.H06 | I240 | B | L10 (true) |
| I.DIFF.kaon | I242 | B | L10: 3.48392·10⁻¹² MeV (true) |
| I.DIFF.pairs | I246-261 | B | L10 (true) |
| I.EXTRA.263 | I263 | B | L10: AS reversal keeps every store energy |
| I.TEST.lepton | I271, I607 | V | `Num.lepton_ratio` |
| I.TEST.lepton.err | I271, I278, I607 | B | L10: the residual −0.0000022033 and its bound |
| I.TEST.heldout.roots | I278 | M | `Num.held_out_roots`: converse only (0 (b) 12) |
| I.TEST.heldout.values | I278 | V | `Num.held_out_values` |
| I.TEST.heldout.err | I278 | B | L10 |
| I.TEST.sigma | I272 | V | `Num.sigma_spacing` |
| I.TEST.sigma.err | I272 | B | L10: 0.147 |
| I.TEST.sigmac | I272, I280 | B | L11: `FT.sigma_c_spacing_goal` is false as stated; I280 computes d13 − 2·d14 = 2.420 |
| I.TEST.CG | I273 | B | L5: `FT.coleman_glashow_goal` (correctly stated; inputs not generated) |
| I.TEST.CG.extra | I273 | B | L10: 0.22472, −0.0643325, 0.3690008 |
| I.TEST.octet | I274, I280 | V | `Num.octet_centroid` |
| I.TEST.octet.err | I274, I280 | B | L10: the bound 0.16451 (exact 0.164500395) |
| I.WAVE.variation | I294-304 | V | `Var.inertia_variation`, `inertia_euler`, `euler_periodic` |
| I.WAVE.energy | I305-307, I322 | V | `Var.inertia_energy_const`, `waveEnergy_hasDerivAt` |
| I.WAVE.means | I309 | V | `Var.inertia_means_persist` |
| I.WAVE.zero | I309, I675 | B | L1: proved for C¹ and modal data (`Var.zero_of_energy_zero`, `Ine.inertia_zero_iff`); the H¹ domain needs the bridge |
| I.WAVE.spectrum | I311-312 | V | `Spe.periodic_spectrum`, `profile_normalization`, `profiles_orthogonal` |
| W.TRACE.QCFIGE.I | I288-323, I309 | B | L1 |
| I.MODE.energy | I313-320 | V | `Ine.standing_energy`, `standing_action` |
| I.MODE.doubling | I33, I322, I772 | V | `Ine.doubling`, `Alg.inertia_doubling` |
| I.MODE.current | I322 | B | L10: ∫φφ′dμ = 0 for every θ₀ |
| I.MODE.superpose | I322 | B | L10: E_* = Σω_jJ_j on orthogonal modes |
| I.MODE.range | I13, I355-365, I624 | V | `Alg.inertia_positive_amplitude`, `Ine.inertia_positive_range`, `Alg.higgs_preparation_combination` |
| I.MODE.witness | I355-363 | V | `Ine.standing_energy`, `standing_action`, `inertia_positive_range`, `Var.momentum_density`, `Ine.CoupledAction.rest_derivative` |
| I.MODE.image | I373, I377, I381 | B | L10: the standing wave lies in S_I and solves the wave equation |
| I.MODE.cycles | I379 | M | `Alg.inertia_two_cycle_actions`: arithmetic only (0 (b) 13) |
| I.CENTRE.dLdq | I324 | V | `Ine.CoupledAction.centre_derivatives` (IP3 IMPORT and coupling UNTRACED, labelled on the structure) |
| I.CENTRE.vector | I324-330, I13, I776 | B | L7: `AT.inertia_centre_vector_goal`; the vector H relations are in no goal |
| I.EXTRA.332 | I332 | B | L10: the laboratory-clock action has zero centre derivative |
| I.OWNER.binding | I338 | B | L10: B < 0 gives e = D − B > D |
| I.OWNER.derivsadd | I340 | B | L7: ∂_q = −E_s for a general store, and additivity over stores |
| I.OWNER.coherent | I341-343 | M | `Alg.inertia_coherent_energy`: pointwise (0 (b) 14) |
| I.OWNER.double | I345 | V | `Ine.energy_double` |
| I.OWNER.carriage | I347, I700 | M | `Alg.inertia_two_carriage`: P, H as `let` definitions (0 (a) 9) |
| I.OWNER.carriage.value | I347 | V | `Alg.inertia_two_carriage_value`: 6.36631 and 5 |
| I.OWNER.higgs.occupancy | I349 | M | `Alg.higgs_preparation_combination`: e_H = D_H is the hypothesis `hE` (0 (a) 8) |
| I.OWNER.higgs.combination | I14, I349, I459-463, I487, I609 | V | `Alg.higgs_preparation_combination`, `Num.higgs_coefficient`: 15.819608 and 0.006953 |
| I.OWNER.higgs.relerr | I464 | B | L10: 4.4·10⁻⁴ |
| I.OWNER.higgs.partner | I349, I702 | B | L10: the partner's energy has zero A_H derivative |
| I.OWNER.photon | I351, I489 | B | L10: nonnegative stores summing to zero, and the null limit |
| I.OWNER.placement | I365-369 | V | `Alg.inertia_difference_freedom`, `inertia_positive_amplitude` |
| D.PARTICLE.I | I353-377, I489-491 | N | row dispositions |
| I.EXTRA.387 | I385-400 | N | anchor and constraint eligibility |
| I.KIN.conv | I88, I393 | B | L10: 938.27208812 MeV and the conversion (true) |
| I.KIN.trass | I394 | B | L10 (true) |
| I.KIN.pion | I394-398, I608 | V | `Num.pion_reconstruction` |
| I.KIN.pion.shift | I399 | B | L10: 0.06705665 MeV needs its own bracket |
| I.KIN.impulse | I402 | V | `Num.impulse_residual` |
| I.EXTRA.410 | I410-417 | N | the register choice |
| I.EXTRA.423 | I421-435 | N | N2 eligibility judgments |
| I.RANK.rank | I439-448, I606, I660 | V | `Ran.nuisance_amplitude_rank`, `nuisance_marginal_rank`, `nuisance_marginal_rank_39` |
| I.RANK.rows | I441-443, I455 | B | L8: the log-derivative row (−2, 2, 1, 0) and the amplitude entry 2 |
| I.RANK.family | I450-455, I15, I660, I776 | B | L8: equation (6), the four-multiplier family (no goal) |
| I.EXTRA.470 | I466-477 | B | L8: the N5 inverses and bounds |
| I.EXTRA.481 | I481 | B | L10: the normalized example |
| I.EXTRA.483 | I483-491 | N | per-row preparation counts |
| I.EXTRA.618 | I618-624 | V | `Alg.inertia_positive_amplitude` |
| D.RATE.I | I626-642, I648 | N | search assumptions |
| I.EXTRA.642 | I636-642 | V | `Rec.empty_signal` |
| T.PARTNER.I | I644-647 | V | `Num.partner_thresholds` |
| I.EXTRA.644 | I644-647 | B | L10: the endpoint bounds |
| in-O1 | I658 | B | L10: membership u_e ∈ S_I (I.MODE.image) |
| in-O2 | I659, I379-381, I626 | B | L9: A_I is not yet understood |
| in-O3 | I660 | B | L8: the global family (6) and the N5 inverses |
| in-O4 | I661 | V | `Num.held_out_values` |
| I.EXTRA.663 | I663-692 | N | obligations not required, method, premises |
| D.GR.I | I696-704 | N | Appendix C comparisons |
| I.EXTRA.712 | I712 | B | L9: admission A_I |
| I.EXTRA.713 | I713 | B | L9: the ownership map D_i = E_*[u_i] + ΣE_other + E_int |
| I.EXTRA.714 | I714 | N | gap D3: needs measurements; its residual algebra is verified (`Num.impulse_residual`) |
| I.EXTRA.715 | I715 | N | gap D4: needs measurements |
| I.EXTRA.716 | I716 | B | L9: supported daughter maps and branch shares |
| P1.I | I708-716 | B | L9: G_I and its comparison |
| P2.I | I708-716 | N | tagged placement |
| P4.I | I642-648 | N | rates and responses |
| P8.I | I336-353 | B | L9: the ownership relation and an independent Δ(ΣE_other + U) |
| P9.I | I195-285, I394-400 | N | detector-level products |
| I.EXTRA.718 | I718-730 | N | law list |
| I.EXTRA.732 | I732-741 | N | traceability index |
| I.EXTRA.743 | I743-752 | B | restates I.RANK.m39 and I.RANK.family |
| I.EXTRA.770 | I770-776 | B | restates I.CENTRE.vector and (6) |

### 3.6 G, the gravitational-coupling space (81 claims: V 28, B 33, M 2, N 18)

| ID | Lines | St | Lean, or what is missing |
|---|---|---|---|
| V.G.blocks | G165-221, G544, G626-632, G718, G862 | V | `Gra.block_count`, `blocks_classified`: 53 blocks generated from the evidence, each in one of the program's 14 types |
| V.G.distinct | G253, G667-680, G730, G863 | B | L5: the 34 comparisons are copied from the GC program's list, not extracted from the 53 blocks; six quoted values are left out with no stated rule (section 0, item 9) |
| G.WIDTH | G5, G12, G253, G271, G325, G730, G863, G873 | V | `Gra.fall_width_counts`, `outside_iff`: 5, 1, 1 outside one, two, three widths; 29 and 33 within, on the document's stated list and its quadrature choice |
| G.WIDTH.ramsey | G5, G253, G261, G327, G728, G768, G873 | V | `Gra.ramsey_residual`: 3.944 |
| G.WIDTH.labelled | G257-263, G326-328, G723-729, G784 | V | `Gra.labelled_ratios` |
| G.WIDTH.expect | G5, G253, G271, G687-689, G730 | B | L6: `FT.gaussian_expectations_goal` (10.789, 1.547, 0.0918 by hand) |
| G.EXTRA.251 | G251, G784 | B | L6: the odds 0.317, 0.0455, 0.0027 (normal convention, IMPORT) |
| G.WIDTH.ONE | G325-328, G723-730 | V | E1 established: `Gra.width_one_discrepancy`, `fall_width_counts` |
| G.EXTRA.263 | G227, G253, G257-263 | B | L10: the P arithmetic (true) |
| G.EXTRA.229 | G229 | B | L10: one differential channel identifies no individual coefficient |
| G.EXTRA.233 | G5, G233, G711, G861 | V | `Cen.row_counts`, `frozen_join` |
| G.EXTRA.237 | G237-245, G593-603, G712-717 | B | L5: per-channel wider-row counts (true) |
| G.ROW.1-110 | G48-157 | B | L4: `FT.row_join_goal` (the audit's check agrees) |
| G.OBS | G48-157, G167-221 | N | instrument, channel, owner |
| D.LIST.G | G161-245 | N | experiment-specific domains |
| G.CENTRE.proper | G283-285 | M | `Rec.proper_time_derivative`: one scalar velocity (0 (b) 15) |
| G.CENTRE.packet | G287-291 | V | `Rec.fixed_action_elimination` |
| G.CENTRE.routhian | G291-292, G321 | B | L7: the Routhian −Bq, additivity over stores on one clock, single counting of interactions |
| G.CENTRE.force | G293-296 | V | `Rec.centre_momentum_force` (G1 IMPORT), along the ruler direction the source sets |
| G.CENTRE.release | G298-303 | V | `Rec.monopole_release`: the Euler-Lagrange hypothesis is G2's centre variation (UNTRACED), labelled; no deduction is moved into it |
| G.CENTRE.ds | G304 | B | L10: ds = f dt gives d²X/ds² = f⁻²d²X/dt² at release (only the docstring reads it so) |
| G.CENTRE.vector | G304-309, G744, G875 | M | `Rec.monopole_release`: one dimension (0 (b) 16) |
| G.CENTRE.cancel | G5, G310, G321, G325 | V | `Rec.monopole_release`: every E ≠ 0 cancels, F_hold = E(ln f)′ |
| G.EXTRA.310 | G310 | B | L10: the E-free equation at q > 0 and uniqueness for matched data |
| G.EXTRA.310b | G310 | N | no held body is needed (the theorem has none) |
| G.EXTRA.316 | G316-321 | B | L10: the degree-1 witness A_i² = 2J_i/(κν), E = νJ_i |
| G.EXTRA.339 | G339 | V | `Var.zero_of_energy_zero` |
| D.PARTICLE.G | G314, G323-341 | N | placement outcomes |
| D.ALARM.G | G325-333, G768 | N | the alarm on the reduced Ramsey number (its arithmetic is G.WIDTH.ramsey) |
| G.MODE.spectrum | G369 | V | `Spe.periodic_spectrum`, `eigen_integral_identity`, `profile_normalization`, `profiles_orthogonal` |
| G.MODE.dispersion | G13, G370-374, G740, G875 | B | L10: the separation into z″ = −n²ν²Fz, ω_n = nν√F |
| G.MODE.action | G375-380, G743 | B | L10: E_n = κω_n²A²/2, J_n = E_n/ω_n and its inverse |
| G.MODE.tide | G381-385 | V | `Rec.cycle_mean`, `Num.tide_reading`, `tide_cycle_mean` |
| G.MODE.zero | G742 | V | `Alg.gc_tide_reading_zero`, `Num.tide_zero_cases` |
| G.MODE.multimode | G13, G387-392, G410-411 | B | L10: finite orthonormal sums, b_j′ = −iω_jb_j, d² scaling, return at Q_G = s_G/3 |
| G.MODE.ratio | G396, G518, G731, G757, G864 | V | `Alg.gc_ratio_30_60`, `gc_cos_squares`: 7/5 |
| G.MODE.orient | G432-437 | V | `Alg.gc_orientation_ratios` |
| G.WORK.var | G351-360 | V | `Var.receiver_variation`, `receiver_euler`, `momentum_density` |
| G.WORK.tensor | G362-365, G875 | V | `Rec.tidal_differential` (Frobenius pairing; section 0, item 11) |
| G.EXTRA.367 | G367 | B | L10: Q:T equals the λ part of E_G |
| G.WORK.power | G367 | V | `Var.receiver_energy_power` |
| G.GRAN | G402-409 | V | `Spi.chart_connection_forms`, `chart_curvature_integral`, `complete_action_return` (cited for S) |
| G.PROFILE.moment | G424-430 | B | L10: `AT.external_moment_bound_goal` (multivariable Taylor) |
| G.PROFILE.tide | G427-428 | B | L10: the identification T_ij = c²∂_i∂_jf/f (GP1/WM) |
| G.PROFILE.carried | G439-441 | V | `Rec.carried_residual` (WM carriage, UNTRACED, unlabelled) |
| G.PROFILE.far | G442-443 | B | L10: the far-branch magnitudes 1.3·10⁴, 6.6·10³ s⁻² on OPL-0286 |
| G.RANK.torque | G449-452, G492 | V | `Alg.gc_torque_inverse` |
| G.RANK.eligible | G5, G15, G498-500, G518, G526, G718-721, G866 | V | `Ran.g_eligible_ranks`, `rank_no_rows` |
| G.EXTRA.498 | G498 | B | L8: the appended monopole row is zero |
| G.RANK.family | G500-505 | B | L8: the four positive multipliers and the two degeneracies |
| G.RANK.design.rows | G507-512 | B | L8: the rows typed from the printed matrix, not derived |
| G.RANK.design.rank | G513, G722 | V | `Ran.g_design_rank`, `g_design_rank_general` |
| G.RANK.families514 | G514 | V | `Alg.gc_frequency_families` |
| G.N.inverses | G335, G482, G486-494, G522, G532-538 | B | L8 |
| G.L.741 | G741 | B | L10: the inverse of the tide reading at an extremum |
| G.STROKE.ivp | G396, G418 | V | `IVP.gc_stroke_exists`, `gc_stroke_unique` |
| G.STROKE.energy | G400, G864 | V | `IVP.stroke_energy`, `Rec.stroke_energy_identity` |
| G.STROKE.recurrence | G397-398 | B | L6: `AT.stroke_series_goal` |
| G.STROKE.endpoints | G399-400, G704, G731, G864 | B | L6: `AT.tidal_stroke_goal` |
| G.STROKE.truncation | G400, G703 | B | L6: the order-40 and order-60 agreement (no goal) |
| G.STROKE.rotor | G399-400 | B | L10: α′ = −1/√3 at both ends from the command, so ΔK_R = 0 (derived mathematics, not the premise GP5 itself) |
| W.TRACE.QCFIGE.G | G351-379, G387-392 | B | L1 |
| M3.G | G396-400 | B | L6 |
| gc-O1.zj | G253, G257-263, G784 | V | `Gra.labelled_ratios`, `fall_width_counts` |
| gc-O1.closure | G784 | N | which publications state a difference |
| gc-O2 | G402-411, G746, G769, G785 | B | L9: Adm_G is not yet understood |
| P1.G | G769, G762-774 | B | L9 |
| gc-O3 | G482, G526, G786 | B | L8: N = r + dim of the unfixed family |
| gc-O4 | G787 | B | L10 |
| P5.G | G468-538, G770 | N | needs a measured χ |
| P7.G | G325-329, G420-443, G768-771 | N | needs the observations named |
| D.RATE.G | G734-750 | N | search coverage |
| D.GR.G | G5, G327, G752-760, G873 | N | Appendix C comparisons with general relativity (section 6) |
| D.MET.G | G165-223, G447-466, G474-482 | N | registers and reductions |
| G.EXTRA.265 | G244-245, G265-269 | N | empty measured domains |
| G.EXTRA.36 | G34-36 | N | setup |
| G.EXTRA.418 | G413-418 | N | the I-03 constructions |
| G.APPD | G762-774 | N | Appendix D |
| G.EXTRA.789 | G789 | N | obligations not required |
| G.EXTRA.791 | G791-843 | N | method, premises, dependencies |
| G.EXTRA.845 | G845-875 | N | traceability and summaries |

### 3.7 E, the charge-coupling space (89 claims: V 27, B 30, M 7, N 25)

| ID | Lines | St | Lean, or what is missing |
|---|---|---|---|
| V.E | E225-230, E674-675 | V | `Cen.charge_histograms`, `charges_known`, `fractional_and_whole`, `row_counts`, `row_25_is_Q123` |
| V.E.quarks | E230, E572 | B | L5: the 12 fractional rows are the six quarks and their conjugates |
| E.ROW.1-110 | E57-166 | B | L4: `FT.row_join_goal` (the audit's check agrees) |
| E.OBS.1-110, D.LIST.E, D.CHANNEL.E | E43-53, E57-166, E168-221 | N | instrument, channel and evaluation provenance |
| E.EXTRA.18-39 | E18-39 | N | setup (HINT) and apparatus (UNTRACED) |
| E.EXTRA.168 | E168 | N | restated roster |
| E.EXTRA.262 | E12, E14, E230, E239, E262 | N | P_z = ∅, an evidence classification |
| E.P.pred | E236-243 | N | predicates on measured samples |
| E.EXTRA.240-242 | E240-242 | B | L10: interval checks on the section V values |
| E.EXTRA.247-256 | E247-256 | B | L10: the SF₆ sum and bound |
| E.EXTRA.258 | E258 | B | L10: invariance of ρ and a_μ − a_e = 0.00000626853938 (true) |
| E.VAR.free | E274-280 | V | `Var.ecReceiverAction`, `ec_receiver_euler`, `momentum_density` |
| E.VAR.spectrum | E281 | V | `Spe.periodic_spectrum`, `profile_normalization`, `profiles_orthogonal` |
| E.VAR.mode | E283-291 | V | `Ine.standing_energy`, `standing_action` at κ := κ_E, ν := c_E/R_E (cited for I) |
| W.TRACE.QCFIGE.E | E268-307, E2 M1 | B | L1 |
| E.EXTRA.297 | E297 | B | L10: the d² scaling of H_E, I_E and inf of positive free actions = 0 |
| E.VAR.electric | E299-304 | V | `Alg.single_mode_readings`, `three_senses` |
| E.EXTRA.310 | E310 | V | `Alg.ec_three_phases`, `Rec.receiver_force_image` |
| E.VAR.overlap | E314-318 | V | `Spe.profile_overlap` |
| E.VAR.force | E319-325 | V | `Alg.ec_force_derivative` (EQP4, UNTRACED) |
| E.VAR.modeeq | E323-327 | M | `Rec.receiver_power`: the mode equation is a hypothesis (0 (a) 7) |
| E.VAR.phase | E328 | M | `Rec.receiver_power`: one mode; Φ′ = Ω not stated (0 (b) 17) |
| E.VAR.power | E328-334 | M | `Rec.receiver_power`: one mode each (0 (b) 17) |
| E.EXT.image | E336-342 | V | `Rec.receiver_force_image`: exactly [−\|B\|η, \|B\|η] |
| E.EXT.witness | E336-342 | M | `Rec.receiver_force_image`: one z per value (0 (b) 18) |
| E.IMAGE.joint | E342-346 | V | `Alg.ec_joint_unit_circle`, `ec_zero_coupling` |
| E.IMAGE.phases | E348 | V | `Alg.ec_three_phases` |
| E.IMAGE.energies | E348 | M | `Alg.ec_three_phases`: no energy in the statement (0 (b) 19) |
| E.EXTRA.350 | E350, E353 | V | `Spe.profile_overlap`, `Alg.ec_zero_coupling` |
| E.EXTRA.351 | E351-353 | B | L10: the common coefficient F_z/(q_iq_s) and the q-reversal |
| E.IMAGE.neutralphase | E354 | B | L10: the reciprocal phase of an occupied neutral wave |
| E.MIN.branch | E362-366 | B | L10: `AT.stationary_branch_exists_goal`; that the branch is a minimum is in no goal |
| E.MIN.deriv | E366-372 | V | `Rec.stationary_receiver` (the branch taken as data) |
| E.MIN.neutral | E372 | V | `Rec.neutral_controller_zero` |
| E.EXTRA.372.cmp | E372 | B | L10: zero lies outside α_n = (11.8 ± 1.1)·10⁻⁴ fm³ |
| D.ALARM.E | E358-372, E393-427 | N | the alarm identifications (UNTRACED) against observations; the zeros are verified |
| E.EXTRA.378-389.stop | E378, E389, E725 | N | admission stopped |
| E.EXTRA.382-389 | E382-389 | V | `Spi.chart_connection_forms`, `chart_curvature_integral`, `Col.chart_return_iff` |
| E.EXTRA.386 | E384-387 | B | L10: the quadratures and I = H/ω_n |
| E.EXT.centre | E393 | V | `Rec.receiver_centre_fixed_controls` |
| E.EXTRA.395 | E393-397 | B | L7: F_centre = −J_Q∂_dΩ₀ d̂ on the MG-P7 path |
| E.EXT.radial | E398 | V | `Rec.radial_comparison` |
| E.EXTRA.398.interp | E398, E404, E444 | N | the inverse-square form as an IMPORT comparison |
| D.PARTICLE.E | E400-417 | N | dispositions |
| E.EXTRA.405 | E405 | B | L10: μ = γ_sS on the MG-P8 doublet |
| E.EXTRA.406 | E406 | B | L10: d_spin = 0 from identical energies at opposite spin |
| E.EXTRA.408 | E408, E537 | B | L1: H_E = 0 gives w = 0 on the finite-energy domain |
| E.IMAGE.twomode | E421-425 | M | `Alg.ec_two_mode_samples`: J = ±1 given (0 (a) 5) |
| E.IMAGE.ratio | E427 | M | `Alg.ec_moment_ratio`: −a² a hypothesis (0 (a) 6) |
| E.IMAGE.ratio.inverse | E427, E667-668, E681 | V | `Alg.ec_moment_ratio`, `Num.ec_evaluated_ratio`: −0.684979365, a = 0.827634802 |
| E.EXTRA.427 | E427 | B | L10: F_z depends on the electric modes only through q |
| E.EXTRA.427.interp | E427, E417 | N | interpretation |
| E.A | E433-448 | N | anchor eligibility |
| E.RANK.count | E456-464 | N | the register's N = 5 |
| E.EXTRA.464 | E464 | B | L8: every other reading reaches only c_E/R_E, κ_E/η² and g |
| E.N2.status | E468-477 | N | absence of the receiver readings |
| E.RANK.rows | E491-500 | B | L8: the design matrix copied from E493-500, not derived (correct by hand) |
| E.RANK.design | E493-502 | V | `Ran.ec_design_det`, `ec_design_rank` |
| E.RANK.zero | E481-487, E537, E676-677 | V | `Ran.ec_design_rank` |
| E.RANK.regrad | E504-508 | V | `Alg.ec_regraduation` |
| E.EXTRA.504-512 | E504, E509-512 | B | L8: the remaining invariances |
| E.N4.inverse | E518-527, E728 | B | L8 |
| E.N5.tests | E531 | B | L8 |
| E.N6.resolution | E539 | B | L8 |
| E.PULSE.exist | E533, E535-682, E729 | V | `IVP.ec_pulse_exists`, `ec_pulse_unique` |
| E.PULSE.reduce | E533, E325-331, E639-644 | B | L10: no theorem instantiates `Rec.receiver_power` at the EQP6 settings (the audit's substitution matches exactly) |
| E.PULSE.work | E533 | V | `IVP.ec_pulse_work`, `Rec.ec_pulse_work_identity` |
| E.PULSE.digits | E533, E679 | B | L6: `AT.ec_pulse_endpoint_goal` (a 40-digit integration, not a proof, gives the printed digits) |
| E.PULSE.program | E541-669, E662, E679 | N | transcript of a program run |
| E.EXTRA.676.count | E221, E676 | B | L5: 63 property entries |
| E.EXTRA.676.eligible | E435, E481, E676 | N | channel assignments |
| E.EXTRA.680 | E680 | B | L10: ±0.216506351 = ±√3/8 |
| E.EXTRA.695 | E695 | B | L10: energy additivity of an added orthogonal harmonic |
| E.EXTRA.702 | E697-702 | B | L10: s = 138σ_visible/fb |
| D.RATE.E | E688-704 | N | search inputs |
| E.EXTRA.704 | E704 | V | `Alg.common_history_subset`, `Joi.seven_sign_fixture`, `seven_sign_strict` |
| D.MET.E, D.GR.E, D.WORD.E | E706-716 | N | Appendix C comparisons |
| E.APPD | E718-730 | N | Appendix D |
| E2.P1.E | E720-730 | N | A_ec undetermined |
| E2.P8.E | E358-372, E393-429, E720-730 | V | `Rec.neutral_controller_zero`, `receiver_centre_fixed_controls`: the stated current end state |
| E.O1.internal | E740 | V | `Rec.receiver_force_image` |
| E.O1.physical | E740, E745 | N | physical placement |
| E.O2 | E741 | N | empty P_z |
| E.O3 | E742 | V | `Ran.ec_design_rank`, `Alg.ec_regraduation` |
| E.O4 | E743 | N | empty anchor and test sets |
| E.EXTRA.745 | E745 | N | obligations not required |
| E.EXTRA.792 | E792 | B | L10: ω_t = (dτ/dt)ω_τ |
| E.SEC2-5 | E747-798 | N | method, premises, dependencies |
| E.SEC6-8 | E800-834 | N | traceability and summaries |

### 3.8 T, the seven spaces and their patterns (246 claims: V 133, B 56, M 8, N 49)

T is the closing draft before its first review; its claims receive the same checks. First T1-T5 (146 claims), then T6, the appendices and sections 1-8 (100 claims).

| ID | Lines | St | Lean, or what is missing |
|---|---|---|---|
| T.EXTRA.5.rows | T5 | V | `Cen.row_counts`, `row_25_is_Q123` |
| T.EXTRA.5.rank | T5 | V | `Ran.physical_scale_count_D1`, `historical_subset_ranks`, `historical_determinant`, `remaining_directions` |
| T.EXTRA.5.data | T5 | N | evidence schema |
| T.EXTRA.15.counts | T15 | V | `Cen.charge_histograms`, `fractional_and_whole`, `charges_known` |
| T.EXTRA.15.waves | T15 | V | `Alg.three_senses`, `circular_witness`, `three_mode_example`, `eps_add`, `Ele.signed_return_iff` |
| T.EXTRA.16.data | T16 | B | L5: `FT.colour_census_goal` |
| T.EXTRA.16.waves | T16 | V | `Alg.colour_cone`, `colour_two_band_realization` |
| T.EXTRA.17.counts | T17 | B | L5: the flavour type and name counts |
| T.EXTRA.17.waves | T17 | V | `Spe.dirichlet_spectrum`, `AFl.two_line_fringe` |
| T.EXTRA.18.counts | T18 | V | `Cen.frozen_spin_counts`, `spin_vacancies` |
| T.EXTRA.18.waves | T18 | B | L3: `FT.round_character_spectrum_goal` |
| T.EXTRA.19.kinds | T19 | V | `Cen.energy_kinds` |
| T.EXTRA.19.distinct | T19 | B | L5: "78 … at 39 printed central values" (true) |
| T.EXTRA.19.waves | T19 | V | `Alg.inertia_positive_amplitude`, `Ine.CoupledAction.rest_derivative` |
| T.EXTRA.20.counts | T20 | V | `Gra.distinct_count`, `fall_width_counts`, `ramsey_residual` (on the GC program's stated list) |
| T.EXTRA.20.waves | T20 | V | `Rec.monopole_release`, `Alg.gc_orientation_ratios` |
| T.EXTRA.21.waves | T21 | V | `Rec.receiver_force_image`, `Alg.ec_zero_coupling`, `ec_three_phases` |
| T.EXTRA.15-21.rank | T15-T21 | V | `Ran.physical_scale_count`, `historical_subset_ranks` |
| T.EXTRA.15-21.obs | T15-T21 | N | observation and gap cells |
| T.EXTRA.11-21.join | T11-T21 | B | L4: a map from each T1 cell to its appendix passage |
| T.EXTRA.45 | T45 | V | `Cen.frozen_lines`, `row_25_is_Q123` |
| T.ROW.1-110.s | T54-T163 | B | L4: the 770 cells; `FT.row_join_goal` |
| T.OBS | T54-T169 | N | instruments, signs, channels, footnotes |
| T.EXTRA.171.photon | T171 | B | L10: equality in E ≥ C\|P\| leaves no positive timelike store |
| T.EXTRA.171.higgs | T171 | V | `Alg.higgs_preparation_combination`, `Num.higgs_coefficient`, `Spi.bounded_scalar` |
| T.KEY | T173-T188 | V | `Cen.equality_classes`, `tie_count_formula`: the 24 braces, 46 tied pairs |
| T.EXTRA.175.noseven | T175 | B | L4: rests on the T2 colour column |
| T.EXTRA.188 | T188 | V | `Ros.partner_floors` |
| T.CENSUS | T194-T215 | V | `Cen.conjugate_census`, `conjugate_values`, `all_paired_narrow`, `all_paired_wide`, `mc_parse`, `charge_histograms`: the pairing never uses charge; the categories are T214's literal reading, not chosen to reproduce the counts |
| T.SPIN.table | T196-T205 | V | `Cen.spin_table`: every cell |
| T.SPIN.T207 | T207 | V | `Cen.fractional_spin`, `double_charge_spin`, `wide_spin_counts` |
| T.EXTRA.207.interp | T207 | N | interpretation |
| T.EXTRA.214.reflection | T214 | V | `Alg.reflection_reverses` |
| T.SHEAR.identity | T218-T220 | V | `Ros.roster_size`, `classified_residual` |
| T.SHEAR.distinct | T222 | V | `Ros.roster_distinct`: 205 components, 33 vectors |
| T.SHEAR.witness | T222 | B | L10: the five-mode witness J_i = J_*r_i |
| T.SHEAR.shear | T222 | V | `Alg.charge_shear`, `Ros.shear_roster`: 15 entries (14 vectors), K⁰ floor 4 → 16 |
| T.SHEAR.zero | T222 | V | `Ros.total_fixes_no_component` (on all of ℤ⁵, which contains the 205-component claim) |
| T.SHEAR.freedoms | T380-T381 | V | `Ran.colSums_surjective`, `five_column_sums_freedoms` |
| T.EXTRA.222.labels | T218-T222 | N | labels and provenance |
| T.SPIN.keyed77 | T224 | V | `Ros.roster_spin_counts` |
| T.SPIN.parity | T224 | V | `Ros.roster_spin_parity`, `two_key_cells`, `Alg.spin_character_parity`, `spin_degree_lattice` |
| T.SPIN.names41 | T224 | B | L5: `FT.roster_name_spin_goal` (the frozen key, charge and P/A/S columns supply the map) |
| T.SPIN.kB | T224 | B | L10: k ≡ B (mod 2) by joining the two parities through ℓ = 2j |
| T.SPIN.helium | T224 | N | the BN comparison |
| T.EXTRA.226.leptons | T226 | B | L10: d_e < d_μ < d_τ with uncertainties |
| T.EXTRA.228.windows | T228 | V | `Fla.window_zero` … `window_three`, `windows_disjoint` |
| T.EXTRA.232-236.gaps | T232-T236 | V | `Fla.four_window_set`, `witness_interval`, `kaon_one_branch_attained`, `dilation_preserves_rates` |
| F.PRINT.SET.T234 | T234 | V | `Fla.four_window_set`: T234 prints the exact endpoint 508.7/96 |
| T.EXTRA.236.speed | T236 | V | `Fla.flavour_scale_bound`, `literal_speed_bound_fails` (the printed 1.68671 fails at the endpoint; section 0) |
| T.EXTRA.242.locations | T242 | V | `Cen.central_matches`, `central_consistent` |
| T.EXTRA.242.positive | T242, T19 | M | `Cen.point_counts`: positivity not stated (0 (a) 15) |
| T.EXTRA.242.amplitude | T242 | V | `Alg.inertia_positive_amplitude` |
| T.EXTRA.244 | T244 | V | `Alg.ec_three_phases`, `ec_zero_coupling`, `Rec.neutral_controller_zero` |
| T.EXTRA.246 | T246 | V | `Gra.ramsey_residual` |
| T.EXTRA.244-248.data | T244-T248 | N | evidence and comparison |
| T.IMAGE.product | T254-T259 | V | `Alg.product_image` |
| T.IMAGE.subset | T254-T259 | V | `Alg.common_history_subset` |
| T.IMAGE.strict | T259, T304 | V | `Joi.fixed_total_reading`, `three_space_fixture`, `seven_sign_strict` |
| T.IMAGE.interp | T259, T309 | N | interpretation |
| T.PAIR.count | T261-T268 | V | `Joi.twenty_one_pairs` |
| T.PAIR.gc-ec | T263 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.gc-q | T263 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.gc-col | T263 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.gc-fl | T263 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.gc-sp | T263 | B | L10: the registered reading 2e·S/Q_S and its range |
| T.PAIR.gc-in | T263, T297-T302 | V | `Rec.monopole_release`, `tidal_differential`, `carried_residual` (one direction) |
| T.PAIR.ec-q | T264 | V | `Alg.ec_force_derivative`, `Rec.receiver_power` (one mode) |
| T.PAIR.ec-col | T264 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.ec-fl | T264 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.ec-sp | T264 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.ec-in | T264 | V | `Ine.CoupledAction.rest_derivative`, `inertia_centre` (one direction) |
| T.PAIR.q-col | T265 | V | `Alg.product_image`, `three_mode_example`, `three_harmonics` |
| T.PAIR.q-fl | T265 | V | `AFl.registered_neutral_copy` (one clock reading; the field equation is T.CONNECT.QF.speed) |
| T.PAIR.q-sp | T265 | V | `Spe.signed_cosine_readout`, `Alg.ec_two_mode_samples` (conditional on the MG registration) |
| T.PAIR.q-in | T265 | V | `Alg.ellipse_floor`, `Ele.electric_energy_bound` (modal data) |
| T.PAIR.col-fl | T266 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.col-sp | T266 | V | `Rec.zero_mixed_derivative` |
| T.PAIR.col-in | T266 | V | `Alg.colour_cone` |
| T.PAIR.fl-sp | T267, T290-T295 | M | `Rec.hd_weight`: the analyser sum is assumed (0 (a) 4) |
| T.PAIR.fl-in | T267 | V | `AFl.carried_flavour_clock`, `flight_phase` |
| T.PAIR.sp-in | T268 | V | `Spi.spin_clock_energy_derivative`, `Rec.zero_mixed_derivative` |
| T.EXTRA.264.harmonic | T264 | B | L10: an orthogonal receiver harmonic changes the energy at unchanged projected amplitude |
| T.CONNECT.free | T274 | V | `Rec.zero_mixed_derivative` |
| T.CONNECT.QF | T275-T278 | V | `AFl.registered_neutral_copy` |
| T.CONNECT.QF.speed | T278 | B | L10: the copy solves the electric wave equation iff v_Q²(L_F/L_Q)² = v_F² |
| T.EXTRA.278.pairing | T278 | B | L10: the unit, negative or zero pairing |
| T.EXTRA.278.overlaps | T266, T278 | V | `Col.registered_overlap`, `Spe.profile_overlap` |
| T.EXTRA.279-283 | T279-T283 | V | `Alg.ec_force_derivative`, `Rec.receiver_power` |
| T.EXTRA.284-287 | T284-T287 | M | `Rec.receiver_power`: one electric mode (0 (b) 17) |
| T.EXTRA.288 | T288 | V | `Rec.receiver_centre_fixed_controls` |
| T.EXTRA.289.floor | T289 | V | `Alg.single_mode_readings`, `ellipse_floor`, `Ele.electric_energy_bound` |
| T.EXTRA.289.colour | T289 | V | `Alg.colour_cone` |
| T.CONNECT.flavmult | T290-T292 | V | `Spe.flavour_multiplication`, `flavour_multiplication_matrix` |
| T.CONNECT.HD | T293-T295 | M | `Rec.projector_expectation`, `hd_weight`: the analyser sum is not formalized (0 (a) 4) |
| T.EXTRA.296.MG | T296 | V | `Spe.signed_cosine_readout`, `Alg.ec_two_mode_samples` |
| T.EXTRA.297.centre | T297 | V | `Ine.CoupledAction.rest_derivative`, `inertia_centre`, `Rec.monopole_release` |
| T.CONNECT.spinclock | T297 | V | `Spi.spin_clock_energy_derivative` (RP premise 2, IMPORT) |
| T.EXTRA.298-301.tidal | T298-T301 | V | `Rec.tidal_differential`, `carried_residual` |
| T.EXTRA.302.moment | T302 | B | L10: `AT.external_moment_bound_goal` |
| T.EXTRA.303 | T303 | V | `Alg.gc_orientation_ratios` |
| T.EXTRA.304.fixture | T304 | V | `Joi.fixed_total_reading`, `three_space_fixture`, `seven_sign_fixture`: 4 of 8, 64 of 128, all 21 pair projections full |
| T.EXTRA.304.amplitudes | T304 | V | `Joi.fixture_amplitudes` |
| T.EXTRA.304.capacity | T304 | V | `Joi.capacity_condition`, `capacity_and_sampling`, `capacity_eighth` |
| T.EVENT.energy | T305 | V | `Joi.ce_branch_balances`: both branches total 27/4 |
| T.EVENT.momentum | T305 | M | `Joi.ce_branch_balances`: momentum and angular parts by definition (0 (a) 1) |
| T.EVENT.draws | T305 | V | `Joi.independent_draw_share`, `capacity_and_sampling`: 3/8 |
| T.EVENT.allagree | T305 | V | `Joi.capacity_and_sampling`: 2 of 128 |
| T.EVENT.status | T305 | N | I-03 statuses and MS's scope |
| T.EXTRA.315 | T315 | N | definitions and interpretation |
| T.EXTRA.321 | T321 | V | `Alg.three_senses`, `circular_witness`, `Cen.charge_histograms` |
| T.EXTRA.322.vacancies | T322 | V | `Cen.spin_vacancies` |
| T.EXTRA.322.spectrum | T322 | B | L3: `FT.round_character_spectrum_goal` |
| T.EXTRA.323 | T323 | V | `Alg.colour_cone`, `k_harmonics`, `sixth_compensates`, `Fla.dilation_preserves_rates` |
| T.EXTRA.324.amplitude | T324 | V | `Alg.inertia_positive_amplitude` |
| T.EXTRA.324.photons | T324 | B | L10: two counterpropagating null owners each carry d_X/2 (RP premise 2) |
| T.EXTRA.325-326 | T324-T326 | N | deciding readings |
| T.BOX.counts | T330-T332 | V | `Ros.five_mode_counts`, `dictionaries_in_box`, `extended_composition`: `fiveBox` is exactly the stated box; 251, 33, 57, 62, 218, 194, 189 |
| T.BOX.distances | T330 | V | `Ros.nearest_distances` |
| T.BOX.floor | T330 | B | L10: the five-mode floor E_*Σi\|r_i\| and the squeeze (`cost` is a definition) |
| T.BOX.correspondence | T332 | B | L5: the 56 vectors against the frozen rows |
| T.EXTRA.332.interp | T330-T332 | N | interpretation |
| T.BLIND | T330 | V | `Ros.blind_daughters` |
| T.PARTNER.floors | T336-T337 | V | `Ros.partner_floors` |
| T.PARTNER.waves | T337 | B | L10: the explicit Ξ_cc⁺ and neutral P_c waves |
| T.PARTNER.squeeze | T337 | M | `Ros.xi_cc_squeeze`: the formula is a hypothesis (0 (a) 3) |
| T.PARTNER.thresholds | T338 | V | `Num.partner_thresholds` |
| T.PARTNER.kinematics | T338 | B | L10: the free-support threshold inequalities (RP premise 2) |
| T.PARTNER.S065 | T341 | V | `Num.s065_combination` (inputs from `properties_exotics.md`) |
| T.EXTRA.336-341.data | T336-T341 | N | evidence |
| T.REACH.empty | T347-T352 | V | `Rec.empty_signal` |
| T.REACH.uniform | T352 | V | `Rec.no_uniform_exposure` |
| T.REACH.X90 | T352 | V | `Rec.poisson_x90` |
| T.REACH.X90.decimal | T352 | B | L10: −ln 0.1 = 2.302585 |
| D.RATE.cms | T357 | B | L10: 5⟨aε⟩ |
| D.RATE.lee | T357 | V | `Num.lee_expectation` |
| D.RATE.lee.nucleons | T357 | B | L10: 70.1 mg in nucleons uses an unstated unit |
| D.RATE.atlas | T358 | B | L10: 140σ_fb⟨Baε⟩ |
| D.RATE | T345-T360 | N | rates, acceptances, confidence |
| T.EXTRA.357.CU-P11 | T357 | V | `Ele.signed_return_iff` |
| D.LIST | T165-T188 | N | row-level experimental domains |
| D.CHANNEL | T165-T188 | N | channel and detector statements |
| D.PARTICLE | T43-T188, T313-T345 | N | source dispositions |
| E2.P2.T.endstate | T701, T708 | B | L4: "770 cells … established" rests on `FT.row_join_goal` |
| E2.P3.T.endstate | T703 | M | `Joi.ce_branch_balances`: "CE balances close" includes the momentum and angular parts held by definition (0 (a) 1) |
| E2.P4.T.endstate | T704 | B | L10: the kinematic threshold inequalities |
| T.REG.count | T370-379, T657, T677 | V | `Ran.PhysicalScale`, `RegisteredScale`, `physical_scale_count`, `physical_scale_count_D1`: 27 named constants, 28 registered, 25 intrinsic |
| T.REG.blocks | T372-378 | M | `Ran.physical_scale_count`: a numeral identity (0 (b) 20) |
| T.REG.spaceRanks | T370-379 | B | L8: the per-space ranks with the series |
| T.REG.IS | T375 | B | L8: (A, I) → (λA, I/λ²) |
| T.REG.register | T368, T381 | N | the register |
| T.SHEAR.20 | T381 | V | `Ran.colSums_surjective`, `five_column_sums_freedoms` |
| D.MET | T385-400, T439-496 | N | eligibility, authorship, calibrations |
| T.EXTRA.390 | T390, T458, T460 | B | L8: the slope 2π/κ_Q from qV = hν − W (a definition in `Alg.oil_voltage_inverse`) |
| T.EXTRA.391 | T391 | V | `Alg.gc_torque_inverse` |
| T.EXTRA.392 | T392 | V | `Ran.q_ratio_rank` |
| T.EXTRA.396 | T396 | B | L5: `FT.colour_census_goal`, the range and the 3540.100 entry |
| T.RANK.rows | T406-414 | B | L8: the rows as log-derivatives of F1-F3 (entered by definition; correct by hand) |
| T.RANK.det | T407-414 | V | `Ran.historical_determinant`, `historical_zero_columns` |
| T.RANK.subsets | T416-425, T658-659, T676 | V | `Ran.historical_subset_ranks`, `rowsFor_seven`, `rank_of_selected`: 0, 1, 1, 2, 1, 2, 2, 3 |
| T.RANK.subsets.combos | T416-425 | B | L8: the row spans of masks 0-6 as the listed monomials |
| T.RANK.remaining | T425, T427-433, T516, T677 | V | `Ran.physical_scale_count_D1`, `remaining_directions`, `multiplier_family_preserves`, `historical_zero_columns`, `Alg.oil_voltage_inverse`, `gc_torque_inverse`: kernel 24 and the exact 24-multiplier fibre |
| T.RANK.oilalone | T426-427 | V | `Ran.oil_alone_family` |
| T.RANK.intrinsic23 | T427-431 | V | `Ran.intrinsic_remaining` |
| T.EXTRA.516.intrinsic | T516 | B | L8: rank 2 on the 25 intrinsic columns |
| T.RANK.provisos | T433 | B | L8: F > 0 and the four-window constraint on the multipliers |
| T.RANK.examples | T433 | B | L8: the inertia compensation and the EC length-speed invariance |
| T.RANK.procedure | T406, T414, T433 | N | procedure |
| T.EXTRA.435 | T435 | B | L8: appending s_S = s_Q gives rank 4, kernel 23 |
| T.OIL.law | T441-446, T389 | B | L10: the terminal-balance algebra and the integer step |
| T.OIL.tableIV | T446 | V | `His.oil_table_iv` (document-stated inputs) |
| T.OIL.tableIV.avg | T446 | B | L10: the predicate behind "averages 0.005384" (section 0, item 6) |
| T.OIL.hist | T446-448, T452-456 | N | historical and apparatus statements |
| T.OIL.means | T448, T670 | V | `His.oil_means` |
| T.OIL.charges | T449-454 | V | `His.oil_charges` |
| T.PROG.digits | T670, T672 | B | L6: brackets at the program's eight digits (true) |
| T.OIL.row1 | T456 | V | `His.oil_row_one` |
| T.OIL.regression | T490, T671 | V | `His.oil_regression`, `oil_step` |
| T.RESERVE.oil58 | T490, T671 | V | `His.oil_holdout` |
| T.OIL.method | T490 | N | interpretation |
| T.VOLT.slopes | T458, T672 | V | `His.voltage_slopes` |
| T.VOLT.hist | T458 | N | published combination |
| T.VOLT.inverse | T460-464, T491, T672 | V | `Alg.oil_voltage_inverse`, `His.kappa_and_published_s` |
| T.VOLT.published | T466 | V | `His.published_h`, `kappa_and_published_s` |
| T.VOLT.uncert | T466, T491 | B | L10: 0.534% and 0.02283·10¹⁷ (true) |
| T.VOLT.reuse | T466 | B | L8: the ln h_pub row lies in the span of the oil and voltage rows |
| T.RESERVE.lithium | T491 | V | `His.lithium_slopes` |
| T.RESERVE.sQ | T492 | V | `His.training_sQ`, `oil_intercept_error`, `propagated_uncertainties` |
| T.RESERVE.design | T491-492 | N | proposed measurement |
| T.ARM.law | T468-470 | B | L10: 10683 × 1.0353/1.0199 = 10844.31; `Alg.torsion_inverse` is the read-back only |
| T.ARM.exp4 | T472 | V | `His.cavendish_exp4` |
| T.ARM.hist | T472-474, T480 | N | historical and premise statements |
| T.ARM.means | T474, T674 | V | `His.cavendish_means` |
| T.ARM.gloc | T474 | B | L10: g_loc = 9.81193 (true) |
| T.ARM.G | T475-479, T674 | V | `His.cavendish_G` |
| T.ARM.Gerr | T480 | V | `His.cavendish_G_errors` |
| T.ARM.alt | T480 | B | L10: Gρ_w = 6.7495·10⁻⁸ s⁻² (true) |
| T.RESERVE.arm | T493, T674-675 | V | `His.cavendish_training`, `cavendish_G`, `cavendish_G_errors`, `cavendish_holdout` |
| T.RESERVE.arm.interp | T493 | N | interpretation |
| T.RESERVE.neutron | T494 | B | L10: ℤ meets [−1.5, 0.7]·10⁻²¹ only at 0; 0 ∈ [−37, 7]·10⁻²¹ |
| T.RESERVE.disjoint | T496 | V | `His.historical_holdouts`, `oil_rows`, `cavendish_training` |
| T.RESERVE.notes | T486, T496 | N | partition and provenance |
| T.N6.design | T502 | B | L8: 0.1% per factor suffices for each monomial inverse |
| T.N6.inverses | T504-512 | B | L8: the inverses of the 24 directions (only the electric row and the λ_G ratio law have theorems) |
| T.N6.prep | T514 | N | preparation counts |
| T.EXTRA.514.timing | T514 | B | L5: ten rows share four timing tags |
| T.VERDICT | T516 | V | `Ran.physical_scale_count_D1`, `remaining_directions`, `historical_subset_ranks`, `Alg.oil_voltage_inverse`, `gc_torque_inverse`: the mathematical part of the verdict |
| T.VERDICT.stop | T516 | N | an open construction |
| T.PROG.desc | T520-522, T613-663 | N | program description (the generator applies its filters word for word) |
| C.T688 | T688 | N | comparison with Standard Model assignments |
| C.T689 | T689 | N | conjugates and inertia |
| D.GR.T | T690 | N | general relativity's universal metric coupling (section 6) |
| C.T691 | T691 | N | events |
| C.T692 | T692 | N | further particles |
| C.T693.rank | T693 | V | `Ran.historical_subset_ranks` |
| C.T693.ident | T693 | B | L8: the rank effect of the identification rows |
| D.WORD | T684-708 | N | wording |
| E2.P2.T.gap | T701, T708 | N | gap statement |
| E2.P1 | T702 | N | gap statement |
| E2.P3.T.gap | T703 | N | gap statement |
| E2.P4.T.gap | T704 | N | gap statement |
| E2.P5 | T705, T506-512 | N | gap statement; its closing relationships are T.N6.inverses |
| E2.P5.current | T705 | V | `Ran.historical_determinant`, `remaining_directions`, `multiplier_family_preserves`, `Fla.four_window_set`, `dilation_preserves_rates` |
| E2.P6 | T706, T456, T466, T474-496 | N | gap statement |
| E2.P6.current | T706 | V | `His.oil_means`, `oil_regression`, `oil_row_one`, `cavendish_means`, `oil_holdout`, `lithium_slopes`, `cavendish_holdout`, `historical_holdouts` |
| E2.P7 | T707 | N | gap statement |
| pat-O5 | T718 | B | L4: `FT.row_join_goal` |
| pat-O6 | T719 | V | `Alg.common_history_subset`, `Joi.three_space_fixture`, `seven_sign_fixture`, `capacity_and_sampling` |
| pat-O7 | T720 | V | `Rec.empty_signal`, `no_uniform_exposure` |
| pat-O8 | T721 | B | L8: the N6 inverses |
| pat-O9 | T722 | V | `His.historical_holdouts`, `Alg.torsion_inverse`, `oil_voltage_inverse` |
| T.SCOPE | T714, T724 | N | scope |
| T.METHOD | T728 | V | `His.oil_rows`, `sodium_rows`, `cavendish_rows`, `Joi.twenty_one_pairs`, `Ros.five_mode_counts`, `Cen.frozen_join` |
| T.PREMISES | T734-761 | N | premise register |
| T.DEPS | T765 | N | conventions |
| T.LAWS | T769-779 | N | law dispositions |
| T.TRACE | T783-789 | N | traceability |
| T.COMPLETE.795 | T795 | B | L4: `FT.row_join_goal` |
| T.COMPLETE.796 | T796 | V | `Cen.equality_classes`, `tie_count_formula` |
| T.COMPLETE.797 | T797 | V | `Joi.seven_sign_fixture` |
| T.COMPLETE.798-799 | T798-799 | N | status statements |
| T.COMPLETE.800 | T800 | V | `Ran.physical_scale_count_D1`, `His.historical_holdouts`, `cavendish_holdout` |
| T.COMPLETE.801 | T801 | V | `Ran.remaining_directions`, `multiplier_family_preserves` |
| T.SUMMARY.805 | T805 | V | `Ran.historical_subset_ranks`, `physical_scale_count_D1` |
| T.SUMMARY.807 | T807 | V | `Ran.historical`, `historical_zero_columns`, `historical_subset_ranks` |
| T.SUMMARY.809 | T809 | B | L8: the log-Jacobian reading and the N6 inverses |

## 4. Deliverable B: the source-to-Lean theorem index

The claim-to-theorem direction is the last column of section 3 and the `lean` field of every entry of `reports/LEAN-3_claims.json` (fully qualified names). The theorem-to-claim direction, by module:

| Module | Theorems | The claims its theorems carry |
|---|---:|---|
| `Finite.Algebra` | 81 | Q.ELL, Q.SHARE, Q.DELTA, Q.REVERSE(.UNIT), Q.A.371; C.CONE, C.FIBRE, C.SPLIT, C.COMP.binom, C.COMP.det; F.PREP; S.DEG, S.READ, S.EVENT, S.OWNER; I.MODE, I.OWNER; G.MODE, G.RANK.torque, G.RANK.families514; E.VAR.force, E.IMAGE, E.RANK.regrad; T.IMAGE, T.SHEAR, T.VOLT.inverse, T.ARM.law (read-back), and their T restatements |
| `Finite.Census` | 25 | V.Q, V.E, V.S, V.F.isospin, V.F.join, V.I.kinds, V.I.points, V.I.central, T.CENSUS, T.KEY, T.SPIN, the row counts used by every document |
| `Finite.Flavour` | 39 | V.F.rates, V.F.timing, F.GAPS, F.ALIAS, F.PRINT.SET, F.PRINT.SPEED, T228-T236 |
| `Finite.Ranks` | 35 (with the rank tools) | Q.SCALE.ranks, C.RANK, F.RANK, S.FIN.ranks, I.RANK, G.RANK, E.RANK, T.REG, T.RANK, T.SHEAR.freedoms |
| `Finite.Roster` | 15 | T.SHEAR, T.SPIN (keyed rows), T.BOX, T.BLIND, T.PARTNER, C.EXTRA.420, F.EXTRA.398, F.EXTRA.400, S.EXTRA.693 |
| `Finite.Joint` | 13 | T.IMAGE.strict, T.PAIR.count, T.EVENT, the T304 fixtures, S.EVENT.momentum; `ce_spin_changes` checks the worked numbers of the dependency `work/I-sp.md` (I-sp 444, 455) and carries no target claim |
| `Finite.Historical` | 26 | T.OIL, T.VOLT, T.ARM, T.RESERVE, E2.P6.current |
| `Finite.Gravity` | 8 | V.G.blocks, G.WIDTH, G.WIDTH.ramsey, G.WIDTH.labelled, G.WIDTH.ONE, T20, T246 |
| `Finite.Numerics` | 25 | Q.SCALE (family, inverse, resolution, SI values, tests), Q.SHARE.mult, C.LIFT.overlap, G.MODE.tide, G.MODE.zero, I.TEST, I.KIN, I.OWNER.higgs, E.IMAGE.ratio.inverse, T.PARTNER, D.RATE.lee |
| `Analysis.Variation` | 32 (+ helper lemmas) | Q.VAR, C.VAR, F.WAVE.var, I.WAVE, G.WORK, E.VAR.free, G.EXTRA.339 |
| `Analysis.Spectra` | 20 (+ helpers) | Q.SPECT.spectrum, Q.SPECT.orth, Q.MOM, F.WAVE.modes, I.WAVE.spectrum, G.MODE.spectrum, E.VAR.spectrum, E.VAR.overlap, C.SPECT.return, T.CONNECT.flavmult |
| `Analysis.Electric` | 12 (+ helpers) | Q.SPECT, Q.TURN, Q.SHARE.mult, Q.VAR.Jdot.modal, Q.C.EM |
| `Analysis.Colour` | 17 (+ helpers) | C.CONE.witness, C.FIBRE, C.SPLIT.fixed, C.SPECT, C.LIFT, C.VAR.drives |
| `Analysis.Flavour` | 20 (+ helpers) | F.WAVE, F.PORT, F.CLOCK, T.CONNECT.QF |
| `Analysis.Spin` | 16 (+ helpers) | S.HOPF, S.FRINGE, S.CHART, T.CONNECT.spinclock |
| `Analysis.Inertia` | 12 (+ helpers) | I.DECAY, I.MODE, I.CENTRE, I.OWNER.double, E.VAR.mode |
| `Analysis.Receivers` | 21 | G.CENTRE, G.WORK.tensor, G.MODE.tide, G.PROFILE.carried, G.STROKE.energy, E.EXT, E.MIN, E.VAR (power), E.PULSE.work, T.CONNECT.HD, T.PAIR, T.REACH, S.EXTRA.471 |
| `Analysis.IVP` | 11 (+ helpers) | G.STROKE.ivp, G.STROKE.energy, E.PULSE.exist, E.PULSE.work |
| `Finite.Targets`, `Analysis.Targets` | 0 (15 and 12 goal definitions) | uncertified goals, named in the B rows they concern |

The counts are the theorems with a `#print axioms` line. The axiom audit lists 644 theorems whose names are not marked internal. Apart from the structure lemmas Lean generates (`mk.inj`, `mk.injEq`, `sizeOf_spec`, field projections), every one of them either carries a claim of section 3 or is a helper lemma of a theorem that does (bump functions, integral identities, rank tools, square-root brackets, window lemmas), except `Joi.ce_spin_changes` (above). No theorem was found that cites a document passage without corresponding to a claim.

## 5. Prompt items 3 and 4: hypotheses, dependencies and definitions

**Claimed deductions placed in an assumption or a definition** (each a mismatch of section 0 (a) unless stated):

- `Joi.initialMomentum := 0`, `finalMomentum _ := 0`, `initialAngularTotal S := S + (−S)`, `finalAngularTotal S′ := S′ + (−S′)`: the momentum and angular conjuncts of `ce_branch_balances` hold for any S, S′ by `rfl` and `simp`.
- `AFl.RegisteredTimelikeFlight.ownTime := √(1 − V²/c²)·baseline/V`, with its own `gamma`, `energy := γE_*`, `momentum := V·energy/c²` (the IMPORT is unlabelled in these definitions). The structure's docstring calls the clock "the carried clock … of `carried_flavour_clock`"; Lean does not connect them.
- `Rec.receiver_power`: the receiver's mode equation and Hamilton's equations are hypotheses. Hamilton's equations are the physical canonical evolution (IMPORT, labelled, as E763 has it); the mode equation is the projection of the coupled variation that E323-327 derives.
- `Spi.bounded_scalar`: φ″ = 0 and zero gradient energy; φ depends on time only, and the invariance theorem `Spi.invariant_is_constant` is not composed with it. The contract's D2 signature asked for an `InvariantSpinWave` with `BoundedAllTime`; the 2B report says the step belongs to an "S.VAR" readiness C, which the contract does not contain.
- `Alg.higgs_preparation_combination` (`hE`), `Ros.xi_cc_squeeze` (the squeeze equation), `Rec.hd_weight` (the analyser sum), `Alg.ec_two_mode_samples` (J = ±1), `Alg.ec_moment_ratio` (−a²), `Alg.inertia_two_carriage` (P, H as `let`), `Alg.whole_difference_split` (the sum of stores).
- Stated as goals of the package, so B rather than M: `Spi.spin_witness_values` takes relations (4) as its premise (`AT.spin_axis_witness_goal`); `Rec.stationary_receiver` takes the stationary branch as data (`AT.stationary_branch_exists_goal`).
- Not a moved deduction: `Rec.monopole_release` takes the centre's Euler-Lagrange equation as a hypothesis; that equation is G2's centre variation (UNTRACED), labelled in the docstring. `AFl.carried_flavour_clock` takes MX-P06 at every speed; that gives only the equation g − Vg′ = γ, and the conclusion g = √(1 − V²/c²) is derived by F497's own route (differentiability through rest, p_F(0) = 0); an instance exists. `AFl.flight_inverse` takes the like-extremum spacing 2π as a hypothesis, which F505 states.
- Rows entered by hand rather than derived as log-derivatives: `Ran.qResolving` and the other Q rows (correct; they equal the program's matrix at Q560, so DIFF-16's "without printing the sensitivity matrix" is inaccurate), `Ran.historical`, `Ran.cProspective`, `Ran.gDesign`, `Ran.ecDesign`, the CAL row of `Ran.s_ranks`. Each rank statement is verified for the matrix as printed; the derivation of the matrix is a B row (L8).
- Definitions that carry derivations of the source: `AFl.evolveF` defines z_n(t) = z_n(0)e^{−inΩt} (F464's derived evolution); `Col.energy`, `reading`, `action`, `energyPlus`, `energyMinus` define the coefficient sums that C358-369 derives by orthogonality; `AFl.CarriedAction.lagrangian` encodes the substitution u_τ = u_t/g of F492-495; `Ine.CoupledAction` takes the laboratory data T and G as numbers, which is faithful to "at fixed laboratory velocity of the wave".

**Imported or untraced premises in definitions and structures, and their labels.** `Ine.CoupledAction.clock` is the IP3 clock (IMPORT) and `lagrangian` the uniform coupling (UNTRACED); both labels are in the structure and module docstrings. `AFl.MX05Clock.gamma` is MX-P05/RP2 (IMPORT), labelled. Missing or wrong labels: P5 in `Rec.receiver_power` and `Alg.f_matched_ceiling`; MG-P9 in `Alg.ec_moment_ratio`; WM carriage in `Rec.carried_residual` (the module never names WM); CC-P05 in `Alg.three_harmonics`; C-TRIG, D_σ and the buffer maps in the spin event theorems of `Alg` (the module header promises labelled hypotheses); C-JUMP nowhere; CU-P02/P13, OPL-0286 and the primitive identification in `Ran.historical`; the `His` header calls CU-P01/P12 (OBSERVED readings) the "identification"; the CAL labels (OPL-0381 UNTRACED, OPL-0405/0382 IMPORT) in `Ran.s_ranks`; the inputs of `Num.q_separate_tests`. CU-P11 is described as a hypothesis by the `Ele` header, the docstring of `whole_turn_charge` and the 2B report, but it is in no formal statement; the results that need it (q ∈ Δℤ for every complete wave, R(A_q) = Δℤ) are not stated anywhere.

**Narrower domains.** Fields smooth on all of ℝ² (`Var`), eigenfunctions solving the equation on all of ℝ (`Spe.dirichlet_spectrum`), modal or coefficient carriers (`Ele`, `Col`, `AFl`, `Ine.inertia_zero_iff`), one electric mode (`Rec.receiver_power`), one ruler direction (`Rec.monopole_release`), one scalar velocity (`Rec.proper_time_derivative`, `Ine.CoupledAction`), one clock reading (`AFl.registered_neutral_copy`), finite superpositions (`Spe.signed_cosine_readout`), a two-sided survival equation on ℝ where I191's multiplier is forward only (`Ine.survival_exponential`, kept V because the hypothesis is the differential form of the stated branch). Where a goal of the package covers the rest the claim is B; where none does, M.

**Vacuity and contradictory hypotheses.** None found. Every structure used is inhabited (`Col.FEModes`, `Col.TwistedData`, `Var.Field`, `Ine.CoupledAction`, `AFl.CarriedAction` with g = √(1 − V²/c²), `Rec.monopole_release` with f ≡ 1), and no theorem's hypotheses are jointly unsatisfiable. No admitted domain is empty where the manuscript claims content; the empty eligible sets of the rank theorems are the documents' own typing of the evidence, entered as matrices with zero rows, never as rows of zeros.

**Data provenance.** All six data blocks regenerate identically from the frozen package. Values taken from a target's own stated inputs are legitimate inputs: the T6 program's lists, the GC program's `@groups` and `@distinct`, the roster block of `work/III-search.md`, printed constants such as 0.005384 (T446), the pion inputs of I394 (also S008M note 1), the inputs of `Num.q_separate_tests` and `Num.s065_combination` (equal to the evidence). Values copied from a claimed result: the windows of `Alg.f_neutrino_witness` (M), the prospective and design matrices (B rows L8), and 4.22·10²² as the input of `Num.lee_expectation` (its own derivation is a B row). The census pairing finds pairs by entry identifier, negated MC number and the adjacent row, and tests charge only afterwards, as the contract requires; the categories "unpaired neutral self" and "other unpaired" are T214's literal reading (self = P/A/S `S`, neutral = charge 0), not chosen to reproduce the printed numbers: reading "neutral" by charge alone would give 10 and 147, not 8 and 138. Q's own program (Q518-524) defines the categories differently; the counts coincide on the data, but no theorem states Q's categories (V.Q.pairs.ids, B).

**Goals that do not yet state the missing relationship.** `FT.row_join_goal (TargetCell) (targetCell sourceProjection)` holds for any choice that makes the two functions equal, so it names no target table; likewise `FT.colour_census_goal`, `colour_comparison_values_goal` (its docstring lists the peak, 20.785, ħb/Γ, 2/3 and the pion factor; its proposition holds only the three BAI inequalities), `full_energy_transform_goal`, `bottom_share_family_goal`, `roster_name_spin_goal` and the round-spectrum goals take the very objects as arguments. They state the shape of the missing theorem; a proof for some instance would not verify the manuscript until the instance is the manuscript's object. `FT.spin_metric_family_goal` has no hypothesis and is false as an unconditional proposition. `FT.sigma_c_spacing_goal` is false on the evidence (L11). `AT.electric_modal_identification_goal`, `colour_fibre_function_space_goal` and `inertia_modal_identification_goal` carry the energy on C¹ data only (the colour one in the measure dθ, 2π times the manuscript's); `AT.spin_axis_witness_goal` covers the highest weight only; `FT.gaussian_expectations_goal` omits the IMPORT label that G251 gives the normal convention.

**Locator errors in docstrings** (the claims attached are right; the lines are not), for example: Q `eps` Q262 → Q239, `modeX` Q272 → Q275, the sector table Q288-294 → Q300-306, `signed_shares` Q300-303 → Q314-317; I `inertia_doubling` I318 → I322, `inertia_two_carriage` I349-350 → I347; S `bloch_identity` S283 → S280, `spin_store_difference` S405 → S409-411; T `five_mode_counts` T334 → T330, `extended_composition` T340-341 → T332, Lee T355 → T357; F `f_prep_counts` F546-548 → F550; C `colour_overlap` C409 → C405. The full lists are in the helpers' findings as relayed in the session; none changes a status. Inaccuracies in the implementation reports, found on the way: 2A DIFF-12 says λ = 0 is not among the source's zero cases, but G742 lists it; 2B says `spin_highest_norm` substitutes t = sin²η, where S265 and the code use t = cos²η; 2B places the pulse normalization at E535-540, where it is at E533; the contract's D1 note says `jointSigns` implements the capacity condition with four spectator bits, where T304 and the Lean use a separate three-bit test.

## 6. Prompt item 7: exact differences from external theories

Agreement with general relativity is never counted as a result here, and no formal statement reconciles the two. For each comparison the documents make: the premise of general relativity or standard physics touched, what Lean keeps, and the observation that would decide.

| Comparison (source) | Premise touched | What the formal statements keep | Deciding observation (source) |
|---|---|---|---|
| Equal monopole fall (G279-310, G756, S704, T246-248, T690) | universal coupling of all matter to one metric (equivalence principle, geodesic postulate), applied to every kind whether its fall is measured or not | `Rec.monopole_release`: d²X/dt² = −c²ff′ for every E ≠ 0, from L = −Eq (G1 IMPORT, G2 UNTRACED); universality is a conclusion; no metric, geodesic or equivalence principle in any hypothesis. Not kept formally: the vector law (M), the Routhian step (B). For μ, τ, the hyperons, Δ, K±, π, η, the charm and bottom hadrons, n̄, W, Z, H, the gluon, the positron's own fall and a share inside a whole there is no fall determination in the evidence (G756): the premise is unproven by observation there | a matched differential release after an independently measured change of carried storage (G756); a tagged fall of an unmeasured kind (G335) |
| Internal tidal response (G757, T303, T690) | common metric coupling gives one response for every orientation (ratio 1) | `Alg.gc_orientation_ratios` 1 + λχ and 1 + λχ/2; `Alg.gc_ratio_30_60` 7/5 at the GP6 trial; `Var.receiver_energy_power` holds for every F, so the work identity selects no λ; λ_G is a zero column of `Ran.historical`, one of the 24 free directions | a registered internal line at two orientations with an independently measured tide and the external moment subtracted, then an oblique third angle (G757, P7) |
| The neutron transition comparison (G325-327) | both give g_n = g_c | `Gra.ramsey_residual` 3.944 widths, kept as arithmetic with no attribution | a detector-level comparison with the scans and the calibrated shifts (G768) |
| The clock and inertia of a carried store (I324-347, I700, F497, F818) | every internal energy runs on the body's proper time, so each carries inertia e/c² and the whole obeys H = γD | `Ine.CoupledAction` keeps the clock (IMPORT) apart from the coupling (UNTRACED); `Alg.inertia_two_carriage_value` gives 6.36631 and 5 for the two carriages at V = 0.9C; C is never set to c. The laboratory-clock alternative g = 1 of F (rate γdΩ) is not formalized (B), so that algebraic difference is absent from Lean | energy and momentum at known speed for a varied carried preparation; the residual 2eW + W² − C²\|I\|² on one store (I402) |
| Electric field energy as a source of gravity (Q656) | the field's stress energy, fixed by q outside a static charge, enters the source | `Ele.electric_energy_bound` with P5 gives E_Q ≥ ω₁\|q\|/κ, and `Alg.single_mode_realizable` gives every larger energy at the same q: E_Q is not a function of q (modal data) | the gravitational acceleration of two tagged preparations with equal q and different E_Q |
| Events and the collapse (T252-309, T691, S370-389, C726) | the update propagates at speed c; outcomes are independent draws on a product space | no update time, propagation speed or single map on merged spaces in any statement; `Joi` keeps 64 of 128, all 21 pair projections full, 3/8 and 2/128 exactly. The author's setup (HINT) stands: the collapse occurs everywhere at once and separately in each internal dimension | recipients separated in space with calibrated latencies (C726); a time-resolved event on one space |
| One event horizon across frames (G758, T309, contract D.GR) | the step that merges the frames' values into one horizon | no statement of the package involves a horizon or a continuation across L; the documents say their observables do not test this step | not among these observations |
| Quantization (Q654, C443, S700, I703, G759) | ordinary action quantized in one common unit | `Alg.ordinary_action_counterexample`; `Col.chart_return_iff` as an equivalence with no integrality imposed; `Spi.spin_witness_values` keeps n and s_* separate; s_Q and s_S are separate columns | an independent spin action receipt (S, P5) |
| Standard Model assignments (Q652, F815, C716-726, T688) | identified multiplets and assignments | comparison side only; the nonidentification is kept by `Ros.total_fixes_no_component`, `Ros.shear_roster`, `Fla.dilation_preserves_rates`; the comparison arithmetic is B | — |

## 7. Deliverable D: the exact remaining gap ledger

| Entry | Location (claims) | Why it matters | Present status | Relationship needed |
|---|---|---|---|---|
| L1 energy-space bridge | W.TRACE.QCFIGE.{Q,C,F,I,G,E}, E2.M1.{C,F}, Q.SPECT.modalsums, Q.MOM.FE, C.CONE.image, C.FIBRE.space, C.SPECT.complete, C.SPECT.solution, C.SPECT.modal, F.WAVE.return, I.WAVE.zero, E.EXTRA.408 | completeness, fibre exhaustion, equality cases and every finite-energy claim on six spaces | modal, coefficient and smooth versions proved; the goals carry the energy on C¹ data only, and `FT.full_energy_transform_goal` is abstract | for H¹₀(0, L) × L² (Q, F), H¹_tw × L²_tw (C) and H¹_per,0 × L²_per,0 (I, G, E): an analysis map to coefficients and a synthesis map with both inverse identities, carrying the integral energy to the coefficient energy and also J (with E± for C and J[g_k] for Q) and the free evolution mode by mode; then each statement by continuity. For C, the bound E ≥ ν\|J\| on the function space needs only the pointwise identity E± = (M/4)∫(p ∓ νw_θ)²dμ ≥ 0 |
| L2 closed intervals | Q.SPECT.spectrum, F.WAVE.spectrum; the M rows Q.VAR.euler, Q.VAR.Jdot, F.WAVE.var | the fixed-end spectrum and the variation on the manuscript's domain | proved for eigenfunctions and fields on all of ℝ or ℝ² | `AT.dirichlet_spectrum_interval_goal` (Gronwall uniqueness reduces it to `Spe.dirichlet_spectrum`); a C² extension from [0, T] × [0, L] or `HasDerivWithinAt` versions on the rectangle; for dJ_Q/dτ = 0 the odd reflection, itself a solution because u = u″ = 0 at the ends |
| L3 round spin space and phase bundle | S.HOPF.chart, S.EXTRA.240, 249, 265, 274, S.ROUND.{spectrum, mult, complete, weights}, S.BUNDLE, S.CHART.witness, S.FIN.image, S.O1, S.O2, E2.M2.S, T.EXTRA.18.waves, T.EXTRA.322.spectrum | every spin degree and weight, the witness (7), complete positive actions on admitted families | explicit eigenfunctions, Beta integrals, normalization, the scalar branch, the chart integral and the exponential criterion proved; mathlib has no Laplace-Beltrami operator on S³ | the round metric and normalized Haar measure in the chart (η, α, β); the Laplacian on the right-character-k subspace with eigenvalues ℓ(ℓ + 2), ℓ = \|k\| + 2h, multiplicity ℓ + 1 and completeness; the left weights m = −j…j with T_{2π} = (−1)^ℓ; relations (4) (Q = Iω\|A\|² from ‖Y‖ = 1, ω² = Ω²ℓ(ℓ + 2)); the phase bundle with curvature Q da_c/s_* on every projective line and the tensor-power converse. Physical use still needs C-LIFT/C-DOMAIN (UNTRACED); an extension to k = 2 must be named |
| L4 row transcriptions | Q, C, F, S, I, G, E `.ROW.1-110`, T.ROW.1-110.s, F.EXTRA.211, T.EXTRA.11-21.join, T.EXTRA.175.noseven, q-O1, pat-O5, E2.P2.T.endstate, T.COMPLETE.795 | pat-O5 and the O1 obligations: every printed cell equal to its source at its label | the frozen rows are generated and placed (row r at line 8 + r); the helpers' joins found no discrepancy | for each target table a generator of its cells and per-column extraction rules, and ∀ c, targetCell c = sourceProjection frozenInputs c with both sides read from the files; for T1, a map from each summary cell to its appendix passage |
| L5 data not yet generated | V.Q.fracids, V.Q.pairs.ids, V.C.{counts, spin10, schema, codes}, C.COMP.{BAI, peak, pion}, C.O1, C.PROG.counts, V.F.{types, isolabels}, F.EXTRA.364, V.S.{table, unknown, tokens, list, match, elem}, T.SPIN.S.41, S.OWNER.pair, I.EXTRA.172, V.I.{zeroocc, rowlist, range}, I.RANK.m39, I.DIFF.{order, 24}, I.TEST.CG, V.G.distinct, G.EXTRA.237, V.E.quarks, E.EXTRA.676.count, Q.DELTA.bottom, Q.L.S027, T.EXTRA.16.data, T.EXTRA.17.counts, T.EXTRA.19.distinct, T.SPIN.names41, T.BOX.correspondence, T.EXTRA.396, T.EXTRA.514.timing | the V sections and the census claims of every document | the helpers' recomputations from the frozen evidence agree with every printed count and list | a kept generator for each source (`R_ratio_compilation.dat`, S027, S009T; the Σ_c and Coleman-Glashow differences; the 53 gravity blocks with a stated rule of one comparison per independent data set; the S067 entries; the III-bottom family; the name map of S606-607) and a `decide +kernel` statement for each count or list |
| L6 validated numerics | G.WIDTH.expect, G.EXTRA.251, G.STROKE.{recurrence, endpoints, truncation}, M3.G, E.PULSE.digits, T.PROG.digits | the printed digits of the two dynamic examples, the Gaussian expectations and odds, the eight-place program outputs | existence, uniqueness and the exact work identities proved, so an enclosure for one solution holds for every solution; uncertified high-precision integrations agree with every printed digit | certified bounds on 1 − Φ(k), k = 1, 2, 3; the stroke recurrence b_{k+2} = −((5/4)b_k + b_{k−1}/2)/((k + 1)(k + 2)) with a majorant tail bound on [0, 1] to 5·10⁻¹³; for EQP6 a bound on the local residual and the propagated error on [0, π], the work included; rational brackets of half-width 5·10⁻⁹ |
| L7 vector and multi-store forms | I.CENTRE.vector, I.OWNER.derivsadd, G.CENTRE.routhian, S.OWNER.own, S.EXTRA.704, E.EXTRA.395; the M rows G.CENTRE.proper, G.CENTRE.vector, E.VAR.{modeeq, phase, power}, T.EXTRA.284-287 | the centre laws as the documents state them (in ℝ³, over several stores, for the whole electric wave) | scalar, one-direction and one-mode versions proved | `AT.inertia_centre_vector_goal` with H = E_*/q and H² − C²\|P\|² = E_*² for V ∈ ℝ³; for f ∈ C¹(ℝ³), f > 0, Ẋ(t₀) = 0 and the three-component Euler-Lagrange equation, Ẍ = −c²f∇f; ∂_qΣ_k qL₀,k(y_k, ẏ_k/q) = −Σ_k E_k with each interaction counted once; the packet's Routhian at the stationary A equal to −Bq; the coupled mode equation from the projected variation and the power identities for the whole electric wave |
| L8 inverses, families, resolutions and design rows of the N sections | Q.A.370, Q.EXTRA.397, Q.SCALE.rows, q-O3, Q.EXTRA.471, Q.SCALE.secondtests; C.RANK.{matrix, family}, C.EXTRA.502, 521, 530, C.O3; F.CLOCK.inverse-other, F.RANK.inverses, F.ALIAS.families; S.FIN.{family, Iconv, inverse}, S.O3; I.RANK.{rows, family}, I.EXTRA.470, in-O3; G.EXTRA.498, G.RANK.{family, design.rows}, G.N.inverses, gc-O3; E.EXTRA.464, E.RANK.rows, E.EXTRA.504-512, E.N4.inverse, E.N5.tests, E.N6.resolution; T.REG.{spaceRanks, IS}, T.EXTRA.390, T.RANK.{rows, subsets.combos, provisos, examples}, T.EXTRA.516.intrinsic, T.EXTRA.435, T.VOLT.reuse, T.N6.{design, inverses}, C.T693.ident, pat-O8, T.SUMMARY.809 | which of the 27 constants can be fixed and how (E2 P5); the surviving families behind each rank | every rank of every printed matrix proved; the three historical inverses exact; the 24-multiplier fibre of T proved; the matrices themselves and most inverses not derived | for each forward equation F_i, ln F_i(c) = Σ_x a_ix ln c_x + const with the printed a_ix; invariance of every reading under each stated family (for example (a, v_I, κ, C, A) ↦ (αa, βv_I, γκ, ζC, Aα/(β√γ)) for I's equation (6)); each inverse as an exact identity with its nonzero denominators; for T433, F = 1 + tλ_G𝒯_ee > 0 on the trial and πt_vv_F/(t_LL_F) in the set of `Fla.four_window_set` |
| L9 what is not yet understood | C.O2, F.O2, E2.P1.F, in-O2, I.EXTRA.712, 713, 716, P1.I, P8.I, gc-O2, P1.G | the image of the complete physical packets on each space, ownership of a whole's energy, daughter maps | open in the documents themselves; their free families are proved where listed | not yet understood: the physical comparison that defines a complete packet (G_C, G_F, A_I, Adm_G, A_ec), the ownership map D_i = E_*[u_i] + ΣE_other + E_int for a named whole, and the supported daughter maps. With such a definition A_s = {x ∈ S_s : G_s(x)}, P ⊆ R_s(A_s) and R_s(A_s) \ P become statable. No rule is proposed |
| L10 single steps | every other B row | arithmetic, inequalities, propagated uncertainties, an identity or a witness that a document states | each relationship is named in its row of section 3 and in the JSON reason; where the row says "true" the audit's recomputation confirms the document | the stated relationship, as an exact rational statement, a strict bracket or a short algebraic theorem |
| L11 goals to correct | I.TEST.sigmac, S.FIN.metric, and the template goals of section 5 | a goal that is false or states no relationship cannot close its claim | `FT.sigma_c_spacing_goal` is false on the data; `FT.spin_metric_family_goal` has no hypothesis | d13 − 2·d14 = 2.420 with upper error e13 + 2e14⁻ = 0.173 and lower error e13 + 2e14⁺ = 0.333 (I280); the dispersion ω_ℓ² = Ω_λ²(ℓ(ℓ + 2) − 1 + λ⁻²) at \|k\| = 1 (I-sp 693-698) as hypothesis; each template goal instantiated with the manuscript's object |

## 8. Deliverable E: the overall coverage statement

**Verified** (370 claims, each a faithful formal statement with a kernel-checked proof under its stated premises): the exact census of both listings (charge bins, conjugate pairs and their equal cells, spin bins and vacancies, isospin bins, energy kinds and central locations, the 24 printed-key classes and 46 tied pairs); the flavour gap set over all positive gaps, its exact maximum 5087/960, the witness interval, the kaon-one branch and the alias windows; every rank of every printed design matrix, the nuisance-amplitude rank for every m, the T6 kernel of dimension 24 with the exact 24-multiplier fibre and the three exact historical inverses; the electric modal energy bound, its equality case, the turn integral and the signed return with P5; the signed cosine readout on finite superpositions; the colour cone, the coefficient fibre, the fixed-action condition with the source's two-band construction, the twisted spectrum and the chart period; the spin Beta integrals, the highest-monomial normalization, the doublet fringe, the Bloch identities and the bidegree lattice; the periodic spectra; the Euler equations, energy and power laws on smooth periodic and twisted fields; the carried flavour clock g = 1/γ from MX-P06 and MX-P05; the inertia centre derivatives along one direction; the monopole release with the cancellation of every E ≠ 0 along one direction; the tidal differential; the existence, uniqueness and exact work identities of the stroke and pulse problems; the charge-coupling force image, the zero centre derivative and the stationary derivatives on a given branch; the product-image theorem and every joint fixture; the five-mode box counts, distances and blind recoveries; every historical reduction and hold-out on generated data; and the four E1 findings, established exactly.

**Not verified**: the 335 blocked claims (section 7) and the 43 mismatched claims (section 0), whose documents derive them but whose Lean counterparts are missing or state something else.

**Coverage of the package.** Every claim ID of the contract appears in the index (row families as one entry each), and every mathematical claim of the documents that the contract does not list has its own `EXTRA` entry: the abstracts and pattern tables, sections V, P, M, A, N and L, the programs and their printed outputs, Appendix C (its comparisons as N, with their mathematics split out), Appendix D (its gaps as N or B, with their current-status mathematics split out), and sections 1-8 (scope, obligations, premises, traceability, completion tests and summaries, as restatements at their underlying IDs). Every numerical example is either V or a B row with the audit's recomputation stated.

**Completion rule.** Not every in-scope mathematical claim has a faithful checked proof under its stated premises, so the mathematical package is **not fully verified**. The verified portion is the 370 claims above; the exact blockers are the entries L1 to L11.

Lean establishes no empirical truth: the 170 N claims, and the physical identification of every V claim with an observed wave, stay outside this verification. Nor does Lean verify the translation of prose into mathematics by itself: the source-to-formalization comparison of section 3 is this audit's reading, made explicit row by row.

## 9. Premise table and law list (rule 7)

| Premise | Label | Where it enters the Lean code | Label stated there |
|---|---|---|---|
| IP3 clock q = √(1 − V²/C²) | IMPORT (local special relativity) | `Ine.CoupledAction.clock`; hypothesis `hclock` of `Alg.inertia_two_carriage` | yes |
| G1 moving-clock comparison q = √(f² − V²/c²) | IMPORT | `Rec.centre_momentum_force`, `Rec.monopole_release` (the action L = −Eq) | yes |
| G2, the store's proper-time action varies with its centre | UNTRACED | the Euler-Lagrange hypothesis of `Rec.monopole_release` | yes |
| MX-P05 with RP premise 2, γ | IMPORT | `AFl.MX05Clock.gamma`; `AFl.RegisteredTimelikeFlight` | in the first; not in the second's definitions |
| MX-P06 | UNTRACED | hypotheses `hocc`, `hP06`, `hrest` of `AFl.carried_flavour_clock` | yes |
| RP premise 2 | IMPORT | `Spi.spin_clock_energy_derivative` | yes (module) |
| physical canonical evolution | IMPORT | Hamilton's equations in `Rec.receiver_power`; the pulse system of `IVP` | yes |
| EQP1-EQP6, MG-P9 | UNTRACED | the interaction U = gqq_sλC_o sin(ηz) (`Alg`, `Rec`); the ratio hypothesis of `Alg.ec_moment_ratio` | EQP yes; MG-P9 no |
| P5, q = κ_QJ_Q | UNTRACED | `Ele.whole_turn_charge`, `Rec.receiver_power`, `Alg.f_matched_ceiling` | in the first only |
| CU-P11 | UNTRACED | named in docstrings; in no statement | — |
| H-ADD, exhaustion | UNTRACED | `Alg.delta_share_identity`, `delta_exhaustion` | yes |
| Q0, C0, F0, S0, I0, GP2-GP6 | UNTRACED | the carriers and actions of `Var`, `Ele`, `Col`, `AFl`, `Spi`, `Ine`, `Rec`, `IVP` | yes (module headers) |
| C-LIFT/C-DOMAIN | UNTRACED | the compared phase of `Spi.complete_action_return` | yes |
| CC-P05 | UNTRACED | J_* = Mν/8 in `Alg.three_harmonics` | no |
| WM carriage | UNTRACED | the force input of `Rec.carried_residual` | no |
| DY encounter models | UNTRACED | hypotheses of `Ine.survival_exponential`, `discrete_mean` | yes |
| AS-P11 assignments, BN signed counts | UNTRACED / IMPORT at source | the roster data of `Ros`; `Alg.common_neutral_no_function` | yes |
| C-TRIG, the buffer maps, C-JUMP | UNTRACED | literals of the spin event theorems of `Alg`; `Joi` | no |
| evaluated listing values; SI defining values | IMPORT | `Cen`, `Num`, `Alg.spin_owner_differences`; `Num.q_si_values` | yes |
| historical readings; apparatus laws; OPL-0286; the primitive identification | OBSERVED; IMPORT; IMPORT; UNTRACED | `His` data; `Ran.historical`; `Alg.oil_voltage_inverse`, `gc_torque_inverse` | readings and laws yes; OPL-0286 and the identification no |
| the author's collapse setup (OPL-0006, `msg_714`) | HINT | the header of `Joi`, quoted word for word with the I03-TIME and I03-SPACE statuses | yes |

**Law list.** Laws used inside the proofs: none beyond mathematics. Unreviewed laws and imports the verified results rest on: exactly the IMPORT and UNTRACED premises of this table, each as a named hypothesis, an explicit definition or a labelled data input, with the label gaps marked "no". No premise of general relativity is among them. Obligations that the documents are not required to follow (a common horizon, a body held at rest, a finite speed for the collapse update, common quantization, independent draws, a complete multiplet, agreement with a GR solution) were applied nowhere in this audit and narrowed no claim.

## 10. Process disclosures

- **Helpers and cost.** Nine helper agents audited the eight documents (T in two parts) and a tenth transcribed their tables into the JSON index; together about 4.45 million agent tokens. Each helper read its document in full, the contract rows and the Lean code, recomputed numbers from the frozen evidence with its own read-only scripts (kept in the session's scratchpad), and returned a claims table; their findings files were refused by the harness for subagents, so their findings came back as messages and are condensed in sections 0, 5, 6 and 7. The auditor re-read the Lean statements behind every mismatch of section 0 and the goals of section 5, and checked the JSON against the nine tables with an independent read-only script (0 differences).
- **One status changed by the auditor**: `F.WAVE.var`, from the helper's V to M, to match `Q.VAR.euler` (section 1). It concerns the Lean certificate, not the physics.
- **Wording.** Three reasons in the JSON were reworded by the auditor to the author's terms ("on its whole domain", "an unstated unit", "24-multiplier family"); no status or content changed.
- **Files written by this audit**, all new and under `reports/`: `LEAN-3_audit.md` and `LEAN-3_claims.json` (Write and Edit tools only), `LEAN-3_axiom_audit.lean` (the input of the axiom audit), and the logs `logs/LEAN-3_build.log`, `LEAN-3_elab_*.log`, `LEAN-3_elab_summary.log`, `LEAN-3_axiom_audit.log`, `LEAN-3_regenerate.log` (command output). Nothing under `Patterns/`, no configuration file and no earlier report was changed; the six generators were run only on copies in the scratchpad. `Pilot/` and `reports/pilot/` were not read. No outside service was contacted.

