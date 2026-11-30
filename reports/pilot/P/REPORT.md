# Track P of the decomposition pilot: which constants the observations on file fix, and what would fix the others

PILOT-P, 29 November 2026. Lean package `~/lean\patterns`. Brief: `reports/pilot/PILOT_BRIEF.md`, sections 6 and 6a (the author's `msg_809`, `msg_810`, `msg_811`).

**Status.** Every module compiles (logs in `reports/pilot/P/logs/`). `guard.py check reports/pilot/FREEZE_finite.json` exits **0** (23 frozen files unchanged). `guard.py audit reports/pilot/P/deps.json reports/pilot/P/register.json` exits **0** (993 declarations read, 58 leaves, 0 problems). All 412 theorems of track P's modules rest on `propext`, `Classical.choice` and `Quot.sound` only. There is no `sorry`, no axiom declaration and no added premise. The blocks agree with the design engine's own `blocks()` (engine parity true, commit `4e2b4261`).

**The answer in four lines.**
- **Fixed by the observations on file: 3 constants**, κ_Q, s_Q and G, by the three historical rows.
- **Not yet fixed: 24 constants.** For each one, a theorem proves that every point that fits all observed data has a partner that also fits and differs in that constant. This holds for every observed value.
- **Fixed once the named observations are made: all 24.** The 24 observations of T506–512 together give rank 27, and none of them can be dropped (24 theorems).
- **Directions no listed observation fixes: 0.**

What is proved, and what is not, in the author's terms (rule 9, brief 6a item 5):
- **(a) Proved.** For every observed value, the observations on file leave 24 constants free. They also leave free every other unknown and every relationship listed below.
- **(b) Not shown either way.** Whether some derivation within the documents' scope could fix them. In the author's sentence: "it's possible that the geometry cannot be completely numerically defined based on the constraints in the scope of this document."

## 1. The list the author asked for

### 1a. The 27 constants

Each row gives: the status on file and its theorem, the observation that would fix it, and what would fix it fully.
- **Fixed** is `Pilot.Fixes.Constants.<x>`. **Not yet fixed** is `Pilot.Unfixed.Constants.<x>`. **Fixed once made** is `Pilot.Fixes.Constants.<x>_by_candidates`.
- Every observation in column 4 is the documents' own (T506–512). None is the agent's proposal.
- Each candidate observation `c` also has the theorem `Pilot.Needed.Constants.<c>`: it cannot be dropped.
- Line locators: T = `III-patterns.md`. Q, C, F, S, I, G, E = the seven space documents.

| Constant | On file | Theorem | Observation that would fix it (documents' words) and source | What would fully fix it |
|---|---|---|---|---|
| κ_Q | **fixed** by the Millikan 1916 stopping slope | `Fixes.Constants.κQ` | on file (T390, T452–456) | fixed. Rests on CU-P02/P13 (IMPORT) |
| s_Q | **fixed** by oil drops and stopping slope | `Fixes.Constants.sQ` | on file (T389–390, T441–456) | fixed. Rests on Stokes drag (IMPORT) and the primitive step Δ = κ_Q s_Q (UNTRACED). Separate test, P6: E_circ/ω = \|J_Q\| |
| G | **fixed** by the Cavendish torsion arm | `Fixes.Constants.G` | on file (T391, T460–471) | fixed. Rests on the inverse-square torsion reduction, OPL-0286 (IMPORT). Its connection to the overlaps is OP-G1, outside this document's scope |
| L_Q | not yet fixed | `Unfixed.Constants.LQ` | `cQ_len`: "Resolve endpoint separation L_Q" (T506; Q466) | in scope: `cQ_len` |
| v_Q | not yet fixed | `Unfixed.Constants.vQ` | `cQ_mode`: "count nodes and time an indexed harmonic, v_Q = L_Q ω_n/(nπ)" (T506; Q466) | in scope: `cQ_len` and `cQ_mode` |
| α_Q | not yet fixed | `Unfixed.Constants.αQ` | `cQ_energy`: "On a calibrated circular reference with two equal axes A, measure the energy delivered to that wave, α_Q = 2E_Q/(L_Q ω_n² A²)" (T506; Q467) | in scope: all three Q observations |
| a_C | not yet fixed | `Unfixed.Constants.aC` | `cC_len`: "Register the signed seam and measure circumference, a_C = 𝒞/(2π)" (T507; C521–523, C534) | in scope: `cC_len` |
| ν_C | not yet fixed | `Unfixed.Constants.νC` | `cC_mode`: "Time a directionally resolved indexed harmonic, ν_C = ω_h/h" (T507; C535) | in scope: `cC_mode`, with the clock rate independently registered (C526) |
| M_C | not yet fixed | `Unfixed.Constants.MC` | `cC_energy`: "On the directed mode in the source's amplitude convention, M_C = E_ref/(ω_h² A_0²)" (T507; C536) | in scope: `cC_mode` and `cC_energy` |
| L_F | not yet fixed | `Unfixed.Constants.LF` | `cF_len`: "Resolve both endpoints" (T508; F671) | in scope: `cF_len` |
| v_F | not yet fixed | `Unfixed.Constants.vF` | `cF_mode`: "an independently indexed mode on the flavour clock, v_F = L_F ω_n/(nπ)" (T508; F670) | in scope: `cF_len` and `cF_mode`. On file, the flavour windows only bound v_F/L_F |
| 𝓘_F | not yet fixed | `Unfixed.Constants.IF` | `cF_energy`: "Measure a separately owned turning-point energy, 𝓘_F = 2E_F/(ω_n²A²)" (T508; F672) | in scope: `cF_mode` and `cF_energy` |
| Ω_S | not yet fixed | `Unfixed.Constants.ΩS` | `cS_beat`: "Time indexed degrees three and one, Ω_S = Δω/(√15−√3)" (T509; S519) | in scope: `cS_beat`. Alternative route for the product Ω_S s_S: the spin-energy inverse of P8 (§1b) |
| s_S | not yet fixed | `Unfixed.Constants.sS` | `cS_flip`: "Measure the mechanical angular impulse of a complete axial flip on a one-action doublet, s_S = \|ΔL_n\|" (T509; S518) | in scope: `cS_flip`. The received CAL s_S = ħ is an IMPORT identification, not an observation (T435), and is not used |
| a_I | not yet fixed | `Unfixed.Constants.aI` | `cI_len`: "Measure an internal circumference or indexed wavelength, a_I = nλ_I/(2π)" (T510; I472) | in scope: `cI_len` |
| v_I | not yet fixed | `Unfixed.Constants.vI` | `cI_mode`: "Time the identified mode, v_I = a_I ω_n/n" (T510; I473) | in scope: `cI_len` and `cI_mode` |
| κ_I | not yet fixed | `Unfixed.Constants.κI` | `cI_energy`: "Measure its owned energy and amplitude, κ_I = 2E_I/(A²ω_n²)" (T510; I474) | in scope: `cI_mode` and `cI_energy` |
| C | not yet fixed | `Unfixed.Constants.C` | `cI_clock`: "An external baseline, speed and clock ratio give C = V/√(1−(dτ/dt)²)" (T510; I475) | in scope: `cI_clock`, whose forward equation is the IP3 clock (IMPORT). Outside this document's scope: OP-G2 would derive that clock from the objects (contract A2) |
| a_G | not yet fixed | `Unfixed.Constants.aG` | `cG_len`: "Resolve a registered internal circumference, a_G = 𝒞_G/(2π)" (T511; G488, G532) | in scope: `cG_len` |
| v_G | not yet fixed | `Unfixed.Constants.vG` | `cG_mode`: "At zero reference tide, v_G = a_G ω_n/n" (T511; G489, G533) | in scope: `cG_len` and `cG_mode` |
| κ_G | not yet fixed | `Unfixed.Constants.κG` | `cG_energy`: "Known work and a measured normalized turning amplitude give κ_G = 2E_G/(ω_n²A²)" (T511; G490, G534) | in scope: `cG_mode` and `cG_energy` |
| λ_G | not yet fixed | `Unfixed.Constants.lamG` | `cG_tide`: "A gradiometer reads χ = −δa_∥/δx_∥. After the external moment subtraction, λ_G = [(ω_∥/ω_⊥)²−1]/χ" (T511; G491, G535, G432–436) | in scope: `cG_tide`, with the external moments and tide of P7 measured |
| R_E | not yet fixed | `Unfixed.Constants.RE` | `cE_len`: "Resolve circumference ... R_E = 𝒞_E/(2π)" (T512; E470) | in scope: `cE_len` |
| c_E | not yet fixed | `Unfixed.Constants.cE` | `cE_mode`: "and an indexed frequency, c_E = R_E ω_n/n" (T512; E471) | in scope: `cE_len` and `cE_mode` |
| κ_E | not yet fixed | `Unfixed.Constants.κE` | `cE_energy`: "Measure stored energy and calibrated amplitude, κ_E = 2H_E/(A²ω_n²)" (T512; E472) | in scope: `cE_mode` and `cE_energy` |
| g | not yet fixed | `Unfixed.Constants.g` | `cE_force`: "a signed conjugate-force probe at z = 0 for g = −F_z(0)/(q q_s λ C_o η)" (T512; E474) | in scope: `cE_cycle` and `cE_force` |
| η | not yet fixed | `Unfixed.Constants.η` | `cE_cycle`: "Use a full display cycle for η = 2π/Δz" (T512; E473) | in scope: `cE_cycle` |

**Outside this document's scope, for every constant.** The author writes (`msg_811`, a HINT): "when we work on particle reconstruction, and the early universe, we'll uncover relationships that will fix the constants." The documents name no such relationship for any of the 24. A relationship from either place would enter as a new row of `Constants.json`, and the generator would then show which constants it fixes.

**The full-rank theorem.** `Pilot.Split.P5.constants` proves the following, from the leaves `P5.H_onFile` (H) and `P5.O_candidates` (O). Take two points that both reproduce the three anchors on file and both read the same 24 candidate values. They are equal in all 27 constants.

**Non-vacuity.** `Pilot.P.Constants.nonempty`: for every observed value and every bound, some point fits all observed data. No "not yet fixed" theorem is vacuous.

**The exact flavour set.** The generated predicate `Pilot.Fits.Constants` carries the flavour constraint at the strength of its upper bound, v_F/L_F ≤ 5087/(960π) ns⁻¹. The documents derive a stronger condition: the spacing lies in the disconnected surviving set. The plain-mathematics leaf `Pilot.Leaf.P5.exact_flavour_set` is proved by `Pilot.Proof.P5.exact_flavour_set`, via `Pilot.P.ManualFlavour.exact_set_kept`. Every partner of the 24 "not yet fixed" theorems keeps the spacing exactly. So all 24 results also hold under the exact set `Patterns.Finite.Flavour.passes`.

### 1b. The other unknowns

| Unknown | Status on file | Theorem (not yet fixed) | Observation that would fix it, and theorem | Whose |
|---|---|---|---|---|
| n_H\|A_H\|, the Higgs preparation amplitude (I429, I457–464) | not yet fixed | `Unfixed.InertiaHiggs.nAH` | the Higgs anchor on file plus **one** calibrated inertia-energy measurement `cI_energy` (T510) fix it: `Fixes.InertiaHiggs.nAH_by_candidates`. The anchor on file fixes only this mixed combination (I464) | documents' |
| The seven factors of one cell of the detectable yield (P4): exposure X, produced yield r_prod, branching share B, survival P_survive, acceptance a, efficiency ε, migration R_i | not yet fixed | `Unfixed.P4Yield.{X, rprod, Bf, Psurv, acc, eff, Rmig}` | each supplied for the named channel (contract P4: "Supply r_prod, B, P_survive, a, ε, R_i, exposure ..."): `Fixes.P4Yield.<x>_by_candidates`. None can be dropped (`Needed.P4Yield.*`). Split: `Split.P4.yield` | documents' |
| ΔE_sp and Δ(ΣE_other+U) of the proton–Δ⁺ and neutron–Δ⁰ pairs (P8; S397–413) | not yet fixed. The evaluated whole difference fixes only their sum | `Unfixed.SpinStores.{dEsp, dOther, dEsp2, dOther2}` | "For a spin-energy inverse independently determine Δ(ΣE_other+U)" (contract P8; S716): `Fixes.SpinStores.*_by_candidates`, split `Split.P8.spin_stores`. With n_Δ and n_p resolved, ΔE_sp = Ω_S s_S(n_Δ√15 − n_p√3) then fixes the product Ω_S s_S | documents' |
| Ω_F = πv_F/L_F on the four meson beats | not yet fixed (T236) | `Unfixed.FlavourAlias.spacing` | independently resolved indices, plus the kaon beat rate read as a value on them (T708): `Fixes.FlavourAlias.spacing` | documents' |
| The four gaps d_i = \|m_i−n_i\| | not yet fixed; the dilation partner doubles every gap and keeps every rate | `Unfixed.FlavourAlias.gap` | resolved indices (T708): `Fixes.FlavourAlias.gaps` | documents' |
| The eight mode numbers m_i, n_i | not yet fixed, even with Ω_F and every gap held (common translation) | `Unfixed.FlavourAlias.mode_m`, `mode_n` | their own direct resolution (T708; F670). That reading is the value itself, so no theorem is written | documents' |
| The 205 signed electric components of the 41 roster wholes (AS-P11) | not yet fixed: "A total alone uniquely identifies zero of the 205 components" (T224) | certified, strong form: `Patterns.Finite.Roster.total_fixes_no_component`; also `shear_roster`, where 15 roster vectors change with every charge sum kept | both quadratures at a common epoch, J_i = det(X_i, P_i) (T708). Leaf `P2.O_q_circulation` | documents' |
| Flavour tag-to-mode placements | not read by any observation on file (F N6: zero identified indices per row) | count only: `Algebra.f_prep_counts` (720 bijections, or 36). No "not yet fixed" theorem written | resolve m, n, τ (contract P2) | documents' |
| The 46 tied pairs of equal printed keys | equal keys (`Census.equality_classes`) | no "not yet fixed" theorem written | T701: resolve all coordinates for an equality claim. For a difference, one incompatible reading suffices (`P2.O_equal_keys`) | documents' |
| Tagged placements of the 770 cells, neutral reversal, spin placement | no tagged preparation on file | no "not yet fixed" theorem written | `P2.O_tagged_placement`, `P2.O_neutral_reversal`, `P2.O_spin_turn` (contract P2) | documents' |

Counts: **230 other unknowns are proved not yet fixed** by a Lean theorem: 1 Higgs, 7 yield, 4 spin-store, 13 flavour and 205 electric. **All 230 have a fixing observation named by the documents.** The placements, tied pairs, neutral reversal and spin turn have their fixing observations named (missing-observation leaves), but no "not yet fixed" theorem is written for them.

### 1c. Relationships not yet derived (brief 6a): each is a free function or scalar

| Relationship (gap) | Lean leaf (missing relationship) | Proved for every value | Depends on the value (two-value) | What would fix it |
|---|---|---|---|---|
| The closing comparisons G_s on colour, flavour, inertia, GC, EC, and spin windings other than the one with the stated lift (P1) | `Leaf.P1.R_closing` | `ForAll.P1.local_on_complete`: every local result holds on every complete packet, whatever G_s is | `Unfixed.ClosingP1.verdict`: for every admissible G_s and every allowed wave, another admissible G_s gives the opposite verdict | in scope: derive G_s(x_s) on complete packets with its return or action comparison, then test a tagged packet at a predicted boundary (T702). Outside this document's scope: the particle reconstruction or the early universe (`msg_811`, HINT). No specific relationship is named |
| The common-history maps C_{s,ℓ}, the history set and its permitted labels (P3) | `Leaf.P3.R_common_history` | `ForAll.P3.whole_in_product`: every whole lies in the product of the local images (T257), for every history | certified `Joint.three_space_fixture`: a fixed-total history admits 4 of the 8 sign triples that independent choices give | in scope: the construction of T703, and a repeatable tagged parent with its separated daughters. Outside this document's scope: the particle reconstruction (`msg_811`, HINT) |
| Necessity from conservation (P3) | `Leaf.P3.R_necessity` | none stated | none written | exclude the intermediate histories of (T), or distinguish the equal-total alternatives of (S) (contract P3) |
| The production map (P4) | `Leaf.P4.R_production_map` | none stated | r_prod is free: `Unfixed.P4Yield.rprod` | a supported production map from an independently prepared whole (SR558–560). Outside this document's scope: the particle reconstruction or the early universe (`msg_811`, HINT) |
| A positive lower bound r₀ on the detectable rate (P4) | `Leaf.P4.R_lower_bound` | `ForAll.P4.exposure_excludes`: for every r₀, the exposure ln10/r₀ gives every member a mean of at least ln 10 | `Proof.P4.no_finite_exposure` (plain mathematics): without a bound, no finite exposure suffices (SR558–559) | a fixed production-and-decay model with an identified rate, uncertainty and response (SR559) |
| The separation comparison Ω₀(d; q_s) and its force (P8) | `Leaf.P8.R_separation` | none stated by the documents | `Unfixed.SeparationP8.force`: another admissible Ω₀ gives a different force at every separation | in scope: derive Ω₀(d; q_s) and its force derivative on the claimed source branch (contract P8) |
| The connection f of the external G to the overlap normalization (P7) | `Leaf.P7.R_G_overlap` | `ForAll.P7.torsion_fixes_G`: for every f, the torsion anchor fixes G (T471) | none written; the documents state no condition on f | outside this document's scope: OP-G1's agreed result, with RP premise 1 at its OP-G1 status, OPL-0296 and a source normalization (T471; contract A2) |

## 2. Directions no listed observation fixes

**None**, in each of the four generated systems. With the candidates, the ranks are full:
- Constants: 27 of 27.
- InertiaHiggs: 4 of 4.
- P4Yield: 7 of 7.
- SpinStores: 4 of 4.

The FlavourAlias system has no generated rank. Its fixing theorems give Ω_F and the gaps from resolved indices and one rate. Each mode number is read directly.

## 3. The blocks and their order of solution

Inputs:
- `reports/pilot/P/declaration.json` has 263 unknowns and 309 relations. It is built by `scripts/make_declaration.py` from the four tables and the certified roster, and the script prints each input's sha256.
- `reports/pilot/P/blocks.json` was computed by `blocks.py` with engine parity.

The result: **63 independent blocks**, with no unknown untouched. Each block is its own problem. No relation joins two blocks, so the blocks can be solved in any order. Within each block the order is fixed. A block's hub is the relation that would split it if removed.

| Order | Block (size) | What is on file | Order inside the block |
|---|---|---|---|
| 1, solved now | {κ_Q, s_Q} (2), hub `oil` | oil and voltage | voltage fixes κ_Q, then oil fixes s_Q |
| 1, solved now | {G, f} (2), hub `overlap` | torsion | torsion fixes G. f stays free (OP-G1) |
| 2, reduced space on file | {v_F, L_F, 𝓘_F, m_i, n_i} (11), hubs the D, B_d and B_s windows and `cF_energy` | the four windows | the windows confine (Ω_F, d) to the exact surviving set. Then resolved indices fix the gaps, one rate fixes Ω_F, `cF_len` fixes L_F, and v_F and 𝓘_F follow |
| 3, anchor with a free preparation unknown | {a_I, v_I, κ_I, n_H\|A_H\|} (4), hub `higgs` | the Higgs anchor (dimension 4 → 3) | `cI_len`, `cI_mode`, `cI_energy`. Then n_H\|A_H\| follows from the anchor |
| 3 | {Ω_S, s_S, Δother_p, Δother_n} (4), hubs the two whole differences | two whole differences (4 → 2) | either `cS_beat` and `cS_flip`, or the two other-store determinations |
| 4, nothing on file | {L_Q, v_Q, α_Q} (3), {R_E, c_E, κ_E} (3), {a_G, v_G, κ_G} (3); hubs the energy candidates | none | length, then indexed frequency, then energy |
| 4 | {ν_C, M_C} (2), {g, η} (2) | none | `cC_mode` then `cC_energy`; `cE_cycle` then `cE_force` |
| 4 | {a_C}, {λ_G}, {C} (1 each) | none | one observation each |
| 4 | {X, r_prod, B, P_survive, a, ε, R_i, r₀} (8), hubs `yieldThreshold` and `lowerBound` | none for a proposed family | each factor supplied, then the threshold comparison s(X) = s_threshold (T704) |
| 4 | 41 blocks of 5: the electric components of each roster whole | each whole's charge sum | both quadratures for each component |
| 4 | {G_col}, {G_fl}, {G_in}, {G_gc}, {G_ec}, {G_sp,other}, {history maps}, {Ω₀} (1 each) | none | each its own derivation |

## 4. The gaps P1 to P9

| Gap | Unknowns (contract E2 and its lines) | Theorems | Leaves |
|---|---|---|---|
| P1 | G_s for colour, flavour, inertia, GC, EC and other spin windings (a free function each); the electric signed action comparison | `ForAll.P1.local_on_complete`, `Unfixed.ClosingP1.verdict` | R `P1.R_closing`; H `P1.H_local` (DERIVED); O `P1.O_q_signed_action`, `P1.O_boundary_test` |
| P2 | the 770 cell placements; the 205 electric components; the flavour m, n, τ; the neutral reversal tuple; the spin turn; the 46 tied pairs | `Split.P2.flavour`, `Unfixed.FlavourAlias.*`, `Fixes.FlavourAlias.*`, `Proof.P2.alias_nonempty`; certified `total_fixes_no_component`, `shear_roster`, `equality_classes`, `f_prep_counts`, `dilation_preserves_rates`, `translation_preserves_gap`, `kaon_one_branch_attained` | H `P2.H_alias` (IMPORT); O `P2.O_fl_indices`, `O_fl_rate`, `O_tagged_placement`, `O_q_circulation`, `O_neutral_reversal`, `O_spin_turn`, `O_equal_keys`; M `P2.alias_nonempty` (proved) |
| P3 | the history h, the label ℓ, the maps C_{s,ℓ}, the recipient capacities | `ForAll.P3.whole_in_product`; certified `common_history_subset`, `three_space_fixture` | R `P3.R_common_history`, `P3.R_necessity`; H `P3.H_local_domains` (DERIVED); O `P3.O_parent_daughters` |
| P4 | r_prod, B, P_survive, a, ε, R_i, X for one cell; the production map; the lower bound r₀ | generated `P4Yield` (7 not yet fixed, 7 fixing, 7 needed), `Split.P4.yield`, `ForAll.P4.exposure_excludes`, `Proof.P4.no_finite_exposure` | O `P4.O_factors` and five original products (CMS Chatrchyan 2013AR, Lee, Kinoshita, ACHARD 2001B, AAD 2020T Fig. 7(b)); R `P4.R_production_map`, `P4.R_lower_bound`; M `P4.no_finite_exposure` (proved) |
| P5 | the 27 constants; the Higgs preparation amplitude; the discrete flavour aliases | generated `Constants` (24 not yet fixed, 3 fixed, 24 `_by_candidates`, 24 needed, `nonempty`) and `InertiaHiggs`; `Split.P5.constants`; `Proof.P5.exact_flavour_set`; `ManualFlavour` | the twelve P5 H leaves of §5; O `P5.O_candidates`; M `P5.exact_flavour_set` (proved) |
| P6 | no unknown of the model. The precision inputs of the historical inverses are missing | none | O `P6.O_millikan1913_transits`, `O_millikan1916_covariance`, `O_cavendish_raw`, `O_action_receipt` |
| P7 | λ_G (a constant, §1a); the external moments and tide; the Ramsey apparatus shift; the connection f of G | `ForAll.P7.torsion_fixes_G`; `Unfixed/Fixes.Constants.lamG` | O `P7.O_neutron_reference`, `O_moments_tide`, `O_oblique`; R `P7.R_G_overlap` |
| P8 | Ω₀(d; q_s) and its force; ΔE_sp and Δ(ΣE_other+U) for two pairs | generated `SpinStores` (4 not yet fixed, 4 fixing, 2 needed), `Split.P8.spin_stores`, `Unfixed.SeparationP8.force` | R `P8.R_separation`; H `P8.H_wholeDiff` (IMPORT); O `P8.O_other_stores`, `O_williams_ryan`, `O_dipole_source` |
| P9 | no unknown of the model. The detector-level products are missing; "Each absence blocks only the corresponding measurement inverse" | none | O `P9.O_q_detector`, `O_c_detector`, `O_f_detector`, `O_s_detector`, `O_pion_endpoint` |

Gaps without a split, and why:
- **P1, P3 and P8's Ω₀.** Each is one relationship. The documents state no smaller relationship whose conjunction gives it, so a split would only restate it.
- **P6, P7, P9.** These are lists of missing measurements, each its own leaf.

## 5. Premise table and law list (rule 7)

Every premise leaf (kind H) with its label (`reports/pilot/P/register.json` gives each premise in full):

| H leaf | Label | Register entry |
|---|---|---|
| `P5.H_onFile` (the three anchors read their values) | OBSERVED | B2 `MET`/`DATA` |
| `P5.H_oil_reduction` (Stokes drag with slip correction) | IMPORT | B2 `MET` |
| `P5.H_primitive_step` (Δ = κ_Q s_Q, d_m identified) | UNTRACED | B2 `Q0`/`Qref`, CU-P01/P12 |
| `P5.H_photoelectric` (dV/dν = 2π/κ_Q) | IMPORT | B2 `MET`, CU-P02/P13 |
| `P5.H_torsion_law` (K_tor Δθ = G ΔS, inverse-square reduction) | IMPORT | B2 `MET`/`COMP`, OPL-0286 |
| `P5.H_flavour_windows` (the four evaluated rates) | IMPORT | B2 `DATA`/`F0` |
| `P5.H_flavour_beat` (rate = dΩ_F) | IMPORT | MX-P05 (`Fport`) |
| `P5.H_flavour_clock` (the carried-clock branch) | UNTRACED | MX-P06 (`Fcarry`) |
| `P5.H_higgs` (evaluated Higgs anchor) | IMPORT | S126M, HG-P02 |
| `P5.H_higgs_branch` (e_H = D_H) | UNTRACED | HG two-store branch |
| `P5.H_ip3_clock` (q² = 1 − V²/C², for `cI_clock` only) | IMPORT | IP3 clock (`Icarry`) |
| `P5.H_forms` (the candidates' forward equations) | UNTRACED | B2 `Q0, C0, F0, S0, I0, G0, E0` |
| `P2.H_alias` (the four beats at their windows) | IMPORT | windows, MX-P05, with MX-P06 and F0 UNTRACED |
| `P1.H_local` (the local results for allowed waves) | DERIVED | on the Forms' UNTRACED selections |
| `P3.H_local_domains` (the history coordinates lie in the local domains) | DERIVED | B2 `EV`/`JOINT`, with the setup OPL-0006 a HINT |
| `P8.H_wholeDiff` (the evaluated whole differences, identity (8)) | IMPORT | S016M/S017M/B033M |

**Law list.**
- **Laws used in any proof:** none beyond mathematics.
- **Unreviewed laws and imports the results rest on:**
  - **IMPORT:** Stokes drag with slip correction; the photoelectric work relation and s_Q = h/(2π); the inverse-square torsion reduction on OPL-0286; MX-P05; the evaluated rate windows; HG-P02/S126M; the listing values of the spin pairs; the IP3 clock (for C's candidate only); the classical stationary-action evolution `Ecan` (for `cE_force` only).
  - **UNTRACED:** CU-P01/P12 and d_m = 1; MX-P06; the HG two-store branch; the selections of the seven Forms, which give the candidates' rows; GP2–GP4 and WM's moment subtraction (for `cG_tide`); EQP4 (for `cE_force`).
- **HINT:** the author's collapse setup (OPL-0006, `msg_714`). It is stated in `P3.R_common_history`: one common label and time, with a separate map on each internal space.

These are the premises named by the documents. The pilot adds none, and none enters as an axiom.

## 6. The premises of general relativity touched (rule 8)

1. **The external G and the torsion reduction.** G is fixed only through the IMPORT inverse-square torsion reduction on OPL-0286. Nothing on file connects it to any internal constant:
   - The G column adds no row to a GC constant (G505–518).
   - `ForAll.P7.torsion_fixes_G` proves that G stays fixed for every connection f to the overlaps.
   - The premise of general relativity touched: one universal G, with its far-field Newtonian limit, sets the response of every energy to a source.
   - In the documents, the receiver's tidal response carries its own constant λ_G, which is not fixed by G. `Unfixed.Constants.lamG` proves λ_G is left free for every observed value.
   - The observation that decides is `cG_tide`: (ω_∥/ω_⊥)² − 1 = λ_G χ on a tagged receiver, after the external moments are subtracted, with the oblique test (ω₄₅/ω_⊥)² = 1 + λ_Gχ/2 (P7). The burden is on the premise of one universal coupling. General relativity has no such internal susceptibility; this is stated as a premise, not as a derived prediction of general relativity.
   - The author's hint that "the inverse square law is derived from the overlaps, and curvature" is not used: the reduction stays IMPORT until OP-G1. No flux enters any statement of the track.
2. **The moving clock.** The fixing observation of C rests on the IP3 clock q² = 1 − V²/C², local special relativity as received (IMPORT). OP-G2 would derive that clock from the objects (contract A2). The Galileo clock comparisons are excluded as an anchor of C: their reduction integrates general relativity's coordinate-to-proper-time relation (I N2). That premise is the reason they are excluded, so it is never load-bearing here.
3. **Equal fall.** Every fall comparison has zero derivative in the constants and fixes none (G N3). Agreement with general relativity's equal-fall premise is not counted as a result. The Ramsey number stays an alarm on an IMPORT reduction (G325–328). The observation that could decide is P7's comparison against an independent local gravity reference.
4. **A change moving at the speed of light.** The relationship `P3.R_common_history` uses one common label and a separate map on each space, which is the author's setup. No finite-speed spread enters any theorem.
5. **The event horizon** (the part under attack). Track P has no horizon input, so this item is not touched (contract A2).

## 7. Where a formal statement is weaker or stronger than its source (rule 9)

1. **Flavour, weaker in `Pilot.Fits.Constants`.** The flavour constraint enters only at its upper bound, not as the exact disconnected set. Restored by `Proof.P5.exact_flavour_set`: every "not yet fixed" result holds under the exact set. Nothing is weakened in the results.
2. **Flavour windows used as bounds.** The windows are the quoted centres ± one quoted uncertainty, as F.GAPS intersects them. By the correction of 29 November, a quoted standard uncertainty is not a bound. So the bound v_F/L_F ≤ 5087/(960π) and the alias predicate are at the strength of the documents' derivation, which reads each window as the admitted set. The partners of the "not yet fixed" theorems keep the spacing exactly, so those results hold whatever width (or none) is used. `Fixes.FlavourAlias.spacing` reads a rate as an exact value.
3. **Anchors as exact equalities.** Anchors enter as equalities (the anchor contract). "Fixed" means determined as a function of the observed values. The quoted uncertainties of the three historical values are not propagated in Lean (T N4 propagates them).
4. **Candidate observables.** Each candidate is the documents' inverse quantity, with preparation data (n, A, r, χ, q, q_s, λ, C_o, V) treated as known readings. Two examples are V/√(1−q²) for C and [(ω_∥/ω_⊥)²−1]/χ for λ_G. Each is a strictly monotone function of the measured reading at fixed preparation data, so it fixes the same constant. Uncertainty propagation is not formalized.
5. **P4, narrower than the source.** The system is one cell (one period, channel and bin). The source s_i is an integral or sum over cells; each cell is a copy.
6. **SpinStores, narrower than the source.** dEsp and dOther are additive unknowns. Equation (9), ΔE_sp = Ω_S s_S(n_Δ√15 − n_p√3), connects them to the constants in the blocks declaration only, not as a Lean theorem: the factor is irrational and n_Δ, n_p are discrete unknowns.
7. **The Higgs.** n_H is absorbed into nAH = ln(n_H\|A_H\|).
8. **The general missing-observation leaves.** They have the form `model = observed`, so their measurement content is in the docstring, not in the proposition.
9. **The missing-relationship leaves of P1 and P3.** They state the form of the relationship with the function free. That the function is unknown is the content (brief 6a).
10. **P1's only condition.** `Unfixed.ClosingP1.verdict` uses one condition, that G_s selects among allowed waves, because the documents state no other for the five spaces and other spin windings. The electric CU-P11 closing and the spin lift on its winding are excluded from `R_closing`, because they are stated.
11. **Observations left out of the predicate, and why.** None of these is a weakening:
    - The zero-derivative observations (fall comparisons, charge ratios) bear on no constant.
    - The 39 whole energies carry their own free amplitude and an additive binding term, so they are satisfied at every value of the constants (I.RANK).
    - The spin CAL is an IMPORT identification, not an observation (T435).
12. **No result is weakened.** Every "not yet fixed" is proved for every observed value and is written as proved. Nothing is called "possible" that the math proves.

## 8. What is not yet understood (rule 10)

- The closing comparisons G_s on colour, flavour, inertia, GC, EC and other spin windings.
- The common-history maps C_{s,ℓ}, the history set and its permitted labels. Also how to exclude (T)'s intermediate histories, or distinguish (S)'s equal-total alternatives, for a claim of necessity.
- The production map, and whether any positive lower bound on the detectable rate exists for the proposed families.
- The separation comparison Ω₀(d; q_s).
- The connection of the external G to the overlap normalization (OP-G1). The moving clock behind C's fixing observation (OP-G2).
- The Forms' forward equations (UNTRACED selections) behind all 24 fixing observations.
- Whether a relationship from the particle reconstruction or the early universe fixes any of the 24 constants (the author's `msg_811`). On (b) the author's sentence stands: "it's possible that the geometry cannot be completely numerically defined based on the constraints in the scope of this document."

No rule is offered for any of these.

## 9. Files, tool notes and cost

**Tables:** `reports/pilot/P/tables/{Constants, InertiaHiggs, P4Yield, SpinStores}.json`. Each row is cited and checked against its lines.

**Generated modules:** `Pilot/P/{Constants, InertiaHiggs, P4Yield, SpinStores}.lean`, with `summary_*.json` and `TABLE_*.md`.

**Manual modules:**
- `Pilot/P/ManualFlavour.lean`. The generator cannot express a union of intervals or integer unknowns.
- `Pilot/P/ManualLeaves.lean`. The leaves, splits, plain-mathematics proofs, for-every-value theorems and two-value theorems are not uniform work.
- Driver: `Pilot/P/ReadP.lean`, which writes `deps.json`.

**Register, declaration and blocks:** `reports/pilot/P/register.json`, `declaration.json` (from `scripts/make_declaration.py`) and `blocks.json`.

**Tool notes:**
- **Generator.** `gen_system.py` emits a catch-all `| _ => 0` in a weight function even when the weight is nonzero on every observable, and Lean rejects it as redundant. This happened on the first SpinStores table. Adding the documents' second evaluated pair (neutron–Δ⁰) removed it, and the table needed that pair anyway. The generator was not changed.
- **Blocks.** `blocks.py --engine-parity` needs an absolute scratch path; with a relative path the engine child is not found.

**Token cost:** not known to the agent.
