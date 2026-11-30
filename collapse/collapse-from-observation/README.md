# Collapse from observation, in Lean

*COLLAPSE-1, 29 November 2026. A Lean 4 library, `CollapseFromObservation` (Lean 4 v4.37.0-rc1, Mathlib v4.37.0-rc1).*

This page explains, for a reader new to it, what the library proves about the author's hypothesis on why observing something makes a collapse definite, what it rests on, and exactly where the derivation stops. Every claim below names the Lean theorem that carries it. Paths are relative to the root of the Lean package.

## The hypothesis in the author's words

The author, 29 November 2026 (msg_841):

> That said, it's possible that an observation (a photon) creates limitations to what the collapse can be. Basically, you get overlap in internal dimensions, and granularity gives many fewer admissible outcomes via collapse. Let's test this hypothesis in lean. If so, it's a big proof. We've separated collapse (which happens all the time) and why observing something forces the collapse of the  probability density function.

And (msg_846), on conservation alone leaving infinitely many ways to split the whole:

> Yes, and I think we can anchor it on observations, such as that particles take all possible paths.
>
> I think we need to do proof when we do granularity and collapse. The three are intertwined. Maybe you can do the lean proof now, and do the granularity and collapse as well if the proof requires it?

His premise on the Collapse (msg_714, msg_721):

> A record isn't anything. It's just an observation that collapses the wave function"
> Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension

> the collapse premise (everywhere at once, separately in each internal dimension) is required by conservation mass energy laws

His model of one collapse (28 October, RL-224): "When we collapse the wave function, the center will shift slightly. Then, when we build the wave function, the wave function has also moved slightly". And (12 November): "remember that the collapse happens inthe past and future and this is how motion is encoded". On all possible paths (13 November, msg_75): "It's not going to be derived. Instead, it will be anchored on observations and it can be used to help contruct Geometry, Granularity and Collapse."

These words are hints. They set up each calculation; no result rests on them as evidence.

## The four steps, as restated and confirmed (msg_846)

1. **Collapse happens all the time.** Every wave collapses everywhere at once, separately in each internal dimension. On its own a collapse does not force a definite outcome: the wave's parts can still hold any shares of the whole.
2. **An observation is a photon whose wave overlaps the observed wave in the internal dimensions,** and whose own outcome differs according to which part of the observed wave it met.
3. **That overlap makes each part a separate, complete wave.** The Granularity lets a complete wave carry only whole units, and conservation fixes the total.
4. **So only a few outcomes are possible.** N whole units among k parts have only a countable set of placements; with one unit, all of it lands in one part. That is why observation makes the outcome definite: the probability density collapses to one place.

## The result in short

| Part | Status | Main theorem |
|---|---|---|
| 1. Without an observation | **PROVED** (mathematics); the anchor **PROVED ON** one observation and two premises; the collapse that happens all the time **PROVED ON** the documented centre-shift family, with the general collapse map named as not defined | `shareSet_not_countable`, `anchor_prepared_wave_spread`, `centreShift_leaves_shares_free` |
| 2. Complete parts | **PROVED** (mathematics) | `card_placements`, `mem_placements_one`, `wholeUnitVectors_eq_image` |
| 3. The bridge | One unit: **PROVED ON** six named leaves; **STOPPED AT** one missing relationship, FIBRE-DATA, proved independent of the other leaves. Two or more units: **STOPPED AT** WHOLES-ARE-PARTS (a counterexample shows FIBRE-DATA does not give it) | `one_unit_outcome_is_placement`, `observation_admissible_iff_placement`, `fibreData_not_implied`, `two_units_fibreData_allows_fractional_parts` |
| 4. The chances | **PROVED ON** three stated premises about the chance; the square in the share is the action's own normalization; no measurement postulate is used | `chance_eq_share` |

The derived core of step 3 is this: once the photon's outcomes for different parts have zero pairing, the observed wave's own data is the sum of the parts' data with no cross term, blind to every relative phase between them, and no single wave on that fibre has that data. Whether the Granularity then applies to each such part is the one thing not yet understood for one unit.

## Part 1. Without an observation

### The mathematics

**In plain words.** Split a positive whole among two or more parts, with no condition except that the shares are nonnegative and add up to the whole (conservation). There are uncountably many ways to do it.

**Lean.** `shareSet_not_countable` and `shareSet_infinite`, module `CollapseFromObservation/Shares.lean`. The proof maps the interval `[0, Q]` one-to-one into the splits, `t ↦ (t, Q − t, 0, …)`, and the interval has the size of the continuum.

**Premises.** None.

**Shown.** For every `k ≥ 2` and every `Q > 0`. **Not yet shown.** Nothing remains.

### The anchor: before an observation, more than one part carries a share

**In plain words.** If, with all paths open, there is a place where fewer particles are detected than with any single path open alone (a dark fringe), then the waves of the particles are not each in one path: at least two parts of the prepared wave carry a share.

**Lean.** `anchor_member_not_onePart` (any finite mixture of prepared waves) and `anchor_prepared_wave_spread` (identically prepared particles), module `CollapseFromObservation/Anchor.lean`.

**Premises.**
- `DarkFringe`, **OBSERVED, provisional.** The path observations compiled for the run AP1 on all possible paths report fringes built up by single particles with two paths open (AP1's observational endpoints OQ1 and OQ4; rows A08 electrons, A10 neutrons in single- and double-slit diffraction, A11 atoms). Those rows were read at the abstract level, and no measured value is on file. The comparative form of the predicate is this unit's reading of "fringes" and is on the law list.
- `WholeInOnePathPattern`, **UNTRACED.** A wave whose whole share is in one path has the odds of that path open alone (of the kind of AP1's law 18).
- `MixturePattern`, **UNTRACED.** The observed pattern is the average, with fractions as coefficients, of the odds of the waves the preparation is made of.

**Shown.** The conclusion, on these three. **Not yet shown.** The depth of the fringe as a number. **What would settle it:** the primary position counts with each path open and with both open, at matched places, with exposure and detector response (AP1's test T1).

### The collapse that happens all the time leaves the shares free

**In plain words.** The documents define one collapse precisely enough to formalize: the centre shift of AP1's reading F7, `W⁺(y) = e^{iϑ(y)} W⁻(y − D)`, the author's "the center will shift slightly". For every displacement `D` and every phase function `ϑ`, the shift keeps the total, the phase never enters a share, and every share vector over the parts is held by some wave after the shift. In a comparison basis the same shift multiplies each coefficient by its own phase and keeps every share. One such map on each internal space separately keeps every share on every space.

**Lean.** Module `CollapseFromObservation/AlwaysCollapse.lean`: `total_centreShift`, `regionShares_centreShift_phase_free`, `centreShift_leaves_shares_free`, `centreShift_shares_not_countable`, `classShare_phaseMap`, `SeparateMap`, `separate_phase_maps_keep_shares`.

**Premises.** The centre-shift form, PAP1-21, **UNTRACED** (the author's model RL-224 is the **HINT** behind it). The coefficient-phase form, MS A3's form, **UNTRACED** as a general law. Separate maps, the author's setup (**HINT**) and OPL-0007 with I03-SPACE (**UNTRACED**).

**Shown.** On a finite periodic slice of the external space, for every `D` and `ϑ`. "Everywhere at once" is represented by one map applied to the whole configuration; the formalization has no time, so it adds no condition here.

**Not yet shown: the missing definition.** The documents do not define the general component map of a Collapse, `π_b C^{(a)}_{T,ℓ}` (I03-SPACE: equation (S) "does not supply ... any component event map"), nor what chooses `D` and `ϑ` (PAP1-21: "No supplied C06 rule chooses its displacement or phase"). The theorem covers the documented family. **What would settle it:** a derivation of the collapse map from the three objects; the goal is `AlwaysCollapseFamily_goal`.

## Part 2. Complete parts

**In plain words.** If every part carries a whole number of units and there are `N` units in all among `k` parts, there are exactly `C(N + k − 1, k − 1)` possible placements. For one unit there are exactly `k`, each with the whole unit in one part.

**Lean.** Module `CollapseFromObservation/Placements.lean`: `card_placements`, `mem_placements_one`, `card_placements_one`. In the form that Part 3 feeds, as action vectors with unit `s > 0`: `wholeUnitVectors_eq_image` (the admissible action vectors are exactly the placements times `s`), `card_wholeUnitVectors`, `wholeUnitVectors_one`.

**Premises.** None (the whole-unit condition is the input Part 3 supplies).

**Shown.** For every `k ≥ 1` and `N`. **Not yet shown.** Nothing remains.

## Part 3. The bridge

The target is C-END, the collapse document's premise "every occupied terminal component independently complete" (COL-P09, OPL-0042, **UNTRACED**). It is the target here and is never assumed.

### What is formalized

- **The Granularity's test of a complete packet** (GT G17–G21), module `CollapseFromObservation/Admission.lean`: the sphere period `2πQ` (`sphere_period`), the transition after one circuit (`transition_circuit`), and the whole-turn test, which passes exactly when `Q = n s` (`wholeTurn_iff`, `wholeTurn_iff_nat`). Which waves are complete packets, so that the test applies to them, is C-LIFT and C-DOMAIN (**UNTRACED**).
- **The joint wave of the observed wave and the photon**, module `CollapseFromObservation/Joint.lean`: `joint b φ`, `Ψ(i, r) = ∑_λ b_λ(i) φ_λ(r)`, with the pairing on the product of the two fibres (`jpair_joint`), as II-granularity's pair calculation uses it.
- **The photon's outcome differing between the parts, at the strength the documents give it:** zero pairing (`TagsOrthonormal`), which follows from disjoint support (`tagsOrthonormal_of_disjoint`, II-geometry's separation A4/A7).
- **The pairing and separation of II-geometry:** `pair`, `pair_eq_zero_of_disjoint_support`, module `CollapseFromObservation/Basic.lean`.
- **The Collapse's separate maps:** `SeparateMap` (Part 1), and `separate_map_blind_after_overlap`.

### What is derived from the overlap (mathematics on the joint wave)

- The data that comparisons on the observed fibre alone read (its occupation matrix) is `∑_{λ,μ} b_λ b_μ† ⟨φ_μ, φ_λ⟩`. The cross term between two orthogonal parts is exactly `Q_λ Q_μ ⟨φ_μ, φ_λ⟩`: it vanishes exactly when the photon's two outcomes have zero pairing, and it is proportional to that pairing otherwise (`occ_joint`, `contract_parts`, `cross_term_eq_zero_iff`).
- With zero pairing, that data is the sum of the parts' own data (`occ_joint_orthonormal`) and is blind to every relative phase between the parts (`occ_rephase`); with a nonzero pairing a relative phase changes it (`occ_sees_relative_sign`).
- With zero pairing and two parts occupied, no single wave on the observed fibre has that data (`no_single_wave`). Without a distinguishing photon the data is that of the one wave `∑_λ b_λ` (`occ_common_tag`).
- The canonical potentials add on the parts' separate variables (`jpair_joint_orthonormal`), the form II-granularity gives for independently prepared separated packets, and the parts exhaust the action (`jaction_joint_orthonormal`, `action_sum_of_orthogonal`).

This is "separate" in step 3, derived. "Complete" is the next step.

### The bridge for one unit

**In plain words.** Suppose the outcome of the Collapse keeps the photon's zero-pairing outcomes on the parts, keeps the total of one unit, and its data on the observed fibre is made of admitted complete waves (FIBRE-DATA). Then the whole unit is in one part and every other part is empty. Without the photon, the unchanged wave meets FIBRE-DATA at every share vector, so nothing selects a part and the shares stay free. With the photon, a share vector meets it exactly when it is one of the `k` placements.

**Lean.** Module `CollapseFromObservation/Bridge.lean`: `one_unit_outcome_is_placement`, `one_unit_outcome_wholeUnitVector` (the same in Part 2's form), `without_observation_fibreData`, `observation_admissible_iff_placement`, `placement_fibreData` (FIBRE-DATA is consistent with an observation).

**Leaves (the pilot's four kinds: M mathematics, H a premise with its label, R a missing relationship, O a missing observation).**

| Leaf | Kind | Label | Lean |
|---|---|---|---|
| JOINT: the outcome is a joint wave of this form | H | UNTRACED (of the kind of EX-P05's pair amplitude) | `joint` |
| TAGS: the photon's outcomes have zero pairing and unit norm | H | UNTRACED as physics; zero pairing from disjoint support DERIVED | `TagsOrthonormal` |
| TAG-KEPT: the outcome keeps those outcomes on the parts | H | UNTRACED (I03-SPACE's shared supported outcome, COL-P17) | the outcome is `joint b φ` with the same `φ` |
| PARTS: the parts are orthogonal classes | H | DERIVED for the analyser's eigenchannels; COL-P17 UNTRACED in general | `PartsOrthogonal` |
| Q-KEPT: the parts' actions sum to the incoming unit | H | UNTRACED (CE's branch result `Q' = Q`, a clause of COL-P09 other than completeness); DERIVED for the centre-shift family by `total_centreShift` | hypothesis `htot` |
| FIBRE-DATA | **R** | missing relationship | `FibreData` |
| the separation results above | M | proved | module `Joint` |

**FIBRE-DATA, stated exactly.** The outcome's data on the observed fibre, the occupation matrix `M`, is `∑_t c_t c_t†` for some waves `c_t` on that fibre, each passing the whole-turn test with positive action. It combines the author's hint that the Granularity is "the admissable standing waves" (**HINT**), GT's admission on C-LIFT and C-DOMAIN (**UNTRACED**), and a definition the documents do not give: what the Collapse's map on one internal space acts on when that space's wave is correlated with another particle's. Here that is read as the occupation matrix.

**Shown.** The conclusion, on the leaves. Also shown: FIBRE-DATA is not implied by the other leaves (`fibreData_not_implied`): at the collapse document's worked shares `3/4, 1/4` of one unit, every other leaf holds, and the joint wave passes the whole-turn test as one whole, yet FIBRE-DATA fails. So FIBRE-DATA is exactly what is missing, and nothing else is.

**Not yet shown.** FIBRE-DATA itself. What is not yet understood: how the Collapse's map on one internal space acts on a configuration correlated with another particle, and whether its outcome data on that space is made of admitted complete waves. **What would settle it:** a derivation of the component map `π_b C^{(a)}` on a correlated configuration from the three objects (I03-SPACE's open gap; the goal `FibreData_goal`), or the observations the documents name for C-END: resolve both terminal actions in a single trial and compare the outgoing phase against a prepared reference (the collapse foundation's gap row for OPL-0042); recombine the two components while controlling their relative phase, then resolve the terminal transfer in a separately prepared analyser (II-granularity, Appendix C, first row).

### Two or more units

**In plain words.** For two units, FIBRE-DATA alone does not make each part whole. The outcome with part actions `1/2` and `3/2` (in units of `s`) has data `diag(1/2, 3/2)`, which is the sum of the data of the two admitted wholes `(1/2, √3/2)` and `(1/2, −√3/2)`, each of action one.

**Lean.** `two_units_fibreData_allows_fractional_parts`, module `CollapseFromObservation/Bridge.lean`. On the leaf WHOLES-ARE-PARTS, Part 2's count follows for every `N`: `outcome_on_wholesAreParts`.

**Stopped at.** WHOLES-ARE-PARTS (**R**): every part of the outcome carries a whole number of units, which is C-END's completeness clause applied to the parts. What is not yet understood: whether the admitted wholes of an outcome are the parts that the photon distinguishes. **What would settle it:** the same derivation of the component map, now for two or more units (the goal `WholesAreParts_goal`); the observation that would decide it is a resolved count of whole units per part for a two-unit preparation through a distinguishing photon. This stop concerns what FIBRE-DATA reaches. It decides nothing against the hypothesis: its only premise beyond mathematics is FIBRE-DATA, this unit's reading.

C-END's last clause, that the selected part keeps its phase, is not needed for any count and is not addressed; it is stated as `PhaseRetained_goal`.

## Part 4. The chances

**In plain words.** For one unit, Part 3 makes the outcomes exclusive: the whole unit lands in exactly one part. If the chance of the outcome in which part `λ` receives the whole depends only on that part's incoming share (the same dependence for every partition), chances of exclusive outcomes add, chances are nonnegative, and a part holding the whole share is selected with certainty, then each outcome's chance is its part's share, `Q_λ / Q`. The square in the share comes from the action itself: `Q_λ = ∑_i |b_λ(i)|²` is the canonical action (GT eq. (1)), not a probability postulate.

**Lean.** Module `CollapseFromObservation/Chances.lean`: `additive_unit_interval_linear`, `chance_eq_share`, `chances_sum_one`. The documents' own route, CE's uniform prepared phase selecting the interval `[0, p)`: `ce_phase_interval`.

**Premises.** `ChanceMerge`, `ChanceNonneg`, `ChanceCertain`, all **UNTRACED** (the first is the analogue of CE's V1, "additivity and lossless mixing"). GT eq. (1), **DERIVED** in GT on spin A1–A3 (**UNTRACED**). For the documents' route: C-VOL and C-PHASE (**UNTRACED**).

**Not used.** The square law for position (II-P: LT-P16 **IMPORT**, LT-P17 **UNTRACED**, LT-P18 **UNTRACED**) is carried as `PositionSquareLaw` and used by no theorem. The textbook measurement postulate, the Born rule as an axiom, projection, decoherence and einselection are used nowhere in this library.

**Not yet shown.** The three chance premises from the three objects (the goal `ChanceRule_goal`).

## Part 5: the whole turn from self-interference

*TRIP-1, 30 November 2026, a side proof in six further modules, `CollapseFromObservation/Trips*.lean`. The full page is [WHOLE_TURN.md](WHOLE_TURN.md).*

The author's answer to why a complete wave must pass the whole-turn test (msg_855, HINT): "If it's not a proper stanging wave, then you have constructive and destructive interference. The wave function can't exist."

- **The mathematics (PROVED).** If every trip round a closed turn multiplies the contribution by the same phase factor, the sum over trips grows in proportion to the number of trips when the factor is one and stays bounded otherwise; with `e^{2πix}` the bound is `1/|sin(πx)|` and the averages tend to `1` or `0` (`norm_tripSum_le`, `tripAvg_limit_ne_zero_iff`). The dichotomy needs no averaging prescription; reading the bounded case as "the wave cannot exist" is a premise (EXIST-READING), and without the normalizing factor it fails (`tendsto_abelUnnormalized`).
- **The whole-turn condition (PROVED ON the anchor's external clause, OBSERVED, and ROUTE-TURN, TRIP-PHASE and EXIST-READING, UNTRACED).** ROUTE-TURN: a wave's trips round its internal turn are routes. TRIP-PHASE: one trip multiplies the contribution by `e^{i·action/s}`, the same every trip, with no loss. Then the wave the trips leave exists exactly when `J ∈ sℤ` (`wave_exists_iff_wholeTurn`). On the electric value-plane turn, `∮Θ = 2πJ_Q`, and with the two parts of CU-P11 that remain premises (TURN-Q, the choice of that turn; TRIP-DOMAIN, that the wave makes its own trips) this is CU-P11's form `exp(2πiJ_Q/s) = 1` (`electric_whole_turn`). Without TRIP-PHASE the turn returns the wave exactly at every `J_Q` and every circulation passes (`tripPhase_not_implied`), as the documents' stop says.
- **The circle spaces and the colour cycle (STOPPED AT each space's internal turn).** The documents of colour, inertia, gravitational coupling and charge coupling define several cycles each and not which one is the turn; every named cycle's closing is proved on TRIP-PHASE, and the choice changes which waves pass. For colour, `J_C` and `2J_C` are one closing up to the uncalibrated unit, a fifth candidate arises on TRIP-SIGN (UNTRACED), and three explicit waves separate every pair of candidates (`colour_closings`, `same_lattice_up_to_unit`, `lowest_line_closings`, `quarter_pair_closings`, `overtone_closings`).
- **FIBRE-DATA (STOPPED AT TRIP-DOMAIN).** Proved: with the photon's outcomes at zero pairing, whatever multiplier each part's trips carry, no cross term between parts appears (`occ_tripAveragedParts`); WHOLES-ARE-PARTS gives FIBRE-DATA, so Part 3's two stops are one (`fibreData_of_wholesAreParts`); and FIBRE-DATA with orthogonal admitted wholes is equivalent to WHOLES-ARE-PARTS (`fibreDataOrth_iff_wholesAreParts`). The missing relationship is TRIP-DOMAIN: which waves make the trips when the observed wave is correlated with the photon. If the orthogonal waves of the observed data make them (ORTH-TRIPS, which is WHOLES-ARE-PARTS restated), the counts follow for every number of units (`orthTrips_placements`) and without the photon the shares stay free; if the joint wave makes them as one, neither FIBRE-DATA nor WHOLES-ARE-PARTS follows (`jointTrips_not_fibreData`). The two readings agree on every uncorrelated wave (`tripDomain_not_implied`). Nothing of Part 3's stop is derived; it is restated as one question, the same as CU-P11's "complete" clause, asked for a correlated configuration.

120 further theorems, certified on `propext`, `Classical.choice` and `Quot.sound` only; 4 further goals in `CollapseFromObservation/TripsTargets.lean` (not certified). The modules of Parts 1 to 4 are unchanged. One independent Iron Man review found no blocking point; its findings are addressed in one consolidated round of edits.

## Part 6: the domain of the whole-unit test

D-SPACE tests one wave per internal space. The up flavour wave can close with two fractional modal actions, and the proton's electric thirds close with signed total one. D-JOINT allows two negative returns to close together on the product-return premise. In the photon experiment, testing the separated parts gives exactly $k$ placements of one unit in $k$ parts. Testing the correlated wave preserves CE's $3/4,1/4$ split. With D-SPACE, part ownership is equivalent to ORTH-TRIPS, so TRIP-1's open question is carried as one named premise. Neither reading alone gives one whole unit at one place on a detector; the two ownership premises make different demands on the transfer to it, and each such premise, with its reading's test, is equivalent at the recipients to the constraint itself. Parts 5–6 sit against general relativity's premise that a change moves at the speed of light; the common-time update stands in its place. [Proofs, premises and observation constraint](DOMAIN.md)

49 further theorems and 14 definitions in four certified modules (`CollapseFromObservation/Domain*.lean`), certified on `propext`, `Classical.choice` and `Quot.sound` only; 6 further goals in `CollapseFromObservation/DomainTargets.lean` (not certified). One independent Iron Man review found no blocking point; its findings are addressed in one consolidated round of edits.

## Premise table

| ID | Lean | Statement | Label | Source | Used by |
|---|---|---|---|---|---|
| OBS-FRINGE | `DarkFringe` | a place where fewer particles are detected with all paths open than with any one path open alone | OBSERVED, provisional (quotation level; the comparative form is this unit's reading) | AP1 OQ1, OQ4; rows A08, A10, A11 | anchor |
| ONE-PATH | `WholeInOnePathPattern` | a wave wholly in one path has that path's odds | UNTRACED | of the kind of AP1 law 18 | anchor |
| MIX | `MixturePattern` | the observed pattern is the average, with fractions as coefficients, of the members' odds | UNTRACED | this unit | anchor |
| F7 | `centreShift` | `W⁺(y) = e^{iϑ(y)} W⁻(y − D)` | UNTRACED (PAP1-21); HINT behind it (RL-224) | AP1 (14.1) | Part 1 collapse |
| A3-FORM | `phaseMap` | each comparison coefficient gains its own phase | UNTRACED as a general law | MS A3 | Part 1 collapse |
| SEP | `SeparateMap` | one map per internal space, acting on its own data | HINT (msg_714); UNTRACED (OPL-0007, I03-SPACE) | collapse document | Parts 1 and 3 |
| JOINT | `joint`, `jpair` | the joint wave and the product pairing | UNTRACED | EX-P05's kind; II-granularity eq. (16) | Part 3 |
| TAGS | `TagsOrthonormal` | the photon's outcomes have zero pairing and unit norm | UNTRACED as physics; zero pairing from disjoint support DERIVED | II-geometry A4/A7 | Part 3 |
| TAG-KEPT | outcome of the form `joint b φ` | the outcome keeps the photon's outcomes on the parts | UNTRACED | I03-SPACE, COL-P17 | Part 3 |
| PARTS | `PartsOrthogonal` | the parts are orthogonal classes | DERIVED for eigenchannels; COL-P17 UNTRACED in general | CE | Part 3 |
| Q-KEPT | hypothesis `htot` | the parts' actions sum to the incoming whole | UNTRACED; DERIVED for the centre-shift family | CE, `Q' = Q` | Part 3 |
| GT-TEST | `WholeTurn` | the transition returns after one circuit | its equivalence with `Q = n s` DERIVED; its application to complete packets UNTRACED (C-LIFT, C-DOMAIN) | GT G17–G21 | Part 3 |
| FIBRE-DATA | `FibreData` | the outcome's data on a fibre is made of admitted complete waves | R, missing relationship | this unit, from the HINT, C-LIFT/C-DOMAIN and I03-SPACE's open gap | Part 3, one unit |
| WHOLES-ARE-PARTS | `WholesAreParts` | every part of the outcome carries whole units | R, missing relationship (C-END's completeness clause on the parts) | C-END | Part 3, `N ≥ 2` |
| GT(1) | `action` | `Q = ∑ |b_j|²` | DERIVED on spin A1–A3 (UNTRACED) | GT eq. (1) | Parts 2 to 4 |
| CHANCE | `ChanceMerge`, `ChanceNonneg`, `ChanceCertain` | the chance depends on the part's share alone; exclusive outcomes add; nonnegative; certain at the whole | UNTRACED | this unit; CE V1 is the analogue | Part 4 |
| C-VOL, C-PHASE | `ce_phase_interval` | intervals of a uniform prepared phase | UNTRACED | CE | Part 4, the documents' route |
| LT-P16, LT-P17, LT-P18 | `PositionSquareLaw` | the square law for position | IMPORT, UNTRACED, UNTRACED | II-P | carried, not used |
| The author's words | none | msg_841, msg_846, msg_714, msg_721, RL-224, msg_75 | HINT | as quoted above | setups only |

## Law list

Every law below is a red flag under the author's rule 7. None passes as derived from Geometry, Granularity or Collapse here; each goes to the author for review.

| Law | Disposition | Results resting on it |
|---|---|---|
| FIBRE-DATA | not derived; the one missing relationship for one unit | `one_unit_outcome_is_placement`, `observation_admissible_iff_placement` (the second direction) |
| WHOLES-ARE-PARTS | not derived; C-END's completeness clause on the parts | `outcome_on_wholesAreParts` |
| The comparative reading of "fringe" (`DarkFringe`) | this unit's reading of the quoted observations, UNTRACED | the anchor |
| ONE-PATH, MIX | UNTRACED | the anchor |
| The centre-shift form (PAP1-21), MS A3's form | UNTRACED, already on file | Part 1's collapse results |
| Separate maps (OPL-0007, I03-SPACE) | UNTRACED; the author's setup is HINT | `SeparateMap` results, `separate_map_blind_after_overlap` |
| JOINT, TAGS, TAG-KEPT, Q-KEPT | UNTRACED | Part 3 |
| C-LIFT, C-DOMAIN (what the whole-turn test applies to) | UNTRACED, already on file (OPL-0031, OPL-0032) | through FIBRE-DATA |
| CHANCE-MERGE, CHANCE-NONNEG, CHANCE-CERTAIN | UNTRACED, new | `chance_eq_share` |

**Imports a result rests on: none.** LT-P16 (IMPORT) is carried and not used. The measurement postulate of standard quantum mechanics, the Born rule as an axiom, projection, decoherence and einselection are not used.

## Where a formal statement differs from its source

- `DarkFringe` is stronger than the quotations, which report fringes without the single-path counts at the same place.
- The fibres are finite coefficient spaces (`Fin n → ℂ`, any finite `n`), as GT's tensor is built on finite mode families; the documents' waves live on their full internal domains.
- The centre shift is formalized on one finite periodic slice of the external space; AP1's family applies it slice by slice with its own `D(t)`.
- FIBRE-DATA reads "the component of a correlated configuration on one space" as the occupation matrix. The documents do not define that component.
- There is no time in this formalization. "Everywhere at once" is one map applied to the whole configuration; nothing here bears on the time of the update.
- Every theorem is stated at the strength it is proved. The two stops are stated as stops, with their premises.

## The comparison premises this touches

**Standard quantum mechanics' measurement postulate** (projection onto an outcome with Born odds, for any wave and any number of units; IMPORT, comparison only) is the premise under test. Here, for one unit, a definite outcome follows from the photon's zero-pairing outcomes and the Granularity on the fibre's data, and only then: without the photon nothing selects a part (`observation_admissible_iff_placement`). The chance equals the share on stated premises (`chance_eq_share`), not by an axiom. Where the two part: the postulate gives whole counts for every number of units by assumption; here FIBRE-DATA gives them for one unit and leaves fractional parts possible for two (`two_units_fibreData_allows_fractional_parts`). The burden is on the postulate, which assigns the definite outcome without naming what produces it; here the mechanism is named and its one missing piece is stated exactly. What would decide between them: the recombination test with a controlled relative phase and the single-trial resolution of both terminal actions named above, and the derived dependence of the cross term on the pairing of the photon's two outcomes (`contract_parts`), read as the visibility of a recombination while that pairing is varied.

**General relativity's premise that a change moves at the speed of light** (IMPORT, comparison only). This formalization represents the update as one map on the complete configuration with no time; it neither uses nor tests that premise. The deciding observation is the collapse document's (Appendix C, "Common-time event"): on a prepared correlated configuration, compare the onsets of the local physical changes at separated participants on registered clocks, with instrument latencies removed.

**Obligations that we are not required to follow** (none is used by any theorem, and none is proved here to follow from the conservation laws): that a measurement must be a projection; that the chance must be the Born rule as an axiom; that the update must spread at the speed of light; that a correlated pair must carry a general pair canonical action.

## Counts

- **91 theorems** declared and certified, in nine modules (Basic 13, Shares 5, Anchor 2, AlwaysCollapse 13, Placements 8, Admission 5, Joint 20, Bridge 21, Chances 4). The axiom scan checks 104 theorems: these 91 and the 13 equation lemmas Lean generates for definitions.
- **41 definitions** in the certified modules.
- **5 goals** stated and not proved, in `CollapseFromObservation/Targets.lean` (not certified): `FibreData_goal`, `WholesAreParts_goal`, `PhaseRetained_goal`, `AlwaysCollapseFamily_goal`, `ChanceRule_goal`.
- **Leaves.** M: every theorem above, proved. H: the premises of the table with their labels. R: FIBRE-DATA, WHOLES-ARE-PARTS, the three chance premises, ONE-PATH, MIX. O: the fringe counts at matched places (AP1 T1); the single-trial resolution of both terminal actions; the recombination test with controlled relative phase; for two units, a resolved count of whole units per part.
- **Axioms.** Every theorem rests only on `propext`, `Classical.choice` and `Quot.sound`. No file contains `sorry`, `admit`, an `axiom` declaration or `native_decide`.

## What Lean checks and what it does not

**Lean checks** every step of every proof from the hypotheses written in its statement, so no premise can hide inside a proof: a theorem's premises are exactly its hypotheses and the definitions it names. It checks that the library builds, and (with `#print axioms`) which axioms each theorem rests on.

**Lean does not check** that a definition says what its source says: that `joint` is the documents' joint wave, that `DarkFringe` is what the observations carry, that `FibreData` is a fair reading of the Granularity on a correlated configuration. It does not check the labels, the physical identifications, that an observation holds, or that a goal in `Targets` is true. Those need a reader comparing the definitions with the sources.

## Files

- `collapse/collapse-from-observation/CollapseFromObservation.lean`: the root, importing every module.
- `collapse/collapse-from-observation/CollapseFromObservation/Basic.lean`: pairing, action, share vectors.
- `.../Shares.lean`: Part 1, the mathematics.
- `.../Anchor.lean`: Part 1, the anchor.
- `.../AlwaysCollapse.lean`: Part 1, the centre shift and separate maps.
- `.../Placements.lean`: Part 2.
- `.../Admission.lean`: the Granularity's whole-turn test.
- `.../Joint.lean`: Part 3, the joint wave and the separation results.
- `.../Bridge.lean`: Part 3, the bridge, the independence of FIBRE-DATA, the two-unit counterexample.
- `.../Chances.lean`: Part 4.
- `.../Targets.lean`: the goals (not certified).
- `.../DomainReadings.lean`, `.../DomainWaves.lean`, `.../DomainCollapse.lean`, `.../DomainObservation.lean`: Part 6, the two readings, the flavour, electric and colour waves, the Collapse with the photon, the detector constraint.
- `.../DomainTargets.lean`: Part 6's goals (not certified).
- `collapse/collapse-from-observation/DOMAIN.md`: Part 6's page.

Build from the package root with `lake build CollapseFromObservation`.

## Check it yourself

Ask an AI agent: "Build the Lean library `CollapseFromObservation` with `lake build CollapseFromObservation`, confirm that no file under `collapse/collapse-from-observation/` contains `sorry`, `admit`, an `axiom` declaration or `native_decide`, run `#print axioms` on every theorem and confirm that only `propext`, `Classical.choice` and `Quot.sound` appear, and then read each definition and each theorem's hypotheses against the premise table of this README and tell me where a statement says more or less than its source."
