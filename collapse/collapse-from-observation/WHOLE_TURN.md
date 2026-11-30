# The whole turn from self-interference, in Lean

*TRIP-1, 30 November 2026. A side proof inside the Lean 4 library `CollapseFromObservation` (Lean 4 v4.37.0-rc1, Mathlib v4.37.0-rc1), with one independent review under the Iron Man protocol and one consolidated round of edits.*

This page explains what the side proof TRIP-1 shows about the question every internal space stops at: why a complete wave must pass the whole-turn test. Every claim names the Lean theorem that carries it. Paths are relative to the root of the Lean package.

## The author's words

The session's question (msg_854's answer): "The documents have the test, a wave returning to itself after a whole turn in whole units. They don't have why complete waves must pass it."

The author's answer, 30 November 2026 (msg_855):

> If it's not a proper stanging wave, then you have constructive and destructive interference. The wave function can't exist. Is this the question you were asking?

On the proposal below (msg_857): "go".

His earlier words on all possible paths (13 November 2026, msg_71, msg_75):

> I bet the wave function is created by the particles taking all possible paths and interfering with itself.

> It's not going to be derived. Instead, it will be anchored on observations and it can be used to help contruct Geometry, Granularity and Collapse.

His premise on the Collapse (msg_714, msg_721), stated before Part D, which uses COLLAPSE-1's outcome of a Collapse:

> A record isn't anything. It's just an observation that collapses the wave function"
> Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension

These words are hints (**HINT**). They set up each calculation; no result rests on them as evidence. No ruling ID was supplied; the message numbers are locators.

## The proposal he approved (msg_857: "go")

As the session wrote it:

- **Why the documents stop.** Turning the electric wave's values once all the way round brings the wave back exactly, for any amount of turning `J`, whole or not (the electric pattern document: "The derivation of CU-P11 stops exactly at `R_{2π}(u,π)=(u,π)` for all real `J_Q`"). The shape alone never interferes with itself.
- **Where the interference does the work.** On the anchor of all possible paths, the wave takes every path, including the paths that go round the internal turn once, twice, three times and so on, and these add. If each trip adds the phase `2πJ/s` (its action over the unit), the trips line up and the wave exists when `J` is a whole number of units. Otherwise they cancel, and the wave cannot exist: the author's sentence, in mathematics.
- **The premise it rests on:** one trip round the internal turn adds the phase "action ÷ s". The run AP1 on all possible paths named this as its one missing piece, "a clock counted along each path" (PAP1-8, **UNTRACED**).
- **Observations that bear on it:** electron, neutron and atom interference, whose fringe spacing gives the phase per length as momentum ÷ ħ; the enclosed-loop phase, a closed loop adding a fixed phase set by what it encloses.
- **What it would close:** the electric whole-turn condition CU-P11 (**UNTRACED**); which of the colour space's four candidate cycles is compared; possibly COLLAPSE-1's missing relationship FIBRE-DATA.

## The result in short

| Part | Status | Main theorems |
|---|---|---|
| A. The sum over trips | **PROVED** (mathematics) | `tripAvg_of_int`, `norm_tripSum_le`, `tendsto_tripAvg_zero`, `tripAvg_limit_ne_zero_iff` |
| B. The whole-turn condition | **PROVED ON** ANCHOR-EXT (OBSERVED), ROUTE-TURN, TRIP-PHASE and EXIST-READING (UNTRACED): the wave the trips leave exists exactly when `J ∈ sℤ`. For the electric space, **PROVED ON** these and TURN-Q and TRIP-DOMAIN for an isolated wave (UNTRACED, both parts of CU-P11): CU-P11's form `exp(2πiJ_Q/s) = 1` for every electric wave that makes its own trips. TRIP-PHASE is proved not implied by the other premises. For the four circle spaces each named cycle's closing is **PROVED ON** the same premises; the choice is **STOPPED AT** each space's internal turn, which its documents do not define | `wave_exists_iff_wholeTurn`, `electric_whole_turn`, `tripPhase_not_implied`, `circle_closings`, `electric_cycles_differ`, `inertia_cycles_differ` |
| C. The colour cycle | **STOPPED AT** the colour internal turn (the colour documents define four cycles and not which one is the turn). Derived on the way: the four cycles' actions and what each returns; `J_C` and `2J_C` are one closing up to the uncalibrated unit; on TRIP-SIGN (UNTRACED) the circuit through `2π` gives a fifth candidate, `J_C ∈ s(ℤ + ½)`; three explicit waves separate every pair of the remaining candidates | `colour_closings`, `same_lattice_up_to_unit`, `colour_circuit_returns_neg`, `lowest_line_closings`, `quarter_pair_closings`, `overtone_closings` |
| D. FIBRE-DATA | **PROVED** (mathematics on JOINT and TAGS): whatever multiplier each part's trips carry, no cross term between parts appears; WHOLES-ARE-PARTS gives FIBRE-DATA; FIBRE-DATA with orthogonal admitted wholes is equivalent to WHOLES-ARE-PARTS. **STOPPED AT TRIP-DOMAIN** (R): which waves make the trips when the observed wave is correlated with the photon. On the reading ORTH-TRIPS, which is WHOLES-ARE-PARTS restated as a statement about trips, the counts follow for every number of units; on JOINT-TRIPS neither FIBRE-DATA nor WHOLES-ARE-PARTS follows. Nothing of COLLAPSE-1's stop is derived; its two stops become one | `occ_tripAveragedParts`, `fibreData_of_wholesAreParts`, `fibreDataOrth_iff_wholesAreParts`, `orthTrips_placements`, `jointTrips_not_fibreData`, `tripDomain_not_implied` |

The derived core is this. If every trip round a closed turn multiplies the contribution by the same phase factor, the sum over trips grows in proportion to the number of trips when that factor is one and stays bounded otherwise; there is no third case. TRIP-PHASE makes the factor `e^{2πiJ/s}`, so on the reading that a bounded sum is the destructive interference by which the wave cannot exist (EXIST-READING, the author's sentence in mathematical form), a wave that makes every trip exists only when `J` is whole. Without TRIP-PHASE the electric turn returns the wave exactly at every `J_Q`, every trip adds in step, and nothing selects whole units: that is exactly where the documents stop.

## Part A. The sum over trips

**In plain words.** Add the numbers `1, e^{2πix}, e^{4πix}, …, e^{2πi(N−1)x}`, one for each trip. If `x` is a whole number, every term is `1`: the sum is `N` and its average is `1`. If `x` is not whole, the terms turn round the circle and cancel: however many trips are added, the sum never gets longer than `1/|sin(πx)|`, so its average shrinks to zero.

**Lean.** Module `collapse/collapse-from-observation/CollapseFromObservation/TripsMath.lean`.
- `tripAvg_of_int`: if `x` is an integer, `(1/N) ∑_{n<N} e^{2πinx} = 1` for every `N ≥ 1`.
- `norm_tripSum_le`: if `x` is not an integer, `‖∑_{n<N} e^{2πinx}‖ ≤ 1/|sin(πx)|` for every `N`.
- `tendsto_tripAvg_zero`: if `x` is not an integer, the averages tend to `0`; `tendsto_tripAvg` states both cases at once.
- `tripAvg_limit_ne_zero_iff`, the form Parts B to D use: the averages have a nonzero limit exactly when `x` is an integer.
- For any multiplier `u` of size one (`geomSum`, `geomAvg`): the bound `2/‖u − 1‖` (`norm_geomSum_le`); the partial sums are bounded exactly when `u ≠ 1`, with no average at all (`geomSum_bounded_iff`); the attenuated normalized average `(1 − ρ)∑ρⁿuⁿ` tends to `1` or `0` in the same two cases as `ρ → 1` (`tendsto_abelValue`).
- Two results that show what the verdict rests on: without the normalizing factor the attenuated sum `∑ρⁿuⁿ` tends to `(1 − u)⁻¹`, which is not zero, for every `u ≠ 1` (`tendsto_abelUnnormalized`); and with loss per trip, `‖u‖ < 1`, the averages tend to `0` whatever the phase (`tendsto_geomAvg_zero_of_norm_lt_one`).

**Premises.** None.

**Shown.** For every real `x` and every `N`. These are the run AP1's formulas (7.1) to (7.3) (page 7, "Every return on the circle"), with `χ = 2πx`. The in-step/out-of-step dichotomy needs no averaging prescription. Reading the out-of-step case as "nothing is left" is a reading relative to the number of trips: AP1 page 7, "The prescription matters", and `tendsto_abelUnnormalized`. Part B names that reading as a premise. The trips are counted in one sense, `n ≥ 0`; for `‖u‖ = 1` the two-sided sum over `|n| < N` is the one-sided sum plus its conjugate minus `1`, so it has the same dichotomy (stated, not formalized). **Not yet shown.** Nothing remains of the mathematics.

## Part B. The whole-turn condition

### The premises

- **ANCHOR-EXT** (**OBSERVED**, provisional, at the level of the quotations). Routes that an experiment opens add, each with a size and a phase. These are the run AP1's anchored parts OQ1–OQ4: single particles building up a pattern (A08, electrons), interference of neutrons (A10), atoms (A11) and molecules (A12–A14), and the enclosed-loop phase (A16, A20; their sources name an enclosed flux). They were read at the abstract level; no measured value is on file. AP1 labels its summing law PAP1-1 "import, observed".
- **ROUTE-TURN** (**UNTRACED**). The routes of a wave include its trips round its internal turn, a closed cycle of the wave's own data traversed `n` times, and every trip number is an open route. This is the anchor's internal clause. The observations on file carry no internal route (AP1: "OQ1–OQ4 do not anchor this extension"). It is not AP1's PAP1-2, which extends paths to the points of an internal circle, where AP1's sum selects the mode spectrum through PAP1-9 and does not compare an action.
- **TRIP-PHASE** (**UNTRACED**), `TripPhase`, in three parts: one trip multiplies the contribution by `e^{iA/s}`, where `A` is the action of one trip (the identification of AP1's clock phase `ω_nσ[γ]`, PAP1-8, with `A/s`); the factor is the same for every trip; and a trip loses no size. For a turn generated by a constant reading `J` through `2π`, `A = 2πJ`, so the factor is `e^{2πiJ/s}`. AP1's own circuit multiplier is PAP1-9's `e^{ikL}` (**IMPORT**), which is not used. The no-loss part is load-bearing: a trip that loses size leaves no wave at any `J` (`TripRoutes.no_wave_of_lossy`).
- **EXIST-READING** (**UNTRACED**; the author's sentence of msg_855 is the **HINT** behind it), `WaveExists`. The wave exists after its trips when the average over the first `N` trips has a nonzero limit, that is when the sum over trips grows in proportion to their number; a sum over trips that stays bounded is the destructive interference by which the wave cannot exist. Its form is AP1's uniform return average, PAP1-10. It is load-bearing: read without the normalizing factor, the attenuated sum is nonzero for every `J` (`tendsto_abelUnnormalized`).
- **TURN-Q** (**UNTRACED**), for the electric space: the electric internal turn is the value-plane turn of equation (2) of the electric pattern document (I-q, "Which turn measures charge?"). It is the turn-choice part of CU-P11 ("the signed action-phase return").
- **TRIP-DOMAIN for an isolated wave** (**UNTRACED**): the closing applies to a wave that makes its own trips. It is CU-P11's "complete" clause. It is not every wave: a mode inside a whole is not one, since the electric documents build thirds inside a returning whole.

### What is derived

**In plain words.** If every trip multiplies the contribution by the same phase factor, the trips either all add in step or cancel; there is no third case. With TRIP-PHASE the factor is `e^{2πiJ/s}`, which is one exactly when `J` is a whole number of units `s`. So, on EXIST-READING, the wave the trips leave exists exactly when `J ∈ sℤ`. This is the author's sentence in mathematics: not a proper standing wave, then constructive and destructive interference, and the wave cannot exist.

**Lean.** Module `.../TripsWholeTurn.lean`.
- `TripRoutes.waveExists_iff`: if each trip multiplies by `u` with `‖u‖ = 1`, the wave exists exactly when `u = 1`.
- `wave_exists_iff_wholeTurn` and `wave_exists_iff_int`: on TRIP-PHASE with `A = 2πJ`, the wave exists exactly when the Granularity's whole-turn test `WholeTurn s J` passes, that is when `J = m s` with `m` an integer.
- `unbounded_iff_wholeTurn`: the dichotomy with no prescription: the sums over the first `N` trips grow without bound exactly when `J ∈ sℤ` (`TripRoutes.partialSum_bounded_iff`). `TripRoutes.abel_of_eachTrip` gives the verdict for the attenuated normalized average.
- `TripRoutes.no_wave_of_lossy`: a trip that loses size leaves no wave, whatever its phase.

**The electric space.**
- `electric_turn_returns`: the value-plane turn returns every mode's displacement and momentum exactly, whatever the circulation. This is the documents' stop, now a theorem.
- `hasDerivAt_rot`, `turnOneForm_eq`, `electric_turn_action`: along the turn the canonical one-form `Θ = ∑_n P_n · dX_n` equals the circulation `J_Q = ∑_n ε(X_n, P_n)` at every angle, so `∮Θ = 2πJ_Q`.
- `electric_whole_turn`: on the premises above, the wave the trips leave exists exactly when `exp(2πiJ_Q/s) = 1`, that is when `J_Q = m s`. **This is CU-P11's form, derived on TRIP-PHASE, for every electric wave that makes its own trips round the value-plane turn.**

**TRIP-PHASE is not implied by the other premises.** `without_tripPhase_every_circulation`: if a trip adds only what the turn returns, every trip multiplies by `1` and the wave exists at every circulation. `tripPhase_not_implied`, in the form of COLLAPSE-1's `fibreData_not_implied`: for one electric mode with `J_Q = 1/2` and `s = 1`, the anchor holds, the turn returns the data exactly, the trips leave a wave, and yet the whole-turn test fails and those routes do not satisfy TRIP-PHASE. Of the premises of `electric_whole_turn`, TRIP-PHASE is the one the documents' derivation of CU-P11 lacked; TURN-Q and TRIP-DOMAIN were already parts of CU-P11.

**The turn is load-bearing.** TRIP-PHASE gives the closing of a stated turn; it does not choose the turn. `electric_cycles_differ` (module `.../TripsCycles.lean`) proves this on I-q's own example, one mode with circular actions `2s/3` and `s/3`: the common oscillator phase reads `s` and passes, the value-plane turn reads `s/3` and fails. TRIP-PHASE on the common phase would pass the third; on the value-plane turn it excludes it.

**Shown.** CU-P11's form on the premises above, for every finite family of electric modes that makes its own trips round the value-plane turn; that TRIP-PHASE is not implied by the anchor and the turn's exact return; that the no-loss part of TRIP-PHASE and EXIST-READING are each load-bearing. **Not yet shown.** TRIP-PHASE itself; ROUTE-TURN; why the electric trips go round the value-plane turn rather than the common phase; which waves make their own trips. **What would settle it:** a derivation from the Geometry of the multiplier of one internal trip (the goal `TripPhase_goal`), and the internal observation map AP1 names for its test T3 ("An internal observation map must resolve circuit or endpoint response, relative phase and admissible patterns"). The external rows bear on TRIP-PHASE's form, not on its internal reach. The fringe spacing of electron, neutron and atom interference (A08, A10, A11) gives a phase per length; the rows on file are abstracts that carry no fringe spacing or momentum, so "phase per length = momentum ÷ ħ" is the standard reading of those experiments (**IMPORT**, comparison only) until the primary spacings and momenta are on file. The enclosed-loop rows (A16, A20) report that a closed loop adds a fixed phase set by what it encloses; they bear on a trip adding a fixed phase per circuit, not on that phase being "action ÷ s".

### The four circle spaces

TRIP-PHASE turns each stated cycle into a closing. The documents of the four circle spaces define several distinct cycles each and select none as the internal turn:

| Space | Cycles (reading of each) | Selection in the documents |
|---|---|---|
| Colour (I-col) | translation through `2π` (`J_C`); through `4π` (`2J_C`); common phase on the two-direction band (`I_C`); full temporal return (`2E_C/ν`) | "These are distinct cycles"; "Neither the real signed fibre on the `θ`-circle nor the action (7) specifies such a physical comparison, its domain of complete packets or `s_C`" |
| Inertia (I-in) | common rotation of all canonical coefficients (`Q = ∑J_j`); evolution for `2π/ν` (`E_*/ν`); translation round the circle (this unit's addition) | "Neither test has been physically selected for inertia" |
| Gravitational coupling (I-gc) | common phase rotation (`Q_G`); common time cycle (`E_G/Ω_1`); the signed internal translation reading, named in I-gc as distinct | "GP2–GP4 give neither that physical comparison for complete GC packets nor its unit or domain" |
| Charge coupling (I-ec) | positive receiver action on the degenerate pair (`I`); the free per-cycle action; translation round the circle (this unit's addition; I-ec names the internal momentum `J_{E,θ}` but not as a cycle to compare) | "The implication that a complete receiver physically carries this comparison, its domain across complete mode families, and a measurement of its unit are precisely what is missing" |

**Lean.** Module `.../TripsCycles.lean`. Each cycle moves the canonical coefficients along `b_j(t) = e^{−iw_j t} b_j`, with rates `w_j`; `orbitOneForm_eq` proves the one-form `−Im ∑ conj(b_j) ḃ_j` is the cycle's reading `∑ w_j|b_j|²` at every `t`, so `cycle_action` gives the action as `T` times the reading. `cycle_wave_exists_iff` is the closing TRIP-PHASE gives on any cycle. For the periodic circles of inertia, gravitational coupling and charge coupling, `circle_common_returns`, `circle_time_returns` and `circle_translation_returns` prove that all three cycles return the wave exactly, and `circle_closings` gives the three closings: `Q ∈ sℤ`, `E/ν ∈ sℤ`, `∑k_j|b_j|² ∈ sℤ`. `inertia_cycles_differ` proves on I-in's own example (`J₁ = s/2`, `J₂ = s/4`) that the common phase fails (`3/4`) while the time return passes (`1`). The colour space is Part C.

**Premises.** ANCHOR-EXT (OBSERVED); ROUTE-TURN, TRIP-PHASE, EXIST-READING and TRIP-DOMAIN for an isolated wave (UNTRACED); each space's Form (IP1–IP4, GP2–GP4, EQP2, CC-P01–CC-P02, all UNTRACED); and in each closing the choice of that cycle as the turn.

**Shown.** The closing on TRIP-PHASE for every cycle the documents name, and that the choice of cycle changes which waves pass. **Stopped at**, for each of the four spaces: **which of its cycles is its internal turn**, its unit `s` and its domain. The documents define the cycles, not the turn. **What would settle it:** a derivation of each space's internal turn from its Geometry (the goals `ColourTurn_goal`, `CircleTurn_goal`); the observation that would bear on it is a resolved action reading on separately tagged complete preparations of that space, with energy and frequency (I-gc: "A measured elementary step would require separately identified complete preparations and a measurement of their action, including both energy and frequency").

## Part C. The colour cycle

**The stop it addresses.** QS-04's leaf `Quarks.Up.Colour.Leaf.complete_packet_closing` (kind R): which colour waves are complete packets, which reading is compared round the comparison cycle, and in which unit `s_C`. The four candidate cycles (QS-04 `gaps.json`, D1): `J_C`; the positive action `I_C` on the two-direction band; the full temporal return, `2E_C/ν`; the spatial translation through `4π`, `2J_C`.

**The colour Form used** (I-col (2) and (7); CC-P01, CC-P02, **UNTRACED**). The marked loop carries a wave that changes sign on one circuit, so its harmonics are `m = b + ½`; in canonical coefficients `b_m`, `I_C = ∑|b_m|²`, `E_C = ∑ν|m||b_m|²`, `J_C = ∑m|b_m|²`. Finite sets of occupied bands, as in QS-04.

**What is derived.** Module `.../TripsColour.lean`.
- **The actions** (`colour_cycle_actions`): the translation through `2π` has action `2πJ_C`; through `4π`, `2π·2J_C`; the common phase, `2πI_C`; the full temporal return through `4π/ν`, `2π·2E_C/ν`. These are I-col's "distinct cycles", now theorems.
- **What each cycle returns.** The translation through `2π` returns the colour wave times `−1`, for every wave (`colour_circuit_returns_neg`, the sign return); the other three return it exactly (`colour_double_circuit_returns`, `colour_common_returns`, `colour_time_returns`).
- **The closings on TRIP-PHASE** (`colour_closings`): the return through `4π` gives `2J_C = ns`; the common phase gives `I_C = ns`; the temporal return gives `2E_C/ν = ns`.
- **A fifth candidate, on TRIP-SIGN.** TRIP-SIGN (**UNTRACED**, this unit's addition, not in the approved proposal) says that when a cycle returns the wave to minus itself, that sign multiplies each trip's contribution; it is AP1's joining phase `ϑ`, which AP1 leaves OPEN. On it, the circuit through `2π` is a trip and gives `J_C = (n + ½)s`. This closing is outside the form `e^{2πi·cycle/s_C} = 1` of QS-04's leaf. It implies the `4π` closing (`circuit_closing_imp_double`) and excludes every wave with `J_C = 0` (`circuit_closing_excludes_zero`). TRIP-SIGN would make two further half-cycles candidates as well, since they too return the wave times `−1`: the half temporal return through `2π/ν` and the common phase through `π`. They are not formalized here.
- **`J_C` and `2J_C` are one closing up to the unit** (`same_lattice_up_to_unit`). III-14's candidate, `exp(2πiJ_C/s) = 1`, is the `4π` closing in the unit `2s`. While `s_C` is not calibrated, the definitions do not distinguish the two.
- **Which waves separate which candidates**, with `s = 1`:
  - on the lowest band in one direction, `I_C = 2J_C` and `2E_C/ν = I_C` (`lowest_band_readings`), so such waves cannot tell the `4π` return, the common phase and the temporal return apart;
  - a lowest line of action `2` separates the circuit with its sign from the other three (`lowest_line_closings`: the circuit fails, the others pass);
  - the lowest band with both directions at action `1/4` each separates the `4π` return from the common phase and the temporal return (`quarter_pair_closings`: only the `4π` return passes);
  - one line on the band `m = 3/2` with action `1/3` separates the common phase from the temporal return (`overtone_closings`: the common phase fails, the other three pass);
  - so the `4π` return and the common phase part only when both directions are occupied, and the common phase and the temporal return part only when a band with `|m| ≥ 3/2` is occupied. The occupied neutral pair at action `1/2` each separates only the circuit with its sign from the rest (`neutral_pair_closings`).

**Stopped at: the colour internal turn.** TRIP-PHASE gives the closing of a stated turn. The colour documents define the four cycles and do not define which one is the internal turn round which the colour wave's trips go. So the colour definitions do not decide which candidate is the action of one trip. What they decide is that, while `s_C` is free, the four candidates of the sources are three closings (`J_C` and `2J_C` coincide), with the circuit-with-sign closing as a fifth candidate on TRIP-SIGN, and which waves would tell them apart. **What is not yet understood:** which cycle of the colour Geometry the colour wave's trips go round; whether a cycle that returns the wave to minus itself is one trip; and the unit `s_C`. **What would settle it:** a derivation of the colour internal turn from the colour Geometry (the goal `ColourTurn_goal`), with `s_C` calibrated independently; the observation that would bear on it is QS-04's D4, "a colour-sensitive reading on tagged wholes and antiwholes", on wholes whose colour waves are of the separating kinds above.

## Part D. FIBRE-DATA

**The author's setup** (msg_714, msg_721, **HINT**), stated before this calculation: "A record isn't anything. It's just an observation that collapses the wave function" / "Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension".

**The Collapse inputs (I-03).** This part constructs no Collapse and tests none; it uses COLLAPSE-1's outcome form. The two claims of I-03, as I-col's Collapse section quotes them:
- **I03-TIME** (OPL-0005 and the time clause of OPL-0006). Domain: the complete point-laboratory update of the wave, top, oscillator and pointer in CE's worked preparation. End state: **conditionally constructed on [COL-P08–P16, GT C-LIFT, C-DOMAIN, the CE worked preparation]**; necessity of one `T_*` for the entire correlated configuration **stopped at [equation (T) admits balanced intermediate physical-store readings and assigns no time to changes invisible to those readings]**.
- **I03-SPACE** (OPL-0006 and OPL-0007). Domain: the seven separately typed interfaces and the shared permitted outcome. End state: **conditionally constructed on [GEO-E06, LT-P04–P09, FC57, COL-P17]**; the sector-initiated interface **conditionally constructed on [FC57, COL-P14, COL-P17, DY §9]**; necessity from conservation **stopped at [equation (S) fixes a set of equal-total endpoints and does not supply the sector-initiated support or any component event map]**.

The copy of I-03 in the appendices folder still carries the line "That agreement is pending"; I-col cites the claims as agreed. This page takes the end states as I-col quotes them. Part D's stop sits exactly where I03-SPACE stops: on what a map on one internal space acts on when that space's wave is correlated with another particle's.

**How TRIP-PHASE enters.** Through the definitions `SurvivesOwnTrips`, `SurvivesPartTrips` and `SurvivesJointTrips` (module `.../TripsFibreData.lean`): one trip of a wave `x` multiplies it by `e^{2πiQ/s}` with `Q = ∑|x_i|²` (GT eq. (1)), the reading of the turn of GT's whole-turn test as COLLAPSE-1's `WholeTurn` uses it. That turn choice (GT's C-LIFT and C-DOMAIN, **UNTRACED**) is a premise of every Part D result that uses these definitions.

### What is derived (mathematics on JOINT and TAGS)

- **No cross term between the trips of different parts.** `occ_tripAveragedParts`: with the photon's outcomes at zero pairing, whatever multiplier each part's trips carry, the observed fibre's data of the trip-averaged outcome is `∑_λ |avg_λ|² b_λ b_λ†`. Which multiplier each part's trips carry is not derived.
- **COLLAPSE-1's two stops are one.** `fibreData_of_wholesAreParts`: WHOLES-ARE-PARTS gives FIBRE-DATA.
- **What FIBRE-DATA lacks for WHOLES-ARE-PARTS is the orthogonality of its admitted wholes.** `wholesAreParts_of_fibreDataOrth` and `fibreDataOrth_of_wholesAreParts`: with zero-pairing tags and orthogonal parts, the observed data is made of mutually orthogonal admitted complete waves (`FibreDataOrth`) exactly when every part is whole (`fibreDataOrth_iff_wholesAreParts`). COLLAPSE-1's two-unit counterexample used admitted wholes that are not orthogonal, `(½, √3/2)` and `(½, −√3/2)` with pairing `−½`; with orthogonal ones it cannot occur (`two_units_counterexample_not_orth`).
- **The orthogonal form in the words of trips.** `orthTrips_iff_fibreDataOrth`: `FibreDataOrth` holds exactly when the observed data is made of orthogonal nonzero waves each of which survives its own trips under TRIP-PHASE (`OrthTrips`; `survivesOwnTrips_iff` is Part B on one wave).

### The test, and where it stops

The task asked whether each separated part carries its own sum over trips, so that its action is whole. The derived part is the first half: the trips of different parts never add across parts in what the observed fibre reads. The second half needs the phase each part's trips carry, and TRIP-PHASE, stated for one wave, does not say which wave makes the trips when the observed wave is correlated with the photon. Two readings each apply TRIP-PHASE to their own wave:

- **ORTH-TRIPS** (`OrthTrips`, and on the parts themselves `SurvivesPartTrips`; R): the orthogonal waves of the observed space's own data make the trips, each with its own action. With zero-pairing tags and orthogonal parts it is equivalent to WHOLES-ARE-PARTS (`survivesPartTrips_iff_wholesAreParts`, `orthTrips_iff_fibreDataOrth` with `fibreDataOrth_iff_wholesAreParts`): it is WHOLES-ARE-PARTS restated as a statement about trips. On it:
  - one unit lands whole in one part (`orthTrips_one_unit_placement`);
  - `N` units are one of Part 2's `C(N + k − 1, k − 1)` placements, for every `N` (`orthTrips_placements`);
  - without the photon the unchanged wave satisfies ORTH-TRIPS at every split of a whole total, so the shares stay free (`without_observation_orthTrips`); with it, one unit satisfies ORTH-TRIPS exactly at the placements (`observation_orthTrips_iff_placement`).
- **JOINT-TRIPS** (`SurvivesJointTrips`; R): the joint wave makes its trips as one wave, with the joint action. On it FIBRE-DATA does not follow: at CE's worked shares `3/4, 1/4` of one unit the joint wave survives its trips, and FIBRE-DATA, WHOLES-ARE-PARTS and ORTH-TRIPS all fail (`jointTrips_not_fibreData`).

The two readings agree on every one-part wave (`trip_readings_agree_one_part`) and part on CE's shares with the photon present (`tripDomain_not_implied`).

**Result.** Part D is **STOPPED AT TRIP-DOMAIN** (**R**, missing relationship): which waves make the trips of an internal space when its wave is correlated with another particle's. On JOINT, TAGS and PARTS it is WHOLES-ARE-PARTS in the words of trips, so nothing of COLLAPSE-1's stop is derived. What the trips add: COLLAPSE-1's two stops become one; the gap between them is exactly the orthogonality of the admitted wholes; and the missing piece is the same question as CU-P11's "complete" clause in Part B, which waves make their own trips, asked for a correlated configuration. **What is not yet understood:** how the trips of one internal space act on a configuration correlated with another particle, the same open question as I03-SPACE's component map. **What would settle it:** a derivation of the trip relation on a correlated configuration from the three objects (the goal `TripDomain_goal`, which on zero-pairing tags and orthogonal parts is COLLAPSE-1's `WholesAreParts_goal`). Or the observations the collapse documents already name for C-END: a single-trial resolution of both terminal actions compared against a prepared reference phase; the recombination of two components with controlled relative phase followed by a resolved terminal transfer in a separately prepared analyser; and, for two or more units, a resolved count of whole units per part through a distinguishing photon. There JOINT-TRIPS allows fractional parts and ORTH-TRIPS does not.

## Premise table

| ID | Lean | Statement | Label | Source | Used by |
|---|---|---|---|---|---|
| ANCHOR-EXT | `TripRoutes` (the sum) | routes that an experiment opens add, each with a size and a phase | OBSERVED, provisional (quotation level); AP1 labels its summing law PAP1-1 "import, observed" | AP1 OQ1–OQ4; rows A08, A10–A14, A16, A20; the author's anchor (msg_75, HINT) | B, C, D |
| ROUTE-TURN | `TripRoutes` (`amp`, `isOpen`) | a wave's trips round its internal turn are routes, every trip number open | UNTRACED | the proposal of msg_857; not AP1's PAP1-2 | B, C, D |
| TRIP-PHASE | `TripPhase`, `TripPhaseReturn` | one trip multiplies by `e^{iA/s}`, `A` the action of one trip; the same every trip; no loss | UNTRACED | PAP1-8 in action form; the proposal | B, C, D |
| EXIST-READING | `WaveExists`, `SurvivesOwnTrips` | the wave exists when its average over trips has a nonzero limit; a bounded sum over trips is the destructive interference by which it cannot exist | UNTRACED; HINT behind it (msg_855); form PAP1-10 | AP1; the author's sentence | B, C, D |
| TRIP-SIGN | `TripPhaseReturn` with `σ = −1` | a cycle's return of the wave to minus itself multiplies each trip | UNTRACED, this unit's addition (AP1's joining phase, OPEN in AP1) | AP1 RAP1-3 | C, the fifth candidate only |
| TURN-Q | the value-plane turn `rot` in `electric_whole_turn` | the electric internal turn is the value-plane turn | UNTRACED (the turn-choice part of CU-P11) | electric pattern document, equation (2); I-q | B, electric |
| TRIP-DOMAIN, isolated | the hypothesis that `R` is the wave's own trip routes | the closing applies to a wave that makes its own trips | UNTRACED (CU-P11's "complete" clause) | CU-P11 | B, C |
| TRIP-DOMAIN, correlated | `TripDomain_goal`; readings `OrthTrips`/`SurvivesPartTrips` (ORTH-TRIPS) and `SurvivesJointTrips` (JOINT-TRIPS) | which waves make the trips when the wave is correlated with the photon | R, missing relationship | this unit; I03-SPACE's open gap | D |
| GT-TURN | `action`, `WholeTurn` inside the Part D definitions | Part D's trips are GT's turn with `Q = ∑|x_i|²` | GT eq. (1) DERIVED on spin A1–A3 (UNTRACED); its application C-LIFT, C-DOMAIN UNTRACED | GT, via COLLAPSE-1 | D |
| electric Form | `circulation`, `turnOneForm` | `J_Q = ∑ε(X_n, P_n)` on modal Cauchy data | DERIVED in the electric documents on electric P1–P6 (UNTRACED) | electric pattern document | B, electric |
| circle Forms | `orbit`, `reading` | canonical coefficients; `Q = ∑|b_j|²`, `E = ∑ω_j|b_j|²` | DERIVED in their documents on IP1–IP4, GP2–GP4, EQP2 (UNTRACED) | I-in, I-gc, I-ec | B |
| CC-P01, CC-P02 | `band`, `colourJ`, `colourI`, `colourE` | the marked loop with sign return; I-col (7) | UNTRACED; I-col (7) DERIVED on them | I-col | C |
| JOINT, TAGS, PARTS, Q-KEPT | `joint`, `TagsOrthonormal`, `PartsOrthogonal`, `htot` | COLLAPSE-1's joint wave, zero-pairing tags, orthogonal parts, kept total | UNTRACED (PARTS DERIVED for eigenchannels) | COLLAPSE-1 | D |
| PAP1-9 | none | AP1's circuit multiplier `e^{ikL}` | IMPORT | AP1 | not used; comparison only |
| The author's words | none | msg_854, msg_855, msg_857, msg_71, msg_75, msg_714, msg_721 | HINT | as quoted above | setups only |

## Law list

Every law below is a red flag under the author's rule 7. None passes here as derived from Geometry, Granularity or Collapse; each goes to the author for review.

| Law | Disposition | Results resting on it |
|---|---|---|
| TRIP-PHASE | UNTRACED, new; its phase part proved not implied by the other premises (`tripPhase_not_implied`); its no-loss part load-bearing (`TripRoutes.no_wave_of_lossy`) | every `PROVED ON TRIP-PHASE` result of Parts B to D |
| ROUTE-TURN | UNTRACED, new (the anchor's internal clause) | Parts B to D |
| EXIST-READING | UNTRACED, new as a premise; its form PAP1-10 is already on file; load-bearing (`tendsto_abelUnnormalized`) | every "the wave exists" result |
| PAP1-1, the sum of routes | "import, observed" in AP1, already on file | Parts B to D |
| TRIP-SIGN | UNTRACED, new (AP1's joining phase, OPEN in AP1) | the circuit-with-sign closing of `colour_closings` only |
| TURN-Q; TRIP-DOMAIN for an isolated wave | UNTRACED, the two parts of CU-P11 other than TRIP-PHASE | `electric_whole_turn`, the circle-space and colour closings |
| TRIP-DOMAIN for a correlated wave (ORTH-TRIPS, JOINT-TRIPS) | the missing relationship, new | Part D's counts |
| GT-TURN (C-LIFT, C-DOMAIN) | UNTRACED, already on file | Part D |
| CC-P01, CC-P02; IP1–IP4; GP2–GP4; EQP2; electric P1–P6 | UNTRACED, already on file | Part C; the circle-space and electric closings |
| JOINT, TAGS, TAG-KEPT, Q-KEPT | UNTRACED, from COLLAPSE-1 | Part D |

**Imports a result rests on:** none, beyond AP1's own label "import, observed" on the summing law PAP1-1, which ANCHOR-EXT carries. The textbook path integral, the Bohr–Sommerfeld condition, the quantum phase `e^{iS/ħ}`, the Maslov phase, PAP1-9, the measurement postulate and electric P5 are used by no theorem.

**A labelling decision for the author.** The task said to state the anchor as OBSERVED, both clauses. This page states the external clause as OBSERVED and the internal clause, that a wave's trips round its internal turn are routes, as UNTRACED (ROUTE-TURN): the observations on file are external routes, and AP1 says they carry no internal path. This follows rule 7's labels; it narrows nothing that a theorem proves.

## Where a formal statement differs from its source

- TRIP-PHASE is stated as "one trip multiplies the contribution by `e^{iA/s}`, `A` the action of one trip". The task's words, "where `J` is the action of one turn", are read so that a turn generated by `J` through `2π` has action `2πJ` and phase `2πJ/s`, which is CU-P11's form; the `2π` is the geometry of the turn (`electric_turn_action`).
- "Every trip number is an open route" is read as: every contribution `amp n` is nonzero. Trips are counted in one sense, `n ≥ 0`.
- "The wave exists" is read as EXIST-READING, the nonzero limit of the uniform average over trips; the dichotomy is also proved with no average and with the attenuated normalized average.
- The electric modes are finite families (`Fin M`); the documents' waves are convergent modal sums in the energy norm.
- The circle spaces' cycles are formalized on canonical coefficients; their sources state them on real quadratures, related by the documents' change of variables (the exact differential `d(xP)/2`, which integrates to zero round a closed cycle).
- The colour waves are finite sets of bands, as in QS-04; I-col's domain is the full finite-energy one.
- There is no time in this formalization: a trip is one cycle at one clock reading, and nothing here bears on the time of a Collapse.

## The comparison premises this touches

**Standard quantum mechanics** (**IMPORT**, comparison only). The textbook phase `e^{iS/ħ}`, the path integral, the semiclassical sum over windings with its Maslov phase, and the Bohr–Sommerfeld condition `∮p dq = nh` are not premises here. The mechanism agrees in form: the textbook semiclassical route also sums `e^{iS/ħ}` over windings and obtains whole-action conditions from the interference, and its Maslov phase has the form of TRIP-SIGN's `σ`. Where they part, exactly: (a) here the phase of a trip is set by the action of a turn of the wave's own data, `∮Θ = 2πJ` with `J = ∑ε(X_n, P_n)` quadratic in the wave's amplitudes, so the closing is a condition on how much wave there is; the textbook phase is the classical action of a path of a point, independent of any wave amplitude; (b) here the turn is load-bearing and is not chosen by the premises (`electric_cycles_differ`, `inertia_cycles_differ`, the colour candidates); (c) here which waves make their own trips is the open question TRIP-DOMAIN, whereas the textbook rule is applied to every bound orbit. The observation that would bear on (a) is a resolved action of a complete internal preparation at two amplitudes of the same mode.

**General relativity** (**IMPORT**, comparison only). None of TRIP-1's closings involves a metric, a proper time, a light speed or a horizon: each is a loop integral over the turn angle at one clock reading (`electric_turn_action`, `cycle_action`), so each is the same at every clock registration. TRIP-1 therefore neither uses nor tests a premise of general relativity, and it leaves the step now under attack, the merging of the frames' values into one event horizon, untouched. The one premise of general relativity in reach is that the phase a body accumulates is set by its proper time along its worldline; TRIP-1's internal trip phase is set by the action of a turn instead, and no closing here depends on how the two relate. General relativity takes its source `T_μν` as given, with no whole-unit condition on any internal reading; the closings here are conditions of that kind, which its premises neither give nor exclude.

**Obligations that we are not required to follow** (none is used by any theorem, and none is proved here to follow from the conservation laws): that the phase of a route must be its classical action over ħ along a path in spacetime; that every component of a complete wave must itself close (I-q's third example shows it need not); that an internal turn must be a path in `M^{3,1}`; that a trip's phase must be counted on a body's proper time.

## Appendix D. Open gaps and what is required to close each

| Gap | Why it matters | Current status | What is required to close it |
|---|---|---|---|
| **D1. TRIP-PHASE** (Part B; UNTRACED), its three parts: the phase "action ÷ s", the same factor every trip, no loss | Every closing of Parts B to D rests on it; the no-loss part is load-bearing (`TripRoutes.no_wave_of_lossy`) | Derived on it; its phase part proved not implied by the anchor and the turn's exact return | The multiplier of one internal trip, size and phase, derived from the Geometry in the space's own variables (`TripPhase_goal`); an internal observation map resolving circuit response and relative phase (AP1 T3) |
| **D2. ROUTE-TURN** (UNTRACED) | The trips are internal routes; the rows on file are external | Taken as the anchor's internal clause | The same internal observation map; for the external form, the primary fringe spacings with independently measured momenta (A08, A10, A11; not on file) |
| **D3. EXIST-READING** (UNTRACED) | Reading a bounded sum over trips as "cannot exist" is what turns the dichotomy into a selection (`tendsto_abelUnnormalized`) | The author's sentence of msg_855 is the HINT behind it | A derivation, from the three objects, of what a sum over trips leaves as a wave; an observation distinguishing a bounded remnant from no wave |
| **D4. The electric turn** (TURN-Q) | The cycle decides which waves pass (`electric_cycles_differ`) | The electric documents' value-plane turn | A derivation of why the electric trips go round the value-plane turn and not the common oscillator phase; I-q's observation: "Independently resolve signed action on complete packets, including both circulation senses" |
| **D5. The colour internal turn** (Part C) | Decides the colour admission of separated lines and the trial count as a baryon reading (QS-04 D1) | Three closings remain while `s_C` is free, a fifth on TRIP-SIGN; explicit waves separate every pair | The colour internal turn derived from the colour Geometry (`ColourTurn_goal`); `s_C` calibrated independently; a colour-sensitive reading on tagged wholes of the separating kinds |
| **D6. TRIP-SIGN** (UNTRACED) | Decides whether a cycle that returns the wave to minus itself is a trip | Used only for the fifth colour candidate | A derivation of how a sign return enters a trip's contribution (AP1's joining phase `ϑ`) |
| **D7. The internal turns of inertia, gravitational coupling and charge coupling** (Part B) | Decides the complete-packet action floor and MS A1 on each space | Every named cycle's closing proved; the choice is load-bearing (`inertia_cycles_differ`) | Each space's internal turn derived from its Geometry (`CircleTurn_goal`); resolved actions, with energy and frequency, of separately identified complete preparations |
| **D8. TRIP-DOMAIN** (Parts B and D, R for the correlated case) | Decides CU-P11's "complete" clause and, for a correlated wave, WHOLES-ARE-PARTS and so C-END's counts | ORTH-TRIPS is WHOLES-ARE-PARTS restated; on it the counts follow for every `N`; on JOINT-TRIPS they do not | The trip relation on a correlated configuration derived from the three objects (`TripDomain_goal`); the C-END observations named in Part D |
| **D9. The unit `s` of each space** | The closing's lattice is in that unit | Electric `s_*` fixed in the electric pattern document from the oil drops and the stopping slope, a reduction that rests on Stokes drag with slip correction (IMPORT) and the primitive-step identification (UNTRACED); the other spaces not calibrated | An independent measurement of each space's step on identified complete preparations |

## The review

One independent Claude review under the Iron Man protocol (its file: `reports/quarks/TRIP-1/review.json`) found no blocking point, 11 major and 9 minor points. The consolidated round of edits made on this page and in the Lean docstrings: the anchor split into ANCHOR-EXT and ROUTE-TURN; EXIST-READING named as a premise and shown load-bearing (`tendsto_abelUnnormalized`); TRIP-PHASE's three parts stated, PAP1-9 cited, and the no-loss part shown load-bearing (`TripRoutes.no_wave_of_lossy`); TRIP-SIGN given its own label and the circuit-with-sign closing called a fifth candidate; TURN-Q and TRIP-DOMAIN named in every Part B line; Part D's turn choice (GT-TURN) named; Part D restated so that ORTH-TRIPS is shown as WHOLES-ARE-PARTS restated and the "carries its own sum over trips" result as what it is, no cross term; the claim that the neutral pair separates the colour candidates corrected, with three new theorems giving waves that separate each pair; the comparison with standard quantum mechanics and with general relativity restated as exact agreements and divergences; the PAP1-2 pointer in Part C removed, since PAP1-2 is not the premise that carries the trips; the Lean names that used "shape" and "weights" renamed.

## Counts

- **120 theorems** declared and certified, in five modules (TripsMath 26, TripsWholeTurn 26, TripsCycles 17, TripsColour 27, TripsFibreData 24).
- **50 definitions** (with one structure) in the certified modules.
- **4 goals** stated and not proved, in `CollapseFromObservation/TripsTargets.lean` (not certified): `TripPhase_goal`, `TripDomain_goal`, `ColourTurn_goal`, `CircleTurn_goal`.
- **Axioms.** Every theorem rests only on `propext`, `Classical.choice` and `Quot.sound` (120 lines in the scan, one per theorem). No Trips file contains `sorry`, `admit`, an `axiom` declaration or `native_decide`. COLLAPSE-1's modules are unchanged; the root module imports the six Trips modules.

## What Lean checks and what it does not

**Lean checks** every step of every proof from the hypotheses written in its statement, so no premise can hide inside a proof: a theorem's premises are exactly its hypotheses and the definitions it names. It checks that the library builds and which axioms each theorem rests on.

**Lean does not check** that a definition says what its source says: that `TripRoutes` is what the interference observations carry, that `TripPhase` is a fair action form of AP1's clock, that `rot` is the electric documents' turn, that the colour and circle coefficients are the documents' canonical coefficients, or that `OrthTrips` and `SurvivesJointTrips` are the two readings of the open question. It does not check the labels, the physical identifications, that an observation holds, or that a goal in `TripsTargets` is true. Those need a reader comparing the definitions with the sources.

## Files

- `collapse/collapse-from-observation/CollapseFromObservation/TripsMath.lean`: Part A.
- `.../TripsWholeTurn.lean`: Part B, the anchor, TRIP-PHASE, the electric turn, TRIP-PHASE not implied.
- `.../TripsCycles.lean`: Part B, the cycles of the circle spaces and the electric turn choice.
- `.../TripsColour.lean`: Part C.
- `.../TripsFibreData.lean`: Part D.
- `.../TripsTargets.lean`: the goals (not certified).
- `reports/quarks/TRIP-1/TripsAxioms.lean`: the axiom scan, one `#print axioms` line per theorem; its output `axioms.txt`; the review `review.json`.

Build from the package root with `lake build CollapseFromObservation`; run the scan with `lake env lean reports/quarks/TRIP-1/TripsAxioms.lean`.

## Check it yourself

Ask an AI agent: "Build the Lean library `CollapseFromObservation` with `lake build CollapseFromObservation`, confirm that no file `collapse/collapse-from-observation/CollapseFromObservation/Trips*.lean` contains `sorry`, `admit`, an `axiom` declaration or `native_decide`, run `lake env lean reports/quarks/TRIP-1/TripsAxioms.lean` and confirm that only `propext`, `Classical.choice` and `Quot.sound` appear, and then read each definition and each theorem's hypotheses against the premise table of `WHOLE_TURN.md` and tell me where a statement says more or less than its source."

