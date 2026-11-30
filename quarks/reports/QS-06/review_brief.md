# QS-06 independent review brief (Iron Man protocol, one Claude reviewer)

You are the one independent Claude reviewer of unit QS-06 of the quark construction sequence: the spin wave of the
prepared whole in the up construction, in Lean (`Quarks.Up.Spin`), against the frozen targets
`Quarks.Up.Targets.Spin`. Codex produced the unit (the author, msg_858: "Feel free to ask Codex to do the proofs.");
a Claude integrator carried it into the real project and ran the checks. You review; you do not produce. Do not
edit any Lean file, any frozen file, `lakefile.toml`, or any file outside
`quarks\reports\QS-06\`. Write files with the Write tool only (never through a shell
heredoc, sed or echo). Contact no outside service. Python (standard library, `python -I -B`) is available for your own
recomputations; put your scripts in `quarks\reports\QS-06\review_work\`. Lean is
`<elan>\bin\lake.exe` (run `lake env lean <file>` from `.`) if you want
to check a statement yourself; put any scratch Lean file in `review_work\` and never in a library folder. Never run
`lake update`, `lake clean` or `lake exe cache`.

## Read first: the rules, the protocol, the setup, the card

`reports\quarks\dispatch\QS-06_codex_message.md`, from the line
`=== The unit's prompt ===` (line 37) to the end, is the unit's whole prompt exactly as the producer received it. Its
first 36 lines are the producer's working instructions for Codex and do not apply to you. The prompt holds, word for
word: the author's later hints for this sequence (msg_855, 856, 860, 864, 865), the author's words (msg_847, 849,
851), his decisions (msg_853), the setup of the appendix III-up in his words, rules 7 to 10 and the standing notes
(ignore paper 1; statements known to be false), the premise rule, the list of unfounded objections and the answers to
them, the words, sources and evidence rules (no "mass", no "field" holding energy, "fix" never "fit", "constants"
never "parameters"), the Iron Man protocol (items 1-4, G.1, G.2, and the reviewer orientation items 1, 5 and 6), the
"Obligations that we are not required to follow", the plan's common instructions (sections 3, 6, 7 and 8), the unit's
card (row 06), the resolved bindings with their hashes, and the evidence digest ("none"). Read the whole prompt before
reviewing.

Your job under rule 8 is the same as every reviewer's: for every result, find the premise of general relativity it
touches, state it, and try to show it false or unproven by math or a raw observation; agreement with general
relativity is never a result. Under rule 9 you may not water down any result, and under rule 10 you never propose a
rule of physics: where a derivation stops, say what is not yet understood. Apply the obligation test to every demand
you consider placing on the unit: a demand counts only if it is proved to follow from the conservation laws;
otherwise report it for the list of obligations we are not required to follow and do not apply it.

The card (row 06) asks the unit to "Prove, at the appendix's strength, that the whole has one coefficient pair and
so no separate up spin reading", and says: "There is no separate up spin reading. This is a result that the appendix
derives, not a stop".

## What QS-06 produced (review these)

Under `quarks\`:

- `Quarks\Up\Spin.lean`, the module (header docstring, 3 definitions `lowestProfile`, `linearPart`, `equatorPhase`,
  27 `Lemma.*` theorems, 7 closures `Closed.*`; no R leaves, no splits);
- `reports\QS-06\receipt.json` (the producer's receipt), `register.json`, `laws.json` (premise table and law list),
  `gaps.json` (Appendix D entries D1-D3), `numeric_check.py` and `numeric.json`, `deps.json` (the elaborated
  declaration reading, 1678 declarations of 18 modules), `Axioms.lean` and `axioms.txt` (241 `#print axioms` lines,
  34 for the unit), `build.log` (the integrator's run in the real project, freeze edition 6), and
  `guard_prereview.json` (the guard audit with `--kernel` before the review; it may still be running when you
  start, so read it last).
- The producer's own copies, as Codex delivered them, are in
  `reports\quarks\codex_out\QS-06\` (identical bytes for the module and the
  handwritten reports); Codex's reply is
  `<working folder>\PHYSICS_SPRINT_ONE_v0.1\wp39_second_paper\codex_engine\exchanges\qqs06\01\reply.md`.

## The frozen inputs (do not change them)

- `Quarks\Up\Targets\Spin.lean` (the seven frozen targets: `doublet_goal`, `coherent_shares_goal`, `turn_goal`,
  `complete_packet_goal`, `scalar_store_goal`, `degree_three_goal`, `measured_parity_goal`) and
  `reports\claims.json` (the QS-06 claims III-09-SP, III-22-SP, SP-TURN, III-14-SP, III-20-SCALAR, III-19-SP,
  UP-T04, with their `h_heads`, `conditions` and `stop`);
- `Quarks\Core\Types.lean` (namespace `Spin`: `Doublet`, `action`, `Sx`, `Sy`, `Sz`, `scale`, `turn`, `freq`,
  `portShare`), `Quarks\Core\Premises.lean` (the atoms `SP_A1`, `SP_A2`, `SP_A3`, `SP_M1`, `C_LIFT`, `C_DOMAIN`,
  `SP_CAL`, `BNC_E01_class`) and `Quarks\Core\Evidence.lean` (`Row.measuredTwiceSpin`, `Row.rosterB`);
- `reports\contract.json` (units.QS-06: codes SP and TAB, TAB only for the whole-spin tests; the reuse list),
  `reports\observations.json` (rows SPIN-H01a, H01b, H15a, H15b, H15c and ROSTER-*-CLS), `tools\guard_quarks.py`.

## The sources (read the passages named; the files are large)

- `<working folder>\PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\appendices\III-up.md`
  (sha256 2167c656...): the setup (lines 9-53); III-21 (lines 55-149: the spin-parity row near line 117 and UP-T04
  near line 132); III-09 (lines 178-300: the table of seven waves, the spin row near line 204, the end state near
  line 298); III-14 (lines 512-556: the spin row near line 521, "Transformation of the units" near line 524);
  III-15 (lines 557-601, the UP-N2 use, for the domain only); the program's block 8 (lines 990-1016); III-19
  (lines 1348-1383: "On the spin space" and "A proposed anchor use"); III-20 (lines 1384-1418: "The parent has no
  spin packet"); III-22 (lines 1419-1483: the readout table, the reversal and the spin factor, the decisive
  distinction); III-33 (lines 1520-1541); Appendix C (lines 1542-1566, "Additive quark spins"); Appendix D
  (lines 1567-1588, D11); the premise and law tables of sections 3 and 4 (lines 1620-1670) and section 5 (UP-N2,
  near line 1696).
- `...\appendices\I-sp.md`: G1 (the Geometry, the sectors, the doublet and the readings), G-turn (the turn and its
  lift), the Granularity section with GT, C-LIFT and C-DOMAIN, the scalar branch (S320), the witness passages
  S299-S315, section 3 (A1-A3, M1, CAL).
- `...\appendices\III-hadrons.md`: "Magnitude as well as spin sign" and the measured-whole rows (the measured-whole
  subset only).
- `<local folder>\Claude Code Handoff docs\Internal_dimension_to_particles\publish_v1\III-patterns_manuscript.md`,
  section 2.4 (Spin).

## The reused upstream (inspect each declaration individually against its source)

- `Patterns\Analysis\Spin.lean`: `spin_highest_norm`, `highestMonomial`,
  `hopfIntegral`, `complete_action_return`, `doublet_fringe`, `doublet_fringe_values`, `bounded_scalar_velocity`.
- `Patterns\Analysis\Spectra.lean`: `const_of_deriv_zero_on`.
- `Pilot\MA\Closures.lean`: `Pilot.Closed.spin_axis_witness_goal_closed`, with its
  goal in `Patterns\Analysis\Targets.lean` (`spin_axis_witness_goal`).
- `Pilot\R\SpinChart.lean` and `Pilot\R\SpinScalar.lean`: `Pilot.Closed.S_CHART_curv`,
  `Pilot.Closed.S_CHART_scalar`, `Pilot.R.SS.lapHopf`, `Qsp`, `Esp`, `Saxis`.
- `Pilot\MF\Splits.lean`: `Pilot.Split.projective_phase_lift_goal_split`, the leaves
  `Pilot.Leaf.ppl_integrality`, `ppl_tensor_power` and the physical leaf `ppl_C_LIFT_C_DOMAIN`, with the goal
  `projective_phase_lift_goal` in `Patterns\Finite\Targets.lean`.

The pilot's closures are provisional (`reports\pilot\PILOT_BRIEF.md`); the independent
audit LEAN-3 read `Patterns/` only, the MF report marks its closures provisional, and the 43 repaired `Pilot.R`
statements await their next independent audit. A reused pilot result is carried at that status.

## What to do, in this order (plan section 7, "Build and review tests", item 4)

1. Audit the premise table and the law list first (`laws.json`, the module header and the docstrings): is each
   label right (DERIVED, OBSERVED, EXPLANATION, HINT, IMPORT, UNTRACED)? Is any law missing? Does any claim lean on
   an unreviewed law or an IMPORT without saying so? Are the obligation decisions right? Is the source statement,
   domain and end state of each claim faithful to III-up, I-sp and the manuscript? Is the author's setup stated in
   his words and unchanged? Check every premise atom the unit names against its source passage and against its
   Lean statement in `Premises.lean`.
2. Check every closure: it concludes its frozen target by name; no hypothesis, no vacuous or self-assuming
   statement; the frozen statement is true as stated. Check every Lemma statement against its source passage: is any
   narrower or weaker than the source derives (rule 9), any stronger than its proof supports, any hiding a premise?
   In particular, judge whether `Lemma.one_coefficient_pair`, `Lemma.no_separate_up_spin` and
   `Lemma.positive_subdivisions` together prove, at the appendix's strength, that the whole has one coefficient pair
   and so no separate up spin reading, as the card asks; say exactly what each one proves and what it does not.
3. Recompute the decisive physics independently, by your own routes (not by rerunning the unit's script alone): the
   prepared doublet's readings (Q_s = s_S, S = (0, 0, s_S/2), E_s = sqrt(3) Omega_S s_S), the action and energy of
   the axial wave by direct integration on the round unit three-sphere (normalization 1, squared gradient 3), the
   coherent thirds (1/3 of the action and of the spin, cross terms 2/3), the three cancelling phases, the 2 pi and
   4 pi turns and the port shares 1, 0, 1, the complete-packet return test (Q = n s_S; s_S/3 and s_S/2 fail; s_S and
   2 s_S pass), the scalar branch (bounded, rotation-invariant, zero velocity, zero spin, action and spin-store
   energy), the degree-three spectrum (omega_3 - omega_1 = (sqrt 15 - sqrt 3) Omega_S, ratio sqrt 5), and the five
   measured-whole rows against their sectors and (-1)^{2j} = (-1)^B. Report each recomputation with its route and
   result.
4. Compare the stop (UP-T04's Delta++ magnitude, gaps.json D1) and the conditional statuses (D2, D3) with III-up
   III-19, III-21, III-33 and Appendix D: is each the exact missing piece, in the model's variables? Is anything
   stopped that the sources derive, or derived that the sources stop?
5. Review `gaps.json`, `numeric.json` (route independence, tolerances, and whether each check could fail), the
   receipt's statuses and counts, and the guard output.
6. Rule 8: for each result, the premise of general relativity it touches (or none), and whether the module states
   the contact correctly (comparison only, the burden on the premise, the deciding observation).

## Your output

Write `quarks\reports\QS-06\review.json` with: `reviewer` (one independent Claude agent,
Iron Man protocol), `verdict` (READY or NOT READY, with one sentence), `premise_audit`, `closure_audit` (one entry per
claim), `pilot_inspection` (one entry per reused declaration: faithful or not, and why), `recomputations` (each with
route, value, target, pass), `stops_audit`, `gr_contact`, `watering_down_check`, `obligations_reported` (any demand you
considered and did not apply, with its origin), and `findings`: a list of objects with `id` (R1, R2, ...), `severity`
(blocking, major or minor), `where` (file and declaration or line), `finding`, `recommendation`. A finding must be
concrete and checkable. Do not invent outside counterarguments or extra burdens that are not backed by the math in
front of you (Iron Man protocol, item 3; G.2). Write the file in parts as you go if it is long. Then end your run with
a short report of the verdict and the counts of findings by severity, and the approximate number of tokens you used.
