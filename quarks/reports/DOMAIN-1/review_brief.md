# DOMAIN-1 independent review brief (Iron Man protocol, one Claude reviewer)

You are the one independent Claude reviewer of the side proof DOMAIN-1: the domain of the whole-unit test, both of
the author's readings (D-SPACE and D-JOINT), in the Lean library `CollapseFromObservation`. Codex produced it in a
writable copy; the integrator has carried it into the real project `.` and built it there.
You review; you do not produce. Do not edit any Lean file, `lakefile.toml`, any file under `quarks\` other than the
folder `quarks\reports\DOMAIN-1\`, or any other library's files. Write files with the
Write tool only (never through a shell heredoc, sed or echo). Contact no outside service. Python (standard library,
`python -I -B`) is available for your own recomputations; put your scripts in
`quarks\reports\DOMAIN-1\review_work\`. Lean is available for checks of your own:
`<elan>\toolchains\leanprover--lean4---v4.37.0-rc1\bin\lake.exe env lean <file>`, run from
`.` (put any scratch `.lean` file in `review_work\`; never run `lake update`, `lake clean`
or `lake exe cache`).

## Read first: the rules, the protocol, the author's words and the task

1. `reports\quarks\dispatch\DOMAIN-1_codex_message.md`: the message Codex worked from,
   word for word. It holds the author's later hints for this sequence (msg_855, msg_856, msg_860, msg_864, msg_865),
   rules 7 to 10, the standing note on paper 1, the list of unfounded objections with the place that refutes each,
   the words, sources and evidence rules (no "mass", no "field" holding energy, no "pull", no flux, "fix" never "fit",
   "constants" never "parameters"), the obligation test, the author's premise on the Collapse, the Iron Man protocol
   (items 1 to 4, G.1, G.2, the reviewer orientation items 1, 5 and 6) and the task of DOMAIN-1 (what to prove, its
   rules, the Lean and document requirements). Read the whole file before reviewing. You review under exactly the
   same message.
2. `<working folder>\PHYSICS_RULES.md`, `PREMISE_RULE.md` and
   `PHYSICS_KNOWN_FALSE.md` in the same folder (rules 7 to 10 in full; the premise rule; the statements known to be
   false, each with its proof: never set out to prove one, and report any place that states one, by its number).
3. `<working folder>\PHYSICS_FINAL_REVIEW_PROMPT.md`: the author's audit text (the
   fenced block). Apply it to every line of prose that Codex wrote for DOMAIN-1 (DOMAIN.md, the README's Part 6, the
   module docstrings and the reports), and give its output (overall verdict, violations quoted with heading, rule and
   clean fix, the three-point boundary check) in your review.

Your job under rule 8 is the same as every reviewer's: for every result, find the premise of general relativity it
touches, state it as a premise, and try to show it false or unproven by math or a raw observation; agreement with
general relativity is never a result. Under rule 9 you may not water down any result: before recommending that any
claim be written as weaker, find the place where it is derived and name the premise of general relativity or of
standard physics that the weaker wording assumes. Equally, flag any overclaim: a result written as stronger than its
proof and its named premises carry. Under rule 10 you never propose a rule of physics: where a derivation stops, say
what is not yet understood. Apply the obligation test to every demand you consider placing on the unit: a demand
counts only if it is proved to follow from the conservation laws; otherwise report it under `obligations_reported`
and do not apply it. The textbook measurement postulate and composite-quantization rules are IMPORT if they appear
at all; report any place where either enters a proof, a premise or the prose as more than comparison.

## What DOMAIN-1 produced (review these)

Under `collapse\collapse-from-observation\`:

- `CollapseFromObservation\DomainReadings.lean`, `DomainWaves.lean`, `DomainCollapse.lean`,
  `DomainObservation.lean` (the four certified modules: 45 theorems, 14 definitions) and `DomainTargets.lean` (six
  open proposition definitions, not certified);
- `CollapseFromObservation.lean` (the root; the integrator kept its existing header and added the DOMAIN-1 import
  block);
- `DOMAIN.md` (the public page) and `README.md`, section "Part 6: the domain of the whole-unit test".

Under `quarks\reports\DOMAIN-1\`: `receipt.json`, `register.json`, `laws.json` (the law
list with labels), `gaps.json` (Appendix D entries), `numeric_check.py` and `numeric.json`, `Axioms.lean` and
`axioms.txt`, `build.log`, `guard.json` (the frozen quark guard stops at G5, unknown unit; that is expected for this
side proof and is not a finding), `deps.json` (large; read only what you need).

Codex's reply, with its own summary of each part's status:
`<working folder>\PHYSICS_SPRINT_ONE_v0.1\wp39_second_paper\codex_engine\exchanges\domain1\01\reply.md`.

## What DOMAIN-1 reuses (inspect each reused declaration against its use)

- TRIP-1 (same library): `CollapseFromObservation\TripsMath.lean` (`geomAvg`, `turnFactor`, `turnFactor_eq_one_iff`,
  `turnFactor_div_eq_one_iff`, `wholeTurn_iff`, `geomAvg_limit_ne_zero_iff`), `TripsWholeTurn.lean` (`TripRoutes`,
  `EachTrip`, `WaveExists`, `waveExists_iff`), `TripsFibreData.lean` (`SurvivesOwnTrips`, `survivesOwnTrips_iff`,
  `OrthTrips`, `FibreDataOrth`, `orthTrips_iff_fibreDataOrth`, `fibreDataOrth_iff_wholesAreParts`,
  `orthTrips_one_unit_placement`, `observation_orthTrips_iff_placement`, `SurvivesJointTrips`,
  `jointTrips_not_fibreData`), `TripsColour.lean`; the page `WHOLE_TURN.md` and the README's Part 5; TRIP-1's review
  `reports\quarks\TRIP-1\review.json`.
- COLLAPSE-1 (same library): `Basic.lean` (`action`, `ShareSet`), `Joint.lean` (`joint`, `jaction`, `occ`,
  `TagsOrthonormal`, `PartsOrthogonal`), `Bridge.lean` (`FibreData`, `WholesAreParts`, `partsOf`, `stdTags`,
  `observation_admissible_iff_placement`), `Admission.lean` (`WholeTurn`), `Placements.lean`
  (`wholeUnitVectors_one`).
- The up quark's units (do not change them): `quarks\Quarks\Up\Electric.lean`
  (QS-03, `Closed.thirds_proton_closed`), `Colour.lean` (QS-04, `Closed.twisted_return_closed`), `Flavour.lean`
  (QS-05, `wave`, `modeFreq`, `modeAction`, `waveEnergy`, `exampleAmp`, `Lemma.wave_return`,
  `Lemma.wave_energy_modal`, `Lemma.candidate_cycles`, `Lemma.example_modes`, `Lemma.example_wave`), with their gaps
  in `quarks\reports\QS-03\gaps.json`, `QS-04\gaps.json`, `QS-05\gaps.json`.

## The sources (read the passages named)

- The observations on file of single particles arriving whole at one place and building up an interference
  pattern: `<working folder>\PHYSICS_SPRINT_ONE_v0.1\wp17_paths\AP1_RESULT_FOR_CHRIS_v0.1.md`
  and `PATH_OBSERVATIONS_ON_FILE_2026-11-13.md` in the same folder (rows A08 and A09; laws L1/PAP1-1; OQ1 to OQ4).
  Note: "PAP1" there names AP1's laws (the all-possible-paths project), not paper 1; check that this is so.
- The event inputs: `<working folder>\PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\appendices\I-03.md`
  and `OP-02.md` in the same folder (the claims I03-TIME and I03-SPACE, their domains and end states; OP-02 E2/P2).
- The plan's bindings: `reports\quarks\QS-01_plan.md` (section on event inputs).

## What to do, in this order

1. **Premise audit first (rule 7).** Audit the premise table and the law list of DOMAIN.md and `laws.json`, and the
   module docstrings: is each label right (DERIVED, OBSERVED, EXPLANATION, HINT, IMPORT, UNTRACED)? D-SPACE and
   D-JOINT must be labelled as the author's HINTs (D-JOINT as the allowed reading he asks to keep); the Lean
   predicates are the session's mathematical readings of them. Are the other labels as their sources give them? Is
   any law or premise used but missing from the table? Does any claim lean on an unreviewed law or an IMPORT without
   saying so? Is the author's setup stated in his words and unchanged (msg_865, msg_855, msg_856, msg_714)? Is
   anything stated as a rule of physics (rule 10)? Does any textbook measurement postulate or composite quantization
   rule enter, even implicitly (for example a projection at detection, or a rule that combines the returns of several
   spaces, taken as given)? Is the product of returns (PRODUCT-RETURN) anywhere used without being named?
2. **Every theorem against its statement in DOMAIN.md and the register.** For each part (1 to 6): does the Lean prove
   exactly what the page says, at the strength the page says? Is any statement narrower or weaker than the proof
   supports (rule 9), or stronger than its proof and its named premises support (overclaim)? Is any hypothesis
   vacuous, self-assuming or the conclusion restated? Is any status (PROVED, PROVED ON, STOPPED AT) wrong? Check in
   particular that each task item of the message's "What to prove" (items 1 to 6) is delivered, or that its stop is
   named as the exact missing piece in the model's variables.
3. **Recompute by your own routes** (not by rerunning the unit's script alone), and report each with its route,
   value, target and pass:
   - the flavour example on the up preparation: the modal actions 2Q_F/3 and Q_F/3 at modes 1 and 2, the energy
     E_F/omega_1 = 4Q_F/3, the lattice Q_F = 3 m s_F / 4 under D-SPACE on the time repeat; at Q_F = 3 s_F / 4 the
     orbit actions s_F/2 and s_F/4 and their contributions over the time repeat; the mode-by-mode lattices (every
     fourth step on each mode's own period, every second step on the shared period); the claim that the converse
     class (passes mode by mode, fails the whole) is empty; the flavour energy of a two-mode wave by your own
     quadrature;
   - the electric thirds: 2/3, 2/3, -1/3 at every clock reading of QS-03's proton, total 1, the whole passing and
     each third failing on its own;
   - the colour sign pairing: e^{2 pi i m} = -1 exactly for m in Z + 1/2; an electric half unit (return -1) with a
     colour line at m in Z + 1/2 and five unit returns has product +1 and fails D-SPACE; the classification of the
     D-JOINT-only profiles under the product of returns (your own count on a grid of phases);
   - the k placements: exactly k one-unit placements in k tagged parts under D-SPACE with part ownership, including
     k = 0;
   - the 3/4-1/4 split: under the photon joint return every nonnegative one-unit split survives D-JOINT, and CE's
     split (3/4, 1/4) survives while ORTH-TRIPS, WHOLES-ARE-PARTS and FIBRE-DATA fail;
   - the readout equivalence of Part 6: for s > 0 and q >= 0 with total s, exactly one bin at s is equivalent to a
     one-place vector and to every q_i being on the lattice.
4. **The observation constraint (Part 6).** Are A08 and A09 stated as OBSERVED and at the strength of the extracts
   on file? Is the detection premise (LOCAL-UNIT-READOUT) named and labelled? Is the conclusion on which reading
   meets the observations proved as stated? Is the extra premise that D-JOINT needs (DETECTOR-TRANSFER) named, and is
   its relation to the observation it is used to meet stated exactly (what it assumes, what it derives)?
5. **Gaps, numerics, reports.** Review `gaps.json` against DOMAIN.md's Appendix D (four items per gap), and
   `numeric.json` (route independence, tolerances). Check that DOMAIN.md and the README's Part 6 contain no local
   user path, and that their links resolve within the project.
6. **Rule 8.** For each result, the premise of general relativity it touches, or none, and whether the page states
   this correctly.

## Your output

Write `quarks\reports\DOMAIN-1\review.json` (in parts as you go if it is long) with:
`unit` ("DOMAIN-1"), `reviewer` (one independent Claude agent, Iron Man protocol), `verdict` (READY or NOT READY for
the one consolidated round of edits, with one sentence), `premise_audit`, `claim_audit` (one entry per part 1 to 6:
the statement on the page, the Lean that carries it, the status you find, at strength or not, and why),
`reuse_inspection` (each reused declaration: used faithfully or not, and why), `recomputations` (each with route,
value, target, pass), `observation_audit`, `audit_text_output` (the output the author's audit text asks for),
`gr_contact`, `watering_down_check`, `overclaim_check`, `rule_10_check`, `obligations_reported` (any demand you
considered and did not apply, with its origin), and `findings`: a list of objects with `id` (R1, R2, ...),
`severity` (blocking, major or minor), `where` (file and declaration or line), `finding`, `recommendation`. A finding
must be concrete and checkable. Do not invent outside counterarguments or extra burdens that are not backed by the
math in front of you (Iron Man protocol, item 3; G.2). A recommendation never weakens a result below what its
derivation carries; where you think a result is overclaimed, show the step that does not carry it.

Then end your run with a short report: the verdict, the counts of findings by severity, the path of review.json,
and the approximate number of tokens you used.
