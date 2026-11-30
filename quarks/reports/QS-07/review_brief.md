# QS-07 independent review brief (Iron Man protocol, one Claude reviewer)

You are the one independent Claude reviewer of unit QS-07 of the quark construction sequence: the up quark's inertia
wave and the centre response of an identified carried store, in Lean (`Quarks.Up.Inertia`), against the frozen
targets `Quarks.Up.Targets.Inertia`. A Claude agent produced the unit and ran the checks. You review; you do not
produce. Do not edit any Lean file, any frozen file, `lakefile.toml`, or any file outside
`quarks\reports\QS-07\`. Write files with the Write tool only (never through a shell
heredoc, sed or echo). Contact no outside service. Python (`python -I -B`, standard library and numpy) is available
for your own recomputations; put your scripts in `quarks\reports\QS-07\review_work\`.
Lean is `<elan>\bin\lake.exe` (run `lake env lean <file>` from `.`) if you
want to check a statement yourself; put any scratch Lean file in `review_work\` and never in a library folder. Never
run `lake update`, `lake clean` or `lake exe cache`. **Keep at most one Lean process running at a time, and do not
start one while the producer's guard audit is still running** (the machine has run out of memory before): check with
PowerShell `Get-Process | Where-Object { $_.ProcessName -match 'lean|lake' }` before you start a Lean command, and if
one is running, wait for it to finish.

## Read first: the rules, the protocol, the setup, the card

`reports\quarks\dispatch\QS-07.md` is the unit's whole prompt exactly as the producer
received it. It holds, word for word: the author's words for this sequence (msg_847, 849, 851), his decisions
(msg_853), the setup of the appendix III-up in his words, rules 7 to 10 and the standing notes (ignore paper 1;
statements known to be false), the premise rule, the unfounded objections and their answers, the words, sources and
evidence rules (no "mass" outside a quotation, no "field" holding energy, "fix" never "fit", "constants" never
"parameters"), the Iron Man protocol (items 1-4, G.1, G.2, and the reviewer orientation items 1, 5 and 6), the
"Obligations that we are not required to follow", the plan's common instructions (sections 3, 6, 7 and 8), the unit's
card (row 07), the resolved bindings with their hashes, and the evidence digest ("none"). Read the whole prompt before
reviewing. Also read `reports\quarks\AUTHOR_HINTS.md`: the author's later hints
(msg_855, 856, 860, 864, 865, 871, 872) and one decision (msg_874), word for word. Each hint says where to look; the
math decides; none is a rule.

Your job under rule 8 is the same as every reviewer's: for every result, find the premise of general relativity it
touches, state it, and try to show it false or unproven by math or a raw observation; agreement with general
relativity is never a result. Under rule 9 you may not water down any result, and under rule 10 you never propose a
rule of physics: where a derivation stops, say what is not yet understood. Apply the obligation test to every demand
you consider placing on the unit: a demand counts only if it is proved to follow from the conservation laws;
otherwise report it for the list of obligations we are not required to follow and do not apply it.

The card (row 07): "Construct the mean-zero circle wave and its energy. Check P=E_0V/(C^2k) on IP3's timelike branch
and the small-speed coefficient E_0/C^2. Test zero speed and one nonzero speed with the same carried preparation. One
centre reading fixes one carried sum. Stop the physical allocation at the missing ownership map." The common block's
last line: "Construct the circle mode, distinguish the centre clock from the internal readings, and verify the
carried-energy coefficient at zero and nonzero speed. Exhibit the allocation freedom supported by one centre sum."

## What QS-07 produced (review these)

Under `quarks\`:

- `Quarks\Up\Inertia.lean`, the module: header docstring; 7 definitions (`circleWave`, `circleWaveDot`,
  `circleWaveSlope`, `quadEnergy`, `amplitudeFor`, `modeCoupledAction`, `totalMap`); 44 `Lemma.*` theorems; one R
  leaf `Leaf.ownership_map`; 4 closures `Closed.*`.
- `reports\QS-07\register.json`, `laws.json` (premise table and law list), `gaps.json` (Appendix D entries D1-D8),
  `numeric_check.py` and `numeric.json` (342 checks), `deps.json` (the elaborated declaration reading, 1821
  declarations of 19 modules, 140 in the unit), `Axioms.lean` and `axioms.txt` (292 `#print axioms` lines, 48 for
  the unit), `guard_first.json` (the first audit: 8 G4 problems, auxiliary numeral proofs of two upstream goal
  definitions reached through the pilot closures; fixed by writing the two pilot statements out in the module, as
  QS-03 did), `guard_first_nokernel.json` (the rerun without the replay: G13 only), and `guard_prereview.json` (the
  audit with `--kernel` before your review; it may still be running when you start, so read it last). The receipt
  is written after your review.

## The frozen inputs (do not change them)

- `Quarks\Up\Targets\Inertia.lean` (the four frozen targets: `standing_wave_goal`, `own_clock_goal`, `centre_goal`,
  `one_sum_goal`) and `reports\claims.json` (the QS-07 claims IN-STANDING, III-09-IN-OWN, III-09-IN-CENTRE,
  III-09-IN-SUM, with their `h_heads`, `conditions` and `stop`);
- `Quarks\Core\Types.lean` (namespace `Inertia`: `modeEnergy`, `clockRate`, `centreMomentum`, `centreEnergy`,
  `ownClockAction`, and `Inertia.Port`: `CarriedTotal`, `ownClockTerm`, `inertialCoefficient`),
  `Quarks\Core\Premises.lean` (the atoms `IP1`, `IP2`, `IP3_clock`, `IP3_coupling`, `IP4`, `WM_ownership`, `MS_P3`,
  `RP_P2`, `OPL_0190`);
- `reports\contract.json` (units.QS-07: code IN; the reuse list), `tools\guard_quarks.py`.

## The sources (read the passages named; the files are large)

- `<working folder>\PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\appendices\III-up.md`
  (sha256 2167c656...): the setup (lines 9-53); III-09 (lines 178-300: "Centre" line 186, "Internal clocks" lines
  188-193, the inertia row line 205, "One allowed change of motion" line 277, "The single energy count" lines
  281-283, the end state line 298); III-10 (lines 302-360: "Release of the whole", "At every velocity, with no body
  at rest", "What the up shares contribute", the status and the premise of general relativity touched); III-22
  (lines 1419-1481: the inertia row line 1431, "Perturbation, stability and energy ownership" line 1456); Appendix C
  (lines 1542-1563, rows "Quark rest energies" and "General relativity: universality of free fall"); Appendix D
  (lines 1567-1585, D6 and D15); section 1 (lines 1589-1610, the obligations); section 3 (the IP rows near line
  1628).
- `...\appendices\I-in.md`: I-in-G (lines 19-177: the circle, (G1), (G2), "How the wave contributes inertia", (G3)
  and the finite-speed tensor); I-in-N (lines 252-330); "Which stores move with a centre" (lines 489-540, (V1), the
  two trial centre expressions and the 5 against 6.3663088257 calculation); "Constants, observations and independent
  fixing" (lines 560-616, the independent impulse test); section 3 (lines 809-850); Appendix C and D (lines
  872-893).
- `<local folder>\Claude Code Handoff docs\Internal_dimension_to_particles\publish_v1\III-patterns_manuscript.md`,
  section 2.5 (Inertia, lines 165-198).

## The reused upstream (inspect each declaration individually against its source)

- `Patterns\Analysis\Inertia.lean`: `standing_energy`, `standing_action`,
  `inertia_positive_range`, `integral_cos_int_two_pi`, `integral_cos_sq_nat`, `inertia_zero_iff`, and
  `CoupledAction` with `clock_pos`, `clock_sq`, `hasDerivAt_clock`, `centre_derivatives`, `inertia_centre`.
- `Pilot\R\Centre.lean`: `Pilot.R.Cent.centre_deriv`, `Pilot.R.Cent.grad_V`.
- `Pilot\MA\Closures.lean`: `Pilot.Closed.inertia_centre_vector_goal_closed` and
  `Pilot.Closed.inertia_modal_identification_goal_closed`, with their goals in `Patterns\Analysis\Targets.lean`.
- Read only, cited and not imported: the side proof SPEED-2,
  `internal-wave-speed\InternalWaveSpeed\SpeedUnit.lean` (results on the inertia
  Form's IP3 relations: `finite_energy_domain`, `finite_speed_supremum`, `clock_speed_inverse`,
  `centre_from_momentum`).

The pilot's closures are provisional (`reports\pilot\PILOT_BRIEF.md`); the independent
audit LEAN-3 read `Patterns/` only, and the repaired `Pilot.R` statements await their next independent audit. A
reused pilot result is carried at that status.

## What to do, in this order (plan section 7, "Build and review tests", item 4)

1. Audit the premise table and the law list first (`laws.json`, the module header and the docstrings): is each label
   right (DERIVED, OBSERVED, EXPLANATION, HINT, IMPORT, UNTRACED)? Is any law missing? Does any claim lean on an
   unreviewed law or an IMPORT without saying so? Are the obligation decisions right? Is the source statement, domain
   and end state of each claim faithful to III-up, I-in and the manuscript? Is the author's setup stated in his words
   and unchanged? Check every premise atom the unit names against its source passage and its Lean statement.
2. Check every closure: it concludes its frozen target by name; no hypothesis, no vacuous or self-assuming statement;
   the frozen statement is true as stated. Check every Lemma statement against its source passage: is any narrower or
   weaker than the source derives (rule 9), any stronger than its proof supports, any hiding a premise? Judge whether
   the module does what the card asks: the circle mode constructed, the centre clock distinguished from the internal
   readings, the carried-energy coefficient verified at zero and at nonzero speed with the same carried preparation,
   one centre sum fixing one carried total, the allocation freedom exhibited, and the stop at the ownership map.
3. Recompute the decisive physics independently, by your own routes (not by rerunning the unit's script alone): the
   circle mode's energy kappa A^2 n^2 nu^2/2 by quadrature, its mean-zero property and free equation; the centre
   momentum from the coupled action L = k L_*(u, u_t/k) varied at fixed laboratory data; H = E_0/k,
   H^2 - C^2 P^2 = E_0^2, H - PV = k E_0; dP/dV = E_0/C^2 at rest and E_0/(C^2 k^3) along the motion and E_0/(C^2 k)
   across it at speed; the V = 3C/5 numbers (k = 4/5, P = 3E/(4C), H = 5E/4, 125E/(64C^2)); the impulse relation
   2EW + W^2 - C^2 I^2 = 0; the dimension n - 1 of the redistributions; the two trial centre expressions (5 against
   6.3663088257 at 0.9C for 3 + 2). Report each recomputation with its route and result.
4. Compare the stop (gaps.json D1, `Leaf.ownership_map`) and the conditional statuses with III-up III-09, III-10,
   III-22 and Appendix D (D6, D15) and I-in: is the leaf the exact missing piece, in the model's variables? Is
   anything stopped that the sources derive, or derived that the sources stop?
5. Review `gaps.json`, `numeric.json` (route independence, tolerances, and whether each check could fail), and the
   guard output.
6. Rule 8: for each result, the premise of general relativity it touches (or none), and whether the unit's reports
   state the contact correctly (comparison only, the burden on the premise, the deciding observation).

## Your output

Write `quarks\reports\QS-07\review.json` with: `unit`, `module`, `reviewer` (one
independent Claude agent, Iron Man protocol), `verdict` (READY or NOT READY, with one sentence), `premise_audit`,
`closure_audit` (one entry per claim), `card_result`, `pilot_inspection` (one entry per reused declaration: faithful
or not, and why), `recomputations` (each with route, value, target, pass), `stops_audit`, `reports_review`,
`gr_contact`, `watering_down_check`, `obligations_reported` (any demand you considered and did not apply, with its
origin), `findings` (a list of objects with `id` (R1, R2, ...), `severity` (blocking, major or minor), `where` (file
and declaration or line), `finding`, `recommendation`), and `finding_counts`. A finding must be concrete and
checkable. Do not invent outside counterarguments or extra burdens that are not backed by the math in front of you
(Iron Man protocol, item 3; G.2). Write the file in parts as you go if it is long. Then end your run with a short
report of the verdict and the counts of findings by severity, and the approximate number of tokens you used.
