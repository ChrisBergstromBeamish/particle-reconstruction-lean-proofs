# QS-05 independent review brief (Iron Man protocol, one Claude reviewer)

You are the one independent Claude reviewer of unit QS-05 of the quark construction sequence: the up quark's flavour
wave in Lean (`Quarks.Up.Flavour`), against the frozen targets `Quarks.Up.Targets.Flavour`. You review; you do not
produce. Do not edit any Lean file, any frozen file, `lakefile.toml`, or any file outside
`quarks\reports\QS-05\`. Write files with the Write tool only (never through a shell
heredoc, sed or echo). Contact no outside service. Python (standard library, `python -I -B`) is available for your own
recomputations; put your scripts in `quarks\reports\QS-05\review_work\`.

## Read first: the rules, the protocol, the setup

`reports\quarks\dispatch\QS-05.md` holds, word for word: the author's words for this
sequence, his decisions, the setup of the appendix III-up in his words, rules 7 to 10 and the standing notes (ignore
paper 1; statements known to be false), the premise rule, the list of unfounded objections and the answers to them,
the words, sources and evidence rules (no "mass", no "field" holding energy, "fix" never "fit", "constants" never
"parameters"), the Iron Man protocol (items 1-4, G.1, G.2, and the reviewer orientation items 1, 5 and 6), the
"Obligations that we are not required to follow", the plan's common instructions (sections 3, 6, 7 and 8) and the
unit's card (row 05). Read the whole file before reviewing. Your job under rule 8 is the same as every reviewer's:
for every result, find the premise of general relativity it touches, state it, and try to show it false or unproven by
math or a raw observation; agreement with general relativity is never a result. Under rule 9 you may not water down
any result, and under rule 10 you never propose a rule of physics: where a derivation stops, say what is not yet
understood. Apply the obligation test to every demand you consider placing on the unit: a demand counts only if it is
proved to follow from the conservation laws; otherwise report it for the list of obligations we are not required to
follow and do not apply it.

## What QS-05 produced (review these)

Under `quarks\`:

- `Quarks\Up\Flavour.lean`, the module (header docstring, 14 definitions, Lemma theorems, 8 closures `Closed.*`, two
  R leaves `Leaf.flavour_closing`, `Leaf.independent_tag`);
- `reports\QS-05\register.json`, `laws.json` (premise table and law list), `gaps.json` (Appendix D entries),
  `numeric_check.py` and `numeric.json` (1466 checks), `deps.json`, `Axioms.lean`, `axioms.txt`, `build.log`,
  `guard_first.json` and `guard_prereview.json` (the guard audit before the review; the one with `--kernel` is
  `guard_prereview.json`).

## The frozen inputs (do not change them)

- `Quarks\Up\Targets\Flavour.lean` (the eight frozen targets) and `reports\claims.json` (the QS-05 claims: III-09-FL,
  III-13-FL, III-13-OVERLAP, III-13-PORT, III-13-PORT-NUM, FL-PURE, III-30-BIJ, FL-ALIAS, with their `h_heads`,
  `conditions` and `stop`s);
- `Quarks\Core\Types.lean` (namespace `Flavour`: `profile`, `modeEnergy`, `portForce`, `portSolution`,
  `portVelocity`) and `Quarks\Core\Premises.lean` (the atoms `FL_P1` to `FL_P6`, `FL_beat`, `FL_carried_clock`,
  `UP_N1`);
- `reports\contract.json` (units.QS-05: codes FL and UP with UP-N1 only; the reuse list) and `tools\guard_quarks.py`.

## The sources (read the passages named)

- `<working folder>\PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\appendices\III-up.md`
  (sha256 2167c656...): the setup; III-09 (the flavour row of the table of seven waves, the paragraph on UP-N1, the
  internal clocks, the table of reference wholes and the end state); III-13 (the flavour change as a driven transfer,
  the release and its sign, II-wF's multiplication source, the end state); III-14 (the flavour row; "Transformation
  of the units"); III-22; III-29 ("Binding and transition overlaps"); III-30 ("Flavour sectors"); Appendix C (the
  isospin and weak rows); Appendix D (D3, D5, D8); section 3 (the flavour premises) and section 5 (UP-N1).
- `...\appendices\I-fl.md`: G1 (the wave, spectrum, energy), G2 (actions and preparations), G3 (the multiplication
  source), G4 (the exact port transfer and the constructive readout), G5, N1 (admission, the species count, MS A1
  unavailable), section 3 (P1-P6).
- `<local folder>\Claude Code Handoff docs\Internal_dimension_to_particles\publish_v1\III-patterns_manuscript.md`,
  section 2.3 (Flavour).
- `reports\pilot\P\REPORT.md`, sections 1 (1a, 1b), 5 and 7.

## The reused upstream (inspect each declaration individually against its source)

- `Patterns\Analysis\Flavour.lean`: `pure_wave_energy`, `two_line_fringe`
  (`portIntensity`, `balancedSource`, `balancedDetector`).
- `Patterns\Finite\Flavour.lean`: `passes`, `window`, `four_window_set`,
  `exact_maximum`, `four_gap_witness`, `dilation_preserves_rates`, `translation_preserves_gap`.
- `Pilot\P\ManualFlavour.lean`: `AliasPoint`, `gap`, `rate`, `dilate2`, `translate1`,
  `rate_dilate2`, `gap_dilate2`, `gap_translate1`, `alias_nonempty`, `Pilot.Fits.FlavourAlias`, and the not-yet-fixed
  and fixing theorems the module carries by name.
- `Pilot\MA\Closures.lean`: `Pilot.Closed.dirichlet_spectrum_interval_goal_closed`, with
  its goal in `Patterns\Analysis\Targets.lean`.
- For comparison only (not reused; outside QS-05's reuse list): `Patterns\Analysis\Spectra.lean`,
  `flavour_multiplication_matrix`, which the frozen `neighbour_overlap_goal` names.

The pilot's closures are provisional (`reports\pilot\PILOT_BRIEF.md`: "until then every closure of the pilot is
provisional"); the independent audit LEAN-3 read `Patterns/` only. A reused pilot result is carried at that status.

## What to do, in this order (plan section 7, "Build and review tests", item 4)

1. Audit the premise table and the law list first (`laws.json`, the module header and the closure docstrings): is
   each label right (DERIVED, OBSERVED, EXPLANATION, HINT, IMPORT, UNTRACED)? Is any law missing? Does any claim lean
   on an unreviewed law or an IMPORT without saying so? Are the obligation decisions right? Is the source statement,
   domain and end state of each claim faithful to III-up and I-fl? Is the author's setup stated in his words and
   unchanged? Are the prepared indices kept distinct from their physical tags, with UP-N1 used only as the example's
   external label (the card)?
2. Check every closure: it concludes its frozen target by name; no hypothesis, no vacuous or self-assuming statement;
   the frozen statement is true as stated. Check every Lemma statement against its source passage: is any narrower or
   weaker than the source derives (rule 9), any stronger than its proof supports, any hiding a premise?
3. Recompute the decisive physics independently, by your own routes (not by rerunning the unit's script alone): the
   two occupied modes (actions 2Q_F/3, Q_F/3 at indices 1, 2; equal energies; E_F = 4 omega_1 Q_F/3), the flavour
   energy of the wave by quadrature, the transition energy and its sign, the neighbouring-mode overlap 1/2 on its
   stated drive and its values on the index alternatives, the port transfer (trajectory, endpoints, work
   I omega^2 (a h + h^2/2), the worked example -1, +2, net 1), the counts 720 and 36, the exact timing set and the
   alias moves, the half-action test of I-fl N1. Report each recomputation with its route and result.
4. Compare the two stops (`Leaf.flavour_closing`, `Leaf.independent_tag`) with III-up D5 and I-fl N1/G4: is each the
   exact missing piece, in the model's variables? Is anything stopped that the sources derive, or derived that the
   sources stop?
5. Review `gaps.json`, `numeric.json` (route independence, tolerances), and the guard output.
6. Rule 8: for each result, the premise of general relativity it touches (or none), and whether the module states
   the contact correctly (comparison only, the burden on the premise, the deciding observation).

## Your output

Write `quarks\reports\QS-05\review.json` with: `reviewer` (one independent Claude agent,
Iron Man protocol), `verdict` (READY or NOT READY, with one sentence), `premise_audit`, `closure_audit` (one entry per
claim), `pilot_inspection` (one entry per reused declaration: faithful or not, and why), `recomputations` (each with
route, value, target, pass), `stops_audit`, `gr_contact`, `watering_down_check`, `obligations_reported` (any demand you
considered and did not apply, with its origin), and `findings`: a list of objects with `id` (R1, R2, ...), `severity`
(blocking, major or minor), `where` (file and declaration or line), `finding`, `recommendation`. A finding must be
concrete and checkable. Do not invent outside counterarguments or extra burdens that are not backed by the math in
front of you (Iron Man protocol, item 3; G.2). Then end your run with a short report of the verdict and the counts of
findings by severity, and the approximate number of tokens you used.
