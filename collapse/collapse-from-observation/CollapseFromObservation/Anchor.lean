import CollapseFromObservation.Basic

set_option linter.style.header false

/-!
# Part 1, the anchor: before an observation, more than one part carries a share

The author, 13 November (msg_75), on all possible paths: "It's not going to be derived. Instead,
it will be anchored on observations and it can be used to help contruct Geometry, Granularity and
Collapse." And msg_846: "I think we can anchor it on observations, such as that particles take all
possible paths."

**The observation (OBSERVED, provisional).** The path observations on file (AP1's observational
endpoints OQ1 and OQ4; rows A08, A10, A11 of the review compiled for AP1) report interference
fringes built up by single particles reaching a detector by two open paths (electrons, A08;
neutrons in single- and double-slit diffraction, A10; atoms, A11). The formal predicate
`DarkFringe` reads "fringe" in its weakest comparative form: there is a place where fewer
particles are detected with all paths open than with any one path open alone. The rows were read at the
abstract level (marked "provisionally" by the AP1 check); the review withholds every measured value,
and the raw counts at matched places (AP1 test T1) are not on file. The step from the quoted
"fringes" to this comparative predicate is this unit's reading and is listed in the law list.

**The two premises (UNTRACED).**
* `WholeInOnePathPattern`: a wave whose whole share is in part `j` has the odds of path `j` open
  alone. It is of the kind of AP1's law 18 ("each route adds the same number whichever other routes
  are open").
* `MixturePattern`: the pattern of a preparation is the average, with fractions as coefficients, of the odds of the waves
  it is made of. This identifies observed relative frequencies with odds.

**The result.** Under these, some member of the preparation with a positive fraction has more than one
part carrying a share. For identically prepared particles (one member) the prepared wave itself is
spread over at least two parts.
-/

open Finset

namespace CollapseFromObservation

variable {W X M : Type*} {k : ℕ}

/-- **OBSERVED (provisional).** A dark fringe: a place `x` where, with all paths open, the
observed pattern `both` is below the pattern `single j` of every single path `j` open alone.
Source: AP1 observational endpoints OQ1, OQ4 (rows A08, A10, A11, quotation level); the
comparative form is this unit's reading of "fringes" (see the law list). -/
def DarkFringe (both : X → ℝ) (single : Fin k → X → ℝ) : Prop :=
  ∃ x, ∀ j, both x < single j x

/-- **UNTRACED.** A wave whose whole share is in part `j` has the odds of path `j` open alone.
Of the kind of AP1 law 18 (each route adds the same number whichever other routes are open). -/
def WholeInOnePathPattern (share : W → Fin k → ℝ) (pat : W → X → ℝ)
    (single : Fin k → X → ℝ) : Prop :=
  ∀ w j, (∀ i, i ≠ j → share w i = 0) → pat w = single j

/-- **UNTRACED.** The pattern of the preparation with all paths open is the average, with fractions as coefficients, of
the odds of the waves it is made of (finitely many members, nonnegative fracs summing to one). -/
def MixturePattern [Fintype M] (frac : M → ℝ) (member : M → W) (pat : W → X → ℝ)
    (both : X → ℝ) : Prop :=
  (∀ m, 0 ≤ frac m) ∧ ∑ m, frac m = 1 ∧ ∀ x, both x = ∑ m, frac m * pat (member m) x

/-- **Part 1, the anchor.** If the observed pattern has a dark fringe, and the two premises hold,
then some member of the preparation with a positive fraction is not in one part alone.
Premises: `DarkFringe` (OBSERVED, provisional), `WholeInOnePathPattern` (UNTRACED),
`MixturePattern` (UNTRACED). -/
theorem anchor_member_not_onePart [Fintype M] {share : W → Fin k → ℝ} {pat : W → X → ℝ}
    {single : Fin k → X → ℝ} {both : X → ℝ} {frac : M → ℝ} {member : M → W}
    (hobs : DarkFringe both single) (hwhole : WholeInOnePathPattern share pat single)
    (hmix : MixturePattern frac member pat both) :
    ∃ m, 0 < frac m ∧ ¬ OnePart (share (member m)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hw, hw1, hboth⟩ := hmix
  obtain ⟨x, hx⟩ := hobs
  -- every member with a positive fraction has a one-path pattern, which is above `both` at `x`
  have hle : ∀ m ∈ (univ : Finset M), frac m * both x ≤ frac m * pat (member m) x := by
    intro m _
    rcases (hw m).lt_or_eq with hpos | hzero
    · obtain ⟨j, hj⟩ := hcon m hpos
      rw [hwhole (member m) j hj]
      exact (mul_lt_mul_of_pos_left (hx j) hpos).le
    · rw [← hzero]; simp
  have hex : ∃ m, 0 < frac m := by
    by_contra hno
    push Not at hno
    have : ∑ m, frac m ≤ 0 := Finset.sum_nonpos fun m _ => hno m
    linarith
  obtain ⟨m₀, hm₀⟩ := hex
  have hlt : ∃ m ∈ (univ : Finset M), frac m * both x < frac m * pat (member m) x := by
    refine ⟨m₀, mem_univ _, ?_⟩
    obtain ⟨j, hj⟩ := hcon m₀ hm₀
    rw [hwhole (member m₀) j hj]
    exact mul_lt_mul_of_pos_left (hx j) hm₀
  have hsum := Finset.sum_lt_sum hle hlt
  rw [← Finset.sum_mul, hw1, one_mul, ← hboth x] at hsum
  exact lt_irrefl _ hsum

/-- **Part 1, the anchor, for identically prepared particles.** If every particle is prepared in
one wave `w₀` whose shares are nonnegative with a positive total, a dark fringe gives at least two
parts of `w₀` carrying a positive share: before an observation, the wave occupies more than one
path. Premises: `DarkFringe` (OBSERVED, provisional), `WholeInOnePathPattern` (UNTRACED), and the
pattern of the identical preparation being the odds of `w₀` (the one-member case of
`MixturePattern`, UNTRACED). -/
theorem anchor_prepared_wave_spread {share : W → Fin k → ℝ} {pat : W → X → ℝ}
    {single : Fin k → X → ℝ} {both : X → ℝ} {w₀ : W} {Q : ℝ} (hQ : 0 < Q)
    (hshare : share w₀ ∈ ShareSet k Q)
    (hobs : DarkFringe both single) (hwhole : WholeInOnePathPattern share pat single)
    (hpat : both = pat w₀) : Spread (share w₀) := by
  have hmix : MixturePattern (fun _ : Unit => (1 : ℝ)) (fun _ => w₀) pat both :=
    ⟨fun _ => zero_le_one, by simp, fun x => by simp [hpat]⟩
  obtain ⟨_, _, hnot⟩ := anchor_member_not_onePart hobs hwhole hmix
  exact (not_onePart_iff_spread hQ hshare).mp hnot

end CollapseFromObservation
