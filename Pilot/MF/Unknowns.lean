import Mathlib
import Pilot.MF.DataClosures
import Pilot.MF.Splits

/-!
# Pilot.MF.Unknowns: section 6 and 6a of the brief for the two free quantities of track MF's goals

Decomposition pilot, track MF (29 November 2026). The goals of this track carry two free quantities:

* the bottom share `ρ` of `bottom_share_family_goal` (`work/III-bottom.md` (1), lines 112-118, `0 < ρ < 1`);
* the shape of the spin Geometry in the diagnostic metric family of `spin_metric_family_goal`
  (`work/I-sp.md` lines 693-698): `D = Ω_λ²` and `λ⁻²`.

For each: one predicate "fits all observed data" (`Pilot.Fits.<System>`), the theorem that each unknown is not yet
fixed (`Pilot.Unfixed`), the observation that would fix it as a function of the unknowns (`Pilot.Candidate`), the
theorem that it fixes (`Pilot.Fixes`), and that it cannot be dropped (`Pilot.Needed`). These systems are written by
hand, not by `gen_system.py`, because that program writes into `Pilot/P/` (track P's folder) and its observables
are products of powers of positive constants; here one observable is an affine family in `λ⁻²`.

The author (`msg_811`): "it's acceptable to show that the math holds with any value of k or f(k)". The
`Pilot.ForAll` theorems below are the claims that hold for every value.
-/

open Pilot.Instance

/-! ## The bottom share `ρ` -/

/-- **U0.** All observed data that bear on `ρ`: the 41 listed total charges of the roster (anchors; the roster's
charges are AS-P11 at its label, UNTRACED / IMPORT at source), reproduced by the family, and the stated domain
`0 < ρ < 1` of (1). The conventional bottom charge `-1/3` is a comparison value (III-bottom line 647: "Conventional
quark assignments give bottom charge `-e/3` … **IMPORT**"), not an observation, and does not enter. -/
def Pilot.Fits.BottomShare (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ BottomFamily.totals ρ = Roster.names.map (fun e => (e.q : ℚ))

/-- **U1.** The share is not yet fixed: every share that fits all observed data has a partner that fits and differs. -/
theorem Pilot.Unfixed.BottomShare.rho : ∀ ρ : ℝ, Pilot.Fits.BottomShare ρ →
    ∃ ρ' : ℝ, Pilot.Fits.BottomShare ρ' ∧ ρ' ≠ ρ := by
  intro ρ _
  by_cases h : ρ = 1 / 2
  · exact ⟨1 / 3, ⟨by norm_num, by norm_num, Pilot.MF.Check.bottom_totals_are_charges _⟩, by rw [h]; norm_num⟩
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num, Pilot.MF.Check.bottom_totals_are_charges _⟩, fun e => h e.symm⟩

/-- The roster entry `B0` (H21b): `r = (2I₃, B, S, C, B') = (-1, 0, 0, 0, 1)`. -/
theorem Pilot.MF.Check.roster_B0 :
    (Roster.names.find? (fun e => e.name == "B0")).map (·.r) = some [-1, 0, 0, 0, 1] := by
  decide +kernel

/-- **U2, the observation that would fix it** (III-bottom line 727, the documents' words: "Independently projected
`J₅` on a neutral `B` gives `ρ = |J₅|/s_e`"): the fifth-mode action of a tagged neutral `B` in units of the
primitive action `s_e` (fixed from `κ_Q` by "a primitive identification gives `s_e = e/κ_Q`", track P's constants).
As a function of `ρ`: `j₅` of the family (1) on the `B0` vector. Not on file ("No underlying measured `J₅` was
supplied"). -/
noncomputable def Pilot.Candidate.BottomShare.J5_neutral_B (ρ : ℝ) : ℝ :=
  ((Roster.names.find? (fun e => e.name == "B0")).map (fun e => (BottomFamily.j ρ e.r).getD 4 0)).getD 0

theorem Pilot.MF.Check.J5_neutral_B_eq (ρ : ℝ) : Pilot.Candidate.BottomShare.J5_neutral_B ρ = ρ := by
  have h := Pilot.MF.Check.roster_B0
  unfold Pilot.Candidate.BottomShare.J5_neutral_B
  cases hf : Roster.names.find? (fun e => e.name == "B0") with
  | none => rw [hf] at h; simp at h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [BottomFamily.j, h]

/-- **U2.** Two shares that fit all observed data and agree on the candidate observation agree. -/
theorem Pilot.Fixes.BottomShare.rho_by_J5 (ρ ρ' : ℝ) (_h : Pilot.Fits.BottomShare ρ) (_h' : Pilot.Fits.BottomShare ρ')
    (e : Pilot.Candidate.BottomShare.J5_neutral_B ρ = Pilot.Candidate.BottomShare.J5_neutral_B ρ') : ρ = ρ' := by
  rwa [Pilot.MF.Check.J5_neutral_B_eq, Pilot.MF.Check.J5_neutral_B_eq] at e

/-- **Needed.** The candidate cannot be dropped: two fitting shares agree on every observation on file (the 41
totals) and differ (the documents' two named members `1/3` and `1/2`). -/
theorem Pilot.Needed.BottomShare.J5_neutral_B :
    Pilot.Fits.BottomShare (1 / 3) ∧ Pilot.Fits.BottomShare (1 / 2) ∧
      BottomFamily.totals (1 / 3) = BottomFamily.totals (1 / 2) ∧
      Pilot.Candidate.BottomShare.J5_neutral_B (1 / 3) ≠ Pilot.Candidate.BottomShare.J5_neutral_B (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num, Pilot.MF.Check.bottom_totals_are_charges _⟩,
    ⟨by norm_num, by norm_num, Pilot.MF.Check.bottom_totals_are_charges _⟩, ?_, ?_⟩
  · rw [Pilot.MF.Check.bottom_totals_are_charges, Pilot.MF.Check.bottom_totals_are_charges]
  · rw [Pilot.MF.Check.J5_neutral_B_eq, Pilot.MF.Check.J5_neutral_B_eq]; norm_num

/-- **For every** share: the family reproduces the 41 listed charges at every real `ρ` (no condition is needed). -/
theorem Pilot.ForAll.bottom_totals_every_share (ρ : ℝ) :
    BottomFamily.totals ρ = Roster.names.map (fun e => (e.q : ℚ)) :=
  Pilot.MF.Check.bottom_totals_are_charges ρ

/-- **Depends on the value:** the fifth-mode shares of two admissible shares differ (the documents' members
`ρ = 1/3` and `ρ = 1/2`, III-bottom line 122). -/
theorem Pilot.ForAll.bottom_fifth_depends_on_share :
    BottomFamily.fifth (1 / 3) ≠ BottomFamily.fifth (1 / 2) := by
  intro h
  have := congrArg List.sum h
  rw [BottomFamily.fifth_sum, BottomFamily.fifth_sum] at this
  norm_num at this

/-! ## The spin shape: `D = Ω_λ²` and `λ⁻²` of the diagnostic metric family -/

/-- **U0.** All observed data that bear on the shape: none of the spin frequencies is on file (I-sp line 699: the
needed extracts "were unavailable here"; III-pat-sp line 510: "zero newly fixed combinations"); the constraints are
the family's own, `D = Ω_λ² > 0` and `λ⁻² > 0`. -/
def Pilot.Fits.SpinShape (θ : ℝ × ℝ) : Prop := 0 < θ.1 ∧ 0 < θ.2

/-- **The observable that would fix** (the documents' "two frequencies", I-sp line 698): the squared frequency of
degree `ℓ` at `|k| = 1`, `D(ℓ(ℓ+2) - 1 + λ⁻²)` (I-sp lines 695-696 for `ℓ = 1, 3`; `ℓ = 5` for the documents'
"independent degree-five prediction"). -/
def Pilot.Candidate.SpinShape.omegaSq (l : ℕ) (θ : ℝ × ℝ) : ℝ := θ.1 * ((l : ℝ) * ((l : ℝ) + 2) - 1 + θ.2)

theorem Pilot.Unfixed.SpinShape.D : ∀ θ : ℝ × ℝ, Pilot.Fits.SpinShape θ →
    ∃ θ' : ℝ × ℝ, Pilot.Fits.SpinShape θ' ∧ θ'.1 ≠ θ.1 := by
  rintro ⟨D, l⟩ ⟨hD, hl⟩
  exact ⟨(D + 1, l), ⟨by simp only; linarith, hl⟩, by simp⟩

theorem Pilot.Unfixed.SpinShape.lamInvSq : ∀ θ : ℝ × ℝ, Pilot.Fits.SpinShape θ →
    ∃ θ' : ℝ × ℝ, Pilot.Fits.SpinShape θ' ∧ θ'.2 ≠ θ.2 := by
  rintro ⟨D, l⟩ ⟨hD, hl⟩
  exact ⟨(D, l + 1), ⟨hD, by simp only; linarith⟩, by simp⟩

/-- The documents' V-shape result (I-sp line 698: "All positive `λ` can reproduce one measured `ω₁`"): one
frequency leaves `λ` free. -/
theorem Pilot.Unfixed.SpinShape.lamInvSq_after_omega1 : ∀ θ : ℝ × ℝ, Pilot.Fits.SpinShape θ →
    ∃ θ' : ℝ × ℝ, Pilot.Fits.SpinShape θ' ∧
      Pilot.Candidate.SpinShape.omegaSq 1 θ' = Pilot.Candidate.SpinShape.omegaSq 1 θ ∧ θ'.2 ≠ θ.2 := by
  rintro ⟨D, l⟩ ⟨hD, hl⟩
  refine ⟨(D * (2 + l) / (3 + l), l + 1), ⟨by simp only; positivity, by simp only; linarith⟩, ?_, by simp⟩
  simp only [Pilot.Candidate.SpinShape.omegaSq]
  have : (3 + l) ≠ 0 := by linarith
  field_simp
  ring

/-- The same with the degree-three frequency alone. -/
theorem Pilot.Unfixed.SpinShape.lamInvSq_after_omega3 : ∀ θ : ℝ × ℝ, Pilot.Fits.SpinShape θ →
    ∃ θ' : ℝ × ℝ, Pilot.Fits.SpinShape θ' ∧
      Pilot.Candidate.SpinShape.omegaSq 3 θ' = Pilot.Candidate.SpinShape.omegaSq 3 θ ∧ θ'.2 ≠ θ.2 := by
  rintro ⟨D, l⟩ ⟨hD, hl⟩
  refine ⟨(D * (14 + l) / (15 + l), l + 1), ⟨by simp only; positivity, by simp only; linarith⟩, ?_, by simp⟩
  simp only [Pilot.Candidate.SpinShape.omegaSq]
  have : (15 + l) ≠ 0 := by linarith
  push_cast
  field_simp
  ring

/-- **U2.** The two frequencies `ω₁, ω₃` fix both: `D = (ω₃² - ω₁²)/12`, `λ⁻² = ω₁²/D - 2` (I-sp line 698). -/
theorem Pilot.Fixes.SpinShape.both (θ θ' : ℝ × ℝ) (h : Pilot.Fits.SpinShape θ) (_h' : Pilot.Fits.SpinShape θ')
    (e1 : Pilot.Candidate.SpinShape.omegaSq 1 θ = Pilot.Candidate.SpinShape.omegaSq 1 θ')
    (e3 : Pilot.Candidate.SpinShape.omegaSq 3 θ = Pilot.Candidate.SpinShape.omegaSq 3 θ') : θ = θ' := by
  obtain ⟨D, l⟩ := θ
  obtain ⟨D', l'⟩ := θ'
  simp only [Pilot.Candidate.SpinShape.omegaSq] at e1 e3
  push_cast at e1 e3
  have hD : D = D' := by linarith
  subst hD
  have : l = l' := by
    have hD0 : D ≠ 0 := ne_of_gt h.1
    have := mul_left_cancel₀ hD0 e1
    linarith
  rw [this]

/-! ## The two missing observations, as leaves of kind O -/

/-- **O (missing).** The fifth-mode action of an independently tagged neutral `B`, in units of `s_e`, measured to be
`x` (III-bottom line 727: "Independently projected `J₅` on a neutral `B` gives `ρ = |J₅|/s_e` … No underlying
measured `J₅` was supplied"; line 131: "Whole calorimetry would need the state and ownership information to resolve
these preparations"). -/
def Pilot.Leaf.obs_J5_neutral_B (x ρ : ℝ) : Prop := Pilot.Candidate.BottomShare.J5_neutral_B ρ = x

/-- **O (missing).** The squared degree-one and degree-three spin frequencies of one tagged preparation on its own
clock, measured to be `w₁, w₃` (I-sp lines 693-699; III-pat-sp line 510: "A degree-one frequency used to fix `Ω`
would predict `ω₃/ω₁ = √5`"; contract E2 P5 for the spin rate). -/
def Pilot.Leaf.obs_spin_frequencies (w₁ w₃ : ℝ) (θ : ℝ × ℝ) : Prop :=
  Pilot.Candidate.SpinShape.omegaSq 1 θ = w₁ ∧ Pilot.Candidate.SpinShape.omegaSq 3 θ = w₃

/-- **For every** measured value `x`: the observation fixes the share (`ρ = x`). -/
theorem Pilot.ForAll.bottom_share_fixed_by_J5 (x ρ : ℝ) (h : Pilot.Leaf.obs_J5_neutral_B x ρ) : ρ = x := by
  unfold Pilot.Leaf.obs_J5_neutral_B at h
  rwa [Pilot.MF.Check.J5_neutral_B_eq] at h

/-- **For every** measured pair `w₁, w₃` with `w₃ > w₁`: the observation fixes `D = (w₃ - w₁)/12` and
`λ⁻² = w₁/D - 2` (I-sp line 698). -/
theorem Pilot.ForAll.spin_shape_fixed_by_frequencies (w₁ w₃ : ℝ) (θ : ℝ × ℝ)
    (h : Pilot.Leaf.obs_spin_frequencies w₁ w₃ θ) :
    θ.1 = (w₃ - w₁) / 12 ∧ (θ.1 ≠ 0 → θ.2 = w₁ / θ.1 - 2) := by
  obtain ⟨h1, h3⟩ := h
  simp only [Pilot.Candidate.SpinShape.omegaSq] at h1 h3
  push_cast at h1 h3
  refine ⟨by rw [← h1, ← h3]; ring, fun hD => ?_⟩
  rw [← h1]
  field_simp
  ring

/-- **For every** member of the family (every `D`, `λ⁻²` on which the dispersion leaf holds) the three identities
of the frozen goal hold, including the documents' "independent degree-five prediction" `ω₅² - ω₃² = 20D`.
(That neither of `ω₁`, `ω₃` can be dropped is `Pilot.Unfixed.SpinShape.lamInvSq_after_omega1` and
`…_after_omega3`.) -/
theorem Pilot.ForAll.spin_shape_every_member (D l : ℝ) (hD : Pilot.Leaf.smf_dispersion
    (fun n => Pilot.Candidate.SpinShape.omegaSq n (D, l)) D l) :
    Patterns.Finite.Targets.spin_metric_family_goal (fun n => Pilot.Candidate.SpinShape.omegaSq n (D, l)) D l :=
  Pilot.Split.spin_metric_family_goal_split _ D l hD
