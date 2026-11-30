import InternalWaveSpeed.Identification

/-!
# A simultaneous witness on the frozen evidence edition

HINT, 30 November 2026, msg_860: "My intuition is that the wave is vibrating at a speed of C, but this is just a guess."
The registered speed may have any positive value. The four evaluated windows use rad/ns,
so the numerical speed in this witness uses length/ns.
-/

namespace InternalWaveSpeed

open Real Quarks.Core.Evidence Quarks.Core.Types.Common

/-- Mathematical witness, not a particle assignment. OBSERVED: 41 roster charges and five
reported spins. IMPORT: historical reductions, four evaluated windows. UNTRACED: modal
readouts, primitive step and flavour clock. Edition 1 supplies no tagged rest energy. -/
noncomputable def seed (c : ℝ) : Theta where
  c := fun x => match x with
    | .κQ => -Row.anchorValue .voltage
    | .sQ => Row.anchorValue .oil + Row.anchorValue .voltage
    | .G => Row.anchorValue .torsion
    | .LF => c + log (π / (529 / 100))
    | .vQ | .vF | .vI | .vG | .cE | .C | .νC | .ΩS => c
    | _ => 0
  share := fun w n => if n = 1 then (Row.rosterQ w : ℝ) else 0
  spinDegree := fun w => (Row.measuredTwiceSpin w).getD 0
  spinWinding := fun w => ((Row.measuredTwiceSpin w).getD 0 : ℕ)
  gap := fun s => match s with
    | .K => 1 | .D => 2 | .Bd => 96 | .Bs => 3358
  owned := fun _ _ => 1
  storeEnergy := fun _ _ => 0
  binding := fun _ => 0
  colourAssignment := .commonNeutral
  reversal := .withColourReflection
  bottomShare := 1 / 2

/-- Historical rows in the frozen log coordinates. DERIVED on the registered forward maps. -/
theorem anchor_readings (θ : Theta) (a : Anchor) :
    Obs.anchor a θ = match a with
    | .oil => θ.c .κQ + θ.c .sQ
    | .voltage => -θ.c .κQ
    | .torsion => θ.c .G := by
  classical
  cases a with
  | oil =>
    have h (x : Const) : (Obs.anchorRow .oil x : ℝ) * θ.c x =
        (if x = .κQ then θ.c .κQ else 0) + (if x = .sQ then θ.c .sQ else 0) := by
      cases x <;> simp [Obs.anchorRow]
    simp [Obs.anchor, h, Finset.sum_add_distrib]
  | voltage =>
    have h (x : Const) : (Obs.anchorRow .voltage x : ℝ) * θ.c x =
        (if x = .κQ then -θ.c .κQ else 0) := by cases x <;> simp [Obs.anchorRow]
    simp [Obs.anchor, h]
  | torsion =>
    have h (x : Const) : (Obs.anchorRow .torsion x : ℝ) * θ.c x =
        (if x = .G then θ.c .G else 0) := by cases x <;> simp [Obs.anchorRow]
    simp [Obs.anchor, h]

/-- A nonempty solution for *every* C (c is its logarithm). The finite window witness
also appears in Pilot.P.ManualFlavour.alias_nonempty. Each charge sum is realized by one
mode. No interpretation of its individual share as an observation is required. -/
theorem seed_agrees (c : ℝ) : Agrees Row.edition1 (seed c) ∧ CommonSpeed (seed c) := by
  have hSpacing : Obs.spacing (seed c) = 529 / 100 := by
    change π * exp (c - (c + log (π / (529 / 100)))) = _
    rw [show c - (c + log (π / (529 / 100))) = -log (π / (529 / 100)) by ring,
      Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  constructor
  · intro r
    cases r with
    | anchor a =>
      change Obs.anchor a (seed c) = Row.anchorValue a
      rw [anchor_readings]
      cases a <;> simp [seed]
    | window s =>
      intro lu h
      change Row.mesonWindow s = some lu at h
      rw [hSpacing]
      cases s <;> simp [Row.mesonWindow] at h <;> subst lu <;> norm_num [seed]
    | charge w =>
      intro q h
      change some (Row.rosterQ w) = some q at h
      cases Option.some.inj h
      simpa [seed] using (hasSum_ite_eq (0 : ℕ) (Row.rosterQ w : ℝ))
    | spin w =>
      intro j h
      change Row.measuredTwiceSpin w = some j at h
      simp [seed, h]
    | restEnergy w =>
      intro e h
      cases h
  · simp [CommonSpeed, seed]

/-- D,E. Even the augmented agreement predicate is nonempty for every chosen C and
every set of nonnegative floor numerators. The stores in this witness reach the
individual bounds. Its experimental domain is exactly the rows present in edition 1. -/
theorem onFile_nonempty (c : ℝ) (K : Whole → Store → ℝ) :
    ∃ θ, θ.c .C = c ∧ Agrees Row.edition1 θ ∧ CommonSpeed θ ∧ Floors K θ := by
  let base := seed c
  let θ : Theta := { base with storeEnergy := fun w s => K w s / exp (logSize base s) }
  refine ⟨θ, rfl, ?_, (seed_agrees c).2, fun _ _ => le_rfl⟩
  intro r
  cases r with
  | anchor a => exact (seed_agrees c).1 (.anchor a)
  | window s => exact (seed_agrees c).1 (.window s)
  | charge w => exact (seed_agrees c).1 (.charge w)
  | spin w => exact (seed_agrees c).1 (.spin w)
  | restEnergy w => intro e h; cases h

/-- D. The finite shared-size witness can satisfy all four meson windows at once.
On MX-P05 (IMPORT) and MX-P06 (UNTRACED) multiply every gap by the same integer N.
The floor proof needs only the tagged costs and the stated domain of the rest totals. -/
theorem shared_sizes_with_windows {W : Type*} [Finite W]
    (K : W → Store → ℝ) (r : Store → ℝ) (D : W → ℝ) (cNs : ℝ)
    (hK : ∀ w s, 0 ≤ K w s) (hr : ∀ s, 0 < r s) (hD : ∀ w, 0 ≤ D w)
    (hNull : ∀ w, D w = 0 → ∀ s, K w s = 0)
    (hWindows : Patterns.Finite.Flavour.passes (π * cNs / r .flavour)) :
    ∃ N : ℕ, 0 < N ∧ Patterns.Finite.Flavour.passes (π * cNs / (N * r .flavour)) ∧
      ∀ w, ∃ (e : Store → ℝ) (b : ℝ), (∀ s, K w s / (N * r s) ≤ e s) ∧
        0 ≤ b ∧ D w = (∑ s, e s) + b := by
  obtain ⟨N, hN, hBudget⟩ := shared_sizes K r D hK hr hD hNull
  refine ⟨N, hN, ?_, hBudget⟩
  rw [show π * cNs / (N * r .flavour) = (π * cNs / r .flavour) / N by ring]
  refine ⟨div_pos hWindows.1 (by exact_mod_cast hN), ?_⟩
  intro i
  obtain ⟨d, hd, hwin⟩ := hWindows.2 i
  exact ⟨N * d, Nat.mul_pos hN hd, by
    rwa [Patterns.Finite.Flavour.dilation_preserves_rates _ _ _ hN]⟩

end InternalWaveSpeed
