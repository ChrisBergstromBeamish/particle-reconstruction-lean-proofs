import Quarks.Up.Inertia

/-! Reviewer's scratch checks for QS-07 (not a library file). -/

open Quarks.Core.Types.Inertia

/-- R2: the reused shared step already states (V1) for a velocity in any real normed space. -/
example {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L0 : W → ℝ) (D : W →L[ℝ] ℝ) (ydot : W)
    {q : ℝ} (hq : q ≠ 0) (hL : HasFDerivAt L0 D ((1 / q) • ydot)) :
    HasDerivAt (fun q => q * L0 ((1 / q) • ydot)) (L0 ((1 / q) • ydot) - D ((1 / q) • ydot)) q :=
  Pilot.R.Cent.centre_deriv L0 D ydot hq hL

/-- R3: with one store `E₂` off the centre clock (the first trial expression), `k H` reads `E₁ + k E₂`. -/
example (E₁ E₂ : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    clockRate V C * (centreEnergy E₁ V C + E₂) = E₁ + clockRate V C * E₂ := by
  have hk := Quarks.Up.Inertia.Lemma.clock_pos hC hV
  unfold centreEnergy
  field_simp

/-- R3: the impulse pair reads the carried `E₁` with the off-clock store present (it cancels from `W`). -/
example (E₁ E₂ : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    2 * E₁ * ((centreEnergy E₁ V C + E₂) - (centreEnergy E₁ 0 C + E₂)) +
        ((centreEnergy E₁ V C + E₂) - (centreEnergy E₁ 0 C + E₂)) ^ 2 -
        C ^ 2 * centreMomentum E₁ V C ^ 2 = 0 := by
  have h := (Quarks.Up.Inertia.Lemma.impulse_reading E₁ hC hV).1
  linear_combination h

/-- R4: the fixed-momentum mixed response (I-in V1): `∂H/∂E₀ = E₀/H` and `∂²H/∂E₀² = C²P²/H³`
for `H = √(E₀² + C²P²)`, at `H > 0`. -/
example (P C E₀ : ℝ) (hH : 0 < E₀ ^ 2 + C ^ 2 * P ^ 2) :
    HasDerivAt (fun e => √(e ^ 2 + C ^ 2 * P ^ 2)) (E₀ / √(E₀ ^ 2 + C ^ 2 * P ^ 2)) E₀ := by
  have h := ((hasDerivAt_pow 2 E₀).add_const (C ^ 2 * P ^ 2)).sqrt hH.ne'
  convert h using 1
  push_cast
  field_simp
