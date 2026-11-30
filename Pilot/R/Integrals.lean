import Mathlib

/-!
# Pilot.R.Integrals: integral identities on the loop and the two cycle actions (track R, 29 November 2026)

Faithful statements and closures for `C.SPECT.twosquares` (C358-361), `I.OWNER.coherent` (I341-343) and
`I.MODE.cycles` (I379). The audit found the first two proved only as pointwise identities of the integrands; here
they are the identities of the integrals, on the source's whole energy domain (square-integrable data on the loop,
normalized measure `dμ = dθ/(2π)`), written once as one shared step (`avg_quad`).
-/

open Real Set MeasureTheory

namespace Pilot.R.Int

/-- The normalized loop average `∫ f dμ`, `dμ = dθ/(2π)` on `[0, 2π]`. -/
noncomputable def avg (f : ℝ → ℝ) : ℝ := 1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), f θ

/-- The loop measure. -/
noncomputable abbrev μK : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

lemma ii_of_integrable {f : ℝ → ℝ} (h : Integrable f μK) : IntervalIntegrable f volume 0 (2 * π) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2 h

/-- The shared step: the average of a quadratic expression in two square-integrable functions is the same
expression in the three averages `⟨f²⟩, ⟨fg⟩, ⟨g²⟩`. -/
lemma avg_quad {f g : ℝ → ℝ} (hf : MemLp f 2 μK) (hg : MemLp g 2 μK) (a b c : ℝ) :
    avg (fun θ => a * f θ ^ 2 + b * (f θ * g θ) + c * g θ ^ 2) =
      a * avg (fun θ => f θ ^ 2) + b * avg (fun θ => f θ * g θ) + c * avg (fun θ => g θ ^ 2) := by
  have i1 : IntervalIntegrable (fun θ => f θ ^ 2) volume 0 (2 * π) := ii_of_integrable hf.integrable_sq
  have i2 : IntervalIntegrable (fun θ => f θ * g θ) volume 0 (2 * π) :=
    ii_of_integrable (hf.integrable_mul hg)
  have i3 : IntervalIntegrable (fun θ => g θ ^ 2) volume 0 (2 * π) := ii_of_integrable hg.integrable_sq
  unfold avg
  beta_reduce
  rw [intervalIntegral.integral_add ((i1.const_mul a).add (i2.const_mul b)) (i3.const_mul c),
    intervalIntegral.integral_add (i1.const_mul a) (i2.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

lemma avg_nonneg_sq (f : ℝ → ℝ) : 0 ≤ avg (fun θ => f θ ^ 2) := by
  unfold avg
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by positivity) (fun θ _ => sq_nonneg _))

end Pilot.R.Int

open Pilot.R.Int

/-- **Faithful statement of `C.SPECT.twosquares`** (C358-361). Source: "Expanding two squares gives
`E_± = (M/4)∫(p ∓ νw_θ)²dμ`, `E = E₊ + E₋`, `νJ = E₊ − E₋`", with `E = (M/2)∫(p² + ν²w_θ²)dμ`,
`J = −M∫pw_θdμ` (C352) on the data space `H¹_tw × L²_tw` (C321). For every square-integrable velocity `p` and
gradient `w_θ` on the loop: the two identities of the integrals, the nonnegativity of `E_±` for `M ≥ 0`, and with
it the bound `E ≥ |νJ|` on the whole function space. Audit (LEAN-3, M): "Source: E±=(M/4)∫(p∓νw_θ)²dμ. Lean: E± are
modal half-sums by definition. The function-level identity (needs no Fourier analysis) is absent, and no Targets
goal records it." The Form is C0's (CC-P01/P02, **UNTRACED**). -/
def Pilot.Faithful.C_SPECT_twosquares : Prop :=
  ∀ (M ν : ℝ) (p wθ : ℝ → ℝ), MemLp p 2 μK → MemLp wθ 2 μK →
    M / 2 * avg (fun θ => p θ ^ 2 + ν ^ 2 * wθ θ ^ 2) =
        M / 4 * avg (fun θ => (p θ - ν * wθ θ) ^ 2) + M / 4 * avg (fun θ => (p θ + ν * wθ θ) ^ 2) ∧
    ν * (-M * avg (fun θ => p θ * wθ θ)) =
        M / 4 * avg (fun θ => (p θ - ν * wθ θ) ^ 2) - M / 4 * avg (fun θ => (p θ + ν * wθ θ) ^ 2) ∧
    (0 ≤ M → 0 ≤ M / 4 * avg (fun θ => (p θ - ν * wθ θ) ^ 2) ∧
      0 ≤ M / 4 * avg (fun θ => (p θ + ν * wθ θ) ^ 2) ∧
      |ν * (-M * avg (fun θ => p θ * wθ θ))| ≤ M / 2 * avg (fun θ => p θ ^ 2 + ν ^ 2 * wθ θ ^ 2))

theorem Pilot.Closed.C_SPECT_twosquares : Pilot.Faithful.C_SPECT_twosquares := by
  intro M ν p wθ hp hw
  have eE : avg (fun θ => p θ ^ 2 + ν ^ 2 * wθ θ ^ 2) =
      avg (fun θ => p θ ^ 2) + ν ^ 2 * avg (fun θ => wθ θ ^ 2) := by
    have := avg_quad hp hw 1 0 (ν ^ 2)
    rw [show (fun θ => 1 * p θ ^ 2 + 0 * (p θ * wθ θ) + ν ^ 2 * wθ θ ^ 2) =
      fun θ => p θ ^ 2 + ν ^ 2 * wθ θ ^ 2 by funext θ; ring] at this
    rw [this]; ring
  have eP : avg (fun θ => (p θ - ν * wθ θ) ^ 2) =
      avg (fun θ => p θ ^ 2) - 2 * ν * avg (fun θ => p θ * wθ θ) + ν ^ 2 * avg (fun θ => wθ θ ^ 2) := by
    have := avg_quad hp hw 1 (-2 * ν) (ν ^ 2)
    rw [show (fun θ => 1 * p θ ^ 2 + -2 * ν * (p θ * wθ θ) + ν ^ 2 * wθ θ ^ 2) =
      fun θ => (p θ - ν * wθ θ) ^ 2 by funext θ; ring] at this
    rw [this]; ring
  have eM : avg (fun θ => (p θ + ν * wθ θ) ^ 2) =
      avg (fun θ => p θ ^ 2) + 2 * ν * avg (fun θ => p θ * wθ θ) + ν ^ 2 * avg (fun θ => wθ θ ^ 2) := by
    have := avg_quad hp hw 1 (2 * ν) (ν ^ 2)
    rw [show (fun θ => 1 * p θ ^ 2 + 2 * ν * (p θ * wθ θ) + ν ^ 2 * wθ θ ^ 2) =
      fun θ => (p θ + ν * wθ θ) ^ 2 by funext θ; ring] at this
    rw [this]; ring
  have n1 := avg_nonneg_sq (fun θ => p θ - ν * wθ θ)
  have n2 := avg_nonneg_sq (fun θ => p θ + ν * wθ θ)
  refine ⟨by rw [eE, eP, eM]; ring, by rw [eP, eM]; ring, fun hM => ⟨by positivity, by positivity, ?_⟩⟩
  have hsum : M / 2 * avg (fun θ => p θ ^ 2 + ν ^ 2 * wθ θ ^ 2) =
      M / 4 * avg (fun θ => (p θ - ν * wθ θ) ^ 2) + M / 4 * avg (fun θ => (p θ + ν * wθ θ) ^ 2) := by
    rw [eE, eP, eM]; ring
  have hdiff : ν * (-M * avg (fun θ => p θ * wθ θ)) =
      M / 4 * avg (fun θ => (p θ - ν * wθ θ) ^ 2) - M / 4 * avg (fun θ => (p θ + ν * wθ θ) ^ 2) := by
    rw [eP, eM]; ring
  have a1 : 0 ≤ M / 4 * avg (fun θ => (p θ - ν * wθ θ) ^ 2) := by positivity
  have a2 : 0 ≤ M / 4 * avg (fun θ => (p θ + ν * wθ θ) ^ 2) := by positivity
  rw [hdiff, hsum, abs_le]
  constructor <;> linarith

/-- **Faithful statement of `I.OWNER.coherent`** (I341-343). Source: "Two coherent contributions on the same
inertia circle instead give `E_*[u + w] = E_*[u] + E_*[w] + κ∫(u_τw_τ + ν_I²u_θw_θ)dμ`. In particular
`E_*[2u] = 4E_*[u]`." The energy `E_* = (κ/2)∫(u_τ² + ν_I²u_θ²)dμ` (I297) as a functional of the data
`(u_τ, u_θ)` on the energy domain (square-integrable on the circle; the data of `u + w` are the sums): the integral
identity and the doubling. Audit (LEAN-3, M): "Source: integral identity E_*[u+w]=E_*[u]+E_*[w]+κ∫(u_τw_τ+ν²u_θw_θ)dμ.
Lean: the pointwise integrand identity only". The Form is I0's (IP1, IP2, IP4, **UNTRACED**). -/
def Pilot.Faithful.I_OWNER_coherent : Prop :=
  ∀ (κ ν : ℝ) (uτ uθ wτ wθ : ℝ → ℝ), MemLp uτ 2 μK → MemLp uθ 2 μK → MemLp wτ 2 μK → MemLp wθ 2 μK →
    κ / 2 * avg (fun θ => (uτ θ + wτ θ) ^ 2 + ν ^ 2 * (uθ θ + wθ θ) ^ 2) =
      κ / 2 * avg (fun θ => uτ θ ^ 2 + ν ^ 2 * uθ θ ^ 2) + κ / 2 * avg (fun θ => wτ θ ^ 2 + ν ^ 2 * wθ θ ^ 2) +
        κ * avg (fun θ => uτ θ * wτ θ + ν ^ 2 * (uθ θ * wθ θ)) ∧
    κ / 2 * avg (fun θ => (2 * uτ θ) ^ 2 + ν ^ 2 * (2 * uθ θ) ^ 2) =
      4 * (κ / 2 * avg (fun θ => uτ θ ^ 2 + ν ^ 2 * uθ θ ^ 2))

theorem Pilot.Closed.I_OWNER_coherent : Pilot.Faithful.I_OWNER_coherent := by
  intro κ ν uτ uθ wτ wθ h1 h2 h3 h4
  have i11 : IntervalIntegrable (fun θ => uτ θ ^ 2) volume 0 (2 * π) := ii_of_integrable h1.integrable_sq
  have i22 : IntervalIntegrable (fun θ => uθ θ ^ 2) volume 0 (2 * π) := ii_of_integrable h2.integrable_sq
  have i33 : IntervalIntegrable (fun θ => wτ θ ^ 2) volume 0 (2 * π) := ii_of_integrable h3.integrable_sq
  have i44 : IntervalIntegrable (fun θ => wθ θ ^ 2) volume 0 (2 * π) := ii_of_integrable h4.integrable_sq
  have i13 : IntervalIntegrable (fun θ => uτ θ * wτ θ) volume 0 (2 * π) :=
    ii_of_integrable (h1.integrable_mul h3)
  have i24 : IntervalIntegrable (fun θ => uθ θ * wθ θ) volume 0 (2 * π) :=
    ii_of_integrable (h2.integrable_mul h4)
  have lin : ∀ (a b c d e f : ℝ), avg (fun θ => a * uτ θ ^ 2 + b * wτ θ ^ 2 + c * (uτ θ * wτ θ) +
      d * uθ θ ^ 2 + e * wθ θ ^ 2 + f * (uθ θ * wθ θ)) =
      a * avg (fun θ => uτ θ ^ 2) + b * avg (fun θ => wτ θ ^ 2) + c * avg (fun θ => uτ θ * wτ θ) +
        d * avg (fun θ => uθ θ ^ 2) + e * avg (fun θ => wθ θ ^ 2) + f * avg (fun θ => uθ θ * wθ θ) := by
    intro a b c d e f
    unfold avg
    beta_reduce
    rw [intervalIntegral.integral_add (((((i11.const_mul a).add (i33.const_mul b)).add (i13.const_mul c)).add
        (i22.const_mul d)).add (i44.const_mul e)) (i24.const_mul f),
      intervalIntegral.integral_add ((((i11.const_mul a).add (i33.const_mul b)).add (i13.const_mul c)).add
        (i22.const_mul d)) (i44.const_mul e),
      intervalIntegral.integral_add (((i11.const_mul a).add (i33.const_mul b)).add (i13.const_mul c))
        (i22.const_mul d),
      intervalIntegral.integral_add ((i11.const_mul a).add (i33.const_mul b)) (i13.const_mul c),
      intervalIntegral.integral_add (i11.const_mul a) (i33.const_mul b)]
    simp only [intervalIntegral.integral_const_mul]
    ring
  have L1 := lin 1 1 2 (ν ^ 2) (ν ^ 2) (2 * ν ^ 2)
  have L2 := lin 1 0 0 (ν ^ 2) 0 0
  have L3 := lin 0 1 0 0 (ν ^ 2) 0
  have L4 := lin 0 0 1 0 0 (ν ^ 2)
  have L5 := lin 4 0 0 (4 * ν ^ 2) 0 0
  have e1 : (fun θ => (uτ θ + wτ θ) ^ 2 + ν ^ 2 * (uθ θ + wθ θ) ^ 2) = fun θ => 1 * uτ θ ^ 2 + 1 * wτ θ ^ 2 +
      2 * (uτ θ * wτ θ) + ν ^ 2 * uθ θ ^ 2 + ν ^ 2 * wθ θ ^ 2 + 2 * ν ^ 2 * (uθ θ * wθ θ) := by
    funext θ; ring
  have e2 : (fun θ => uτ θ ^ 2 + ν ^ 2 * uθ θ ^ 2) = fun θ => 1 * uτ θ ^ 2 + 0 * wτ θ ^ 2 +
      0 * (uτ θ * wτ θ) + ν ^ 2 * uθ θ ^ 2 + 0 * wθ θ ^ 2 + 0 * (uθ θ * wθ θ) := by funext θ; ring
  have e3 : (fun θ => wτ θ ^ 2 + ν ^ 2 * wθ θ ^ 2) = fun θ => 0 * uτ θ ^ 2 + 1 * wτ θ ^ 2 +
      0 * (uτ θ * wτ θ) + 0 * uθ θ ^ 2 + ν ^ 2 * wθ θ ^ 2 + 0 * (uθ θ * wθ θ) := by funext θ; ring
  have e4 : (fun θ => uτ θ * wτ θ + ν ^ 2 * (uθ θ * wθ θ)) = fun θ => 0 * uτ θ ^ 2 + 0 * wτ θ ^ 2 +
      1 * (uτ θ * wτ θ) + 0 * uθ θ ^ 2 + 0 * wθ θ ^ 2 + ν ^ 2 * (uθ θ * wθ θ) := by funext θ; ring
  have e5 : (fun θ => (2 * uτ θ) ^ 2 + ν ^ 2 * (2 * uθ θ) ^ 2) = fun θ => 4 * uτ θ ^ 2 + 0 * wτ θ ^ 2 +
      0 * (uτ θ * wτ θ) + 4 * ν ^ 2 * uθ θ ^ 2 + 0 * wθ θ ^ 2 + 0 * (uθ θ * wθ θ) := by funext θ; ring
  refine ⟨?_, ?_⟩
  · rw [e1, e2, e3, e4, L1, L2, L3, L4]; ring
  · rw [e5, e2, L5, L2]; ring

/-- **Faithful statement of `I.MODE.cycles`** (I379). Source: "For two occupied modes write `Q = Σ_j J_j`. A common
rotation of the canonical coefficients gives cycle action `Q`. Evolution for one period `2π/ν_I` instead gives
cycle action `E_*/ν_I = Σ_j n_jJ_j`, in both cases after division by `2π`. With `J₁ = s/2, J₂ = s/4`, the results
are `3s/4` and `s` for the very same returning wave." For two occupied modes `z_j = A_j cos D_j`,
`p_j = −κA_jω_j sin D_j`, `ω_j = n_jν_I` (I302-305), with `J_j = κA_j²ω_j/2` (equation (1)): the action
`(1/2π)∮Σ_jp_j dz_j` of the common rotation `D_j = θ + δ_j`, `θ ∈ [0, 2π]`, is `Σ_jJ_j`; that of one period of the
free evolution `D_j = ω_jt + δ_j`, `t ∈ [0, 2π/ν_I]`, is `Σ_jn_jJ_j = E_*/ν_I`; and on `n = (1, 2)`,
`J = (s/2, s/4)` the two are `3s/4` and `s`. Audit (LEAN-3, M): "Lean proves s/2+s/4=3s/4 and s/2+2(s/4)=s only;
the two cycle actions (common rotation ΣJ_j; one period E_*/ν_I=Σn_jJ_j) of one wave are not formalized". -/
def Pilot.Faithful.I_MODE_cycles : Prop :=
  ∀ (κ ν : ℝ) (A δ : Fin 2 → ℝ) (nm : Fin 2 → ℕ), 0 < ν → (∀ j, 1 ≤ nm j) →
    (∀ j θ, HasDerivAt (fun θ => A j * Real.cos (θ + δ j)) (-(A j) * Real.sin (θ + δ j)) θ) ∧
    (∀ j t, HasDerivAt (fun t => A j * Real.cos (nm j * ν * t + δ j))
      (-(A j) * (nm j * ν) * Real.sin (nm j * ν * t + δ j)) t) ∧
    1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), ∑ j, (-κ * A j * (nm j * ν) * Real.sin (θ + δ j)) *
        (-(A j) * Real.sin (θ + δ j)) = ∑ j, κ * A j ^ 2 * (nm j * ν) / 2 ∧
    1 / (2 * π) * ∫ t in (0:ℝ)..(2 * π / ν), ∑ j, (-κ * A j * (nm j * ν) * Real.sin (nm j * ν * t + δ j)) *
        (-(A j) * (nm j * ν) * Real.sin (nm j * ν * t + δ j)) = ∑ j, (nm j : ℝ) * (κ * A j ^ 2 * (nm j * ν) / 2) ∧
    ∑ j, (nm j : ℝ) * (κ * A j ^ 2 * (nm j * ν) / 2) = (∑ j, κ * A j ^ 2 * (nm j * ν) ^ 2 / 2) / ν ∧
    (∀ s : ℝ, nm 0 = 1 → nm 1 = 2 → κ * A 0 ^ 2 * (nm 0 * ν) / 2 = s / 2 →
      κ * A 1 ^ 2 * (nm 1 * ν) / 2 = s / 4 →
      ∑ j, κ * A j ^ 2 * (nm j * ν) / 2 = 3 * s / 4 ∧ ∑ j, (nm j : ℝ) * (κ * A j ^ 2 * (nm j * ν) / 2) = s)

namespace Pilot.R.Int

lemma int_sin_sq_shift (δ : ℝ) : ∫ θ in (0:ℝ)..(2 * π), Real.sin (θ + δ) ^ 2 = π := by
  rw [intervalIntegral.integral_comp_add_right (fun x => Real.sin x ^ 2) δ, integral_sin_sq]
  rw [show 2 * π + δ = δ + (1 : ℕ) * (2 * π) by push_cast; ring, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi]
  ring

lemma int_sin_sq_period {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    ∫ t in (0:ℝ)..(2 * π / ν), Real.sin (n * ν * t + δ) ^ 2 = π / ν := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : (n : ℝ) * ν ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_add (fun x => Real.sin x ^ 2) hc δ, integral_sin_sq]
  rw [show (n : ℝ) * ν * (2 * π / ν) + δ = δ + n * (2 * π) by field_simp; ring,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, smul_eq_mul]
  field_simp
  ring

end Pilot.R.Int

theorem Pilot.Closed.I_MODE_cycles : Pilot.Faithful.I_MODE_cycles := by
  intro κ ν A δ nm hν hn
  refine ⟨fun j θ => ?_, fun j t => ?_, ?_, ?_, ?_, fun s h0 h1 hJ0 hJ1 => ?_⟩
  · have := ((hasDerivAt_id' θ).add_const (δ j)).cos.const_mul (A j)
    convert this using 1; ring
  · have := (((hasDerivAt_id' t).const_mul ((nm j : ℝ) * ν)).add_const (δ j)).cos.const_mul (A j)
    convert this using 1; ring
  · have hc : ∀ j, Continuous fun θ => (-κ * A j * (nm j * ν) * Real.sin (θ + δ j)) *
        (-(A j) * Real.sin (θ + δ j)) := fun j => by fun_prop
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : (fun θ => (-κ * A j * (nm j * ν) * Real.sin (θ + δ j)) * (-(A j) * Real.sin (θ + δ j))) =
        fun θ => κ * A j ^ 2 * (nm j * ν) * Real.sin (θ + δ j) ^ 2 := by funext θ; ring
    rw [e, intervalIntegral.integral_const_mul, int_sin_sq_shift]
    field_simp
  · have hc : ∀ j, Continuous fun t => (-κ * A j * (nm j * ν) * Real.sin (nm j * ν * t + δ j)) *
        (-(A j) * (nm j * ν) * Real.sin (nm j * ν * t + δ j)) := fun j => by fun_prop
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : (fun t => (-κ * A j * (nm j * ν) * Real.sin (nm j * ν * t + δ j)) *
        (-(A j) * (nm j * ν) * Real.sin (nm j * ν * t + δ j))) =
        fun t => κ * A j ^ 2 * (nm j * ν) ^ 2 * Real.sin (nm j * ν * t + δ j) ^ 2 := by funext t; ring
    rw [e, intervalIntegral.integral_const_mul, int_sin_sq_period (hn j) hν]
    field_simp
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    field_simp
  · simp only [Fin.sum_univ_two] at *
    rw [hJ0, hJ1, h0, h1]
    push_cast
    constructor <;> ring
