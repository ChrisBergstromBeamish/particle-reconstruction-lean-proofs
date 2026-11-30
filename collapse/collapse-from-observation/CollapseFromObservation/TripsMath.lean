import CollapseFromObservation.Admission

set_option linter.style.header false

/-!
# TRIP-1, Part A: the sum over trips (mathematics)

TRIP-1, 30 November 2026. The author's answer to the question why a complete wave must pass the
whole-turn test (msg_855, HINT): "If it's not a proper stanging wave, then you have constructive
and destructive interference. The wave function can't exist."

This module proves the mathematics that Parts B to D use. It states no physics premise.

If every trip round a closed turn multiplies the contribution by the same number `u` of size one,
the contributions of the trips `0, 1, …, N − 1` are `1, u, u², …, u^{N−1}` times the first one.

* With `u = 1` every trip adds in step: the sum over `N` trips is `N` and every average is `1`
  (`geomSum_one`, `geomAvg_one`).
* With `u ≠ 1` the trips cancel: every partial sum is bounded by `2 / ‖u − 1‖`
  (`norm_geomSum_le`), so the averages tend to `0` (`tendsto_geomAvg_zero`).
* The dichotomy needs no averaging prescription: the partial sums are bounded exactly when `u ≠ 1`
  (`geomSum_bounded_iff`), and the attenuated normalized average `(1 − ρ) ∑ ρⁿ uⁿ` tends to the
  same limit as `ρ → 1` from below (`tendsto_abelValue`). The run AP1 named the prescription as a
  free choice (PAP1-10, UNTRACED; its page 7: "No supplied observation chooses either physical
  prescription"). Reading the bounded case as "nothing is left" is a reading relative to the number
  of trips: without the normalizing factor the attenuated sum tends to `(1 − u)⁻¹ ≠ 0`
  (`tendsto_abelUnnormalized`). Part B names that reading as a premise (EXIST-READING).
* With loss per trip, `‖u‖ < 1`, the averages tend to `0` whatever the phase
  (`tendsto_geomAvg_zero_of_norm_lt_one`).
* Trips are counted in one sense, `n ≥ 0`. For `‖u‖ = 1` the two-sided sum over `|n| < N` is the
  one-sided sum plus its conjugate minus `1` (`u⁻ⁿ = conj(uⁿ)`), so it has the same dichotomy.

**Part A in the task's form.** For real `x`, with `tripAvg x N = (1/N) ∑_{n<N} e^{2πinx}`:
* if `x` is an integer, `tripAvg x N = 1` for every `N ≥ 1` (`tripAvg_of_int`);
* if `x` is not an integer, `‖∑_{n<N} e^{2πinx}‖ ≤ 1/|sin(πx)|` for every `N`
  (`norm_tripSum_le`) and `tripAvg x N → 0` (`tendsto_tripAvg_zero`).
`tendsto_tripAvg` states both at once, and `tripAvg_limit_ne_zero_iff` states the form Part B uses:
the averages have a nonzero limit exactly when `x` is an integer.

These are the formulas (7.1) to (7.3) of the run AP1 (page 7, "Every return on the circle"),
proved here with `χ = 2πx`; the bound `1/|sin(πx)|` is AP1's `2/((N+1)|1 − e^{iχ}|)` times `N+1`.
-/

open Finset Filter Topology Real

namespace CollapseFromObservation.Trips

open CollapseFromObservation

/-! ### One multiplier per trip -/

/-- The sum of the contributions of the first `N` trips, when each trip multiplies the contribution
by `u`: `∑_{n<N} uⁿ`. Mathematics. -/
noncomputable def geomSum (u : ℂ) (N : ℕ) : ℂ := ∑ n ∈ range N, u ^ n

/-- The average over the first `N` trips, `(1/N) ∑_{n<N} uⁿ` (`0` at `N = 0`). Mathematics. -/
noncomputable def geomAvg (u : ℂ) (N : ℕ) : ℂ := geomSum u N / N

theorem geomSum_one (N : ℕ) : geomSum 1 N = N := by
  simp [geomSum]

/-- **Trips in step.** With `u = 1` every average over `N ≥ 1` trips is `1`. -/
theorem geomAvg_one {N : ℕ} (hN : 0 < N) : geomAvg 1 N = 1 := by
  unfold geomAvg
  rw [geomSum_one]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  exact div_self this

/-- **Trips out of step: every partial sum is bounded.** For `‖u‖ = 1` and `u ≠ 1`,
`‖∑_{n<N} uⁿ‖ ≤ 2/‖u − 1‖` for every `N`. Mathematics. -/
theorem norm_geomSum_le {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) (N : ℕ) :
    ‖geomSum u N‖ ≤ 2 / ‖u - 1‖ := by
  unfold geomSum
  rw [geom_sum_eq h1, norm_div]
  have hpos : 0 < ‖u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  apply div_le_div_of_nonneg_right _ hpos.le
  calc ‖u ^ N - 1‖ ≤ ‖u ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hu, one_pow, norm_one]; norm_num

/-- **Trips out of step: the averages tend to zero.** Mathematics. -/
theorem tendsto_geomAvg_zero {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) :
    Tendsto (geomAvg u) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖u - 1‖))
  unfold geomAvg
  rw [norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast hpos
    exact div_le_div_of_nonneg_right (norm_geomSum_le hu h1 N) hN.le

/-- **Trips in step: the averages tend to one.** -/
theorem tendsto_geomAvg_one : Tendsto (geomAvg 1) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  exact ⟨1, fun N hN => (geomAvg_one hN).symm⟩

/-- **The two cases at once.** For `‖u‖ = 1`, the averages tend to `1` if `u = 1` and to `0`
otherwise. Mathematics. -/
theorem tendsto_geomAvg {u : ℂ} (hu : ‖u‖ = 1) :
    Tendsto (geomAvg u) atTop (𝓝 (if u = 1 then 1 else 0)) := by
  split_ifs with h
  · subst h; exact tendsto_geomAvg_one
  · exact tendsto_geomAvg_zero hu h

/-- **The averages have a nonzero limit exactly when every trip is in step.** For `‖u‖ = 1`:
`(∃ w ≠ 0, (1/N) ∑_{n<N} uⁿ → w) ↔ u = 1`. Mathematics. -/
theorem geomAvg_limit_ne_zero_iff {u : ℂ} (hu : ‖u‖ = 1) :
    (∃ w : ℂ, w ≠ 0 ∧ Tendsto (geomAvg u) atTop (𝓝 w)) ↔ u = 1 := by
  constructor
  · rintro ⟨w, hw, ht⟩
    by_contra h1
    exact hw (tendsto_nhds_unique ht (tendsto_geomAvg_zero hu h1))
  · rintro rfl
    exact ⟨1, one_ne_zero, tendsto_geomAvg_one⟩

/-- **No prescription needed: bounded exactly when out of step.** For `‖u‖ = 1`, the partial sums
`∑_{n<N} uⁿ` are bounded in `N` exactly when `u ≠ 1`; in step they are `N`, without bound.
Mathematics. -/
theorem geomSum_bounded_iff {u : ℂ} (hu : ‖u‖ = 1) :
    (∃ C : ℝ, ∀ N, ‖geomSum u N‖ ≤ C) ↔ u ≠ 1 := by
  constructor
  · rintro ⟨C, hC⟩ rfl
    obtain ⟨N, hN⟩ := exists_nat_gt C
    have h := hC N
    rw [geomSum_one, Complex.norm_natCast] at h
    linarith
  · intro h1
    exact ⟨2 / ‖u - 1‖, norm_geomSum_le hu h1⟩

/-! ### The attenuated average (a second prescription) -/

/-- The attenuated, normalized sum over every trip, `(1 − ρ) ∑_{n ≥ 0} ρⁿ uⁿ`, in closed form. -/
noncomputable def abelValue (u : ℂ) (ρ : ℝ) : ℂ := ((1 - ρ : ℝ) : ℂ) / (1 - (ρ : ℂ) * u)

/-- For `0 ≤ ρ < 1` and `‖u‖ = 1`, the attenuated normalized sum over every trip converges to
`abelValue u ρ`. Mathematics. -/
theorem hasSum_abel {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℕ => ((1 - ρ : ℝ) : ℂ) * ((ρ : ℂ) * u) ^ n) (abelValue u ρ) := by
  have hn : ‖(ρ : ℂ) * u‖ < 1 := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
    exact h1
  have h := (hasSum_geometric_of_norm_lt_one hn).mul_left ((1 - ρ : ℝ) : ℂ)
  unfold abelValue
  rw [div_eq_mul_inv]
  exact h

/-- **The second prescription gives the same verdict.** For `‖u‖ = 1`, as `ρ → 1` from below the
attenuated normalized sum tends to `1` if `u = 1` and to `0` otherwise. Mathematics. -/
theorem tendsto_abelValue {u : ℂ} (hu : ‖u‖ = 1) :
    Tendsto (abelValue u) (𝓝[<] 1) (𝓝 (if u = 1 then 1 else 0)) := by
  split_ifs with h
  · subst h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hne : (1 : ℂ) - (ρ : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      intro h'
      have : (1 : ℝ) = ρ := by exact_mod_cast h'
      exact (ne_of_lt (Set.mem_Iio.mp hρ)) this.symm
    simp only [abelValue, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    exact (div_self hne).symm
  · have hden : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have h1 : Tendsto (fun ρ : ℝ => ((1 - ρ : ℝ) : ℂ)) (𝓝 1) (𝓝 0) := by
      have hc : Continuous (fun ρ : ℝ => ((1 - ρ : ℝ) : ℂ)) := by fun_prop
      simpa using hc.tendsto 1
    have h2 : Tendsto (fun ρ : ℝ => (1 : ℂ) - (ρ : ℂ) * u) (𝓝 1) (𝓝 (1 - u)) := by
      have hc : Continuous (fun ρ : ℝ => (1 : ℂ) - (ρ : ℂ) * u) := by fun_prop
      simpa using hc.tendsto 1
    have h3 := h1.div h2 hden
    rw [zero_div] at h3
    exact h3.mono_left nhdsWithin_le_nhds

/-- **The normalization matters** (AP1 page 7: "The prescription matters"). For `‖u‖ = 1` and
`u ≠ 1`, the attenuated sum over every trip without the normalizing factor, `∑ ρⁿuⁿ = (1 − ρu)⁻¹`,
tends to `(1 − u)⁻¹`, which is not zero, as `ρ → 1`. Read as "nonzero", that sum would pass every
`u`; the verdicts above rest on reading the out-of-step case relative to the number of trips.
Mathematics. -/
theorem tendsto_abelUnnormalized {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) :
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → HasSum (fun n : ℕ => ((ρ : ℂ) * u) ^ n) (1 - (ρ : ℂ) * u)⁻¹) ∧
      Tendsto (fun ρ : ℝ => (1 - (ρ : ℂ) * u)⁻¹) (𝓝[<] 1) (𝓝 (1 - u)⁻¹) ∧
      (1 - u)⁻¹ ≠ 0 := by
  have hden : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  refine ⟨fun ρ h0 hρ => ?_, ?_, inv_ne_zero hden⟩
  · have hn : ‖(ρ : ℂ) * u‖ < 1 := by
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
      exact hρ
    exact hasSum_geometric_of_norm_lt_one hn
  · have h2 : Tendsto (fun ρ : ℝ => (1 : ℂ) - (ρ : ℂ) * u) (𝓝 1) (𝓝 (1 - u)) := by
      have hc : Continuous (fun ρ : ℝ => (1 : ℂ) - (ρ : ℂ) * u) := by fun_prop
      simpa using hc.tendsto 1
    exact (h2.inv₀ hden).mono_left nhdsWithin_le_nhds

/-- For `‖u‖ ≤ 1` and `u ≠ 1`, every partial sum is bounded by `2/‖u − 1‖`. Mathematics. -/
theorem norm_geomSum_le_of_norm_le {u : ℂ} (hu : ‖u‖ ≤ 1) (h1 : u ≠ 1) (N : ℕ) :
    ‖geomSum u N‖ ≤ 2 / ‖u - 1‖ := by
  unfold geomSum
  rw [geom_sum_eq h1, norm_div]
  have hpos : 0 < ‖u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  apply div_le_div_of_nonneg_right _ hpos.le
  have hp : ‖u ^ N‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  calc ‖u ^ N - 1‖ ≤ ‖u ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

/-- **Trips that lose size leave nothing.** For `‖u‖ < 1` the averages over trips tend to zero,
whatever the phase of `u`. Mathematics. -/
theorem tendsto_geomAvg_zero_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    Tendsto (geomAvg u) atTop (𝓝 0) := by
  have h1 : u ≠ 1 := by rintro rfl; simp at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖u - 1‖))
  unfold geomAvg
  rw [norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast hpos
    exact div_le_div_of_nonneg_right (norm_geomSum_le_of_norm_le hu.le h1 N) hN.le

/-! ### Part A in the task's form: the multiplier `e^{2πix}` -/

/-- The multiplier of one trip whose phase is `2πx`: `e^{2πix}`. -/
noncomputable def turnFactor (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

/-- The sum `∑_{n<N} e^{2πinx}`. -/
noncomputable def tripSum (x : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ range N, Complex.exp (((2 * π * n * x : ℝ) : ℂ) * Complex.I)

/-- The average `(1/N) ∑_{n<N} e^{2πinx}` (`0` at `N = 0`). -/
noncomputable def tripAvg (x : ℝ) (N : ℕ) : ℂ := tripSum x N / N

theorem turnFactor_pow (x : ℝ) (n : ℕ) :
    turnFactor x ^ n = Complex.exp (((2 * π * n * x : ℝ) : ℂ) * Complex.I) := by
  unfold turnFactor
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem tripSum_eq (x : ℝ) (N : ℕ) : tripSum x N = geomSum (turnFactor x) N := by
  unfold tripSum geomSum
  exact Finset.sum_congr rfl fun n _ => (turnFactor_pow x n).symm

theorem tripAvg_eq (x : ℝ) (N : ℕ) : tripAvg x N = geomAvg (turnFactor x) N := by
  unfold tripAvg geomAvg
  rw [tripSum_eq]

theorem norm_turnFactor (x : ℝ) : ‖turnFactor x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The multiplier `e^{2πi Q/s}` is `1` exactly when the Granularity's whole-turn test `WholeTurn`
(module `Admission`) passes. -/
theorem turnFactor_div_eq_one_iff (s Q : ℝ) : turnFactor (Q / s) = 1 ↔ WholeTurn s Q := by
  unfold turnFactor WholeTurn
  rw [show 2 * π * (Q / s) = Q / s * (2 * π) by ring]

/-- `e^{2πix} = 1` exactly when `x` is an integer. Mathematics. -/
theorem turnFactor_eq_one_iff (x : ℝ) : turnFactor x = 1 ↔ ∃ m : ℤ, x = m := by
  have h := turnFactor_div_eq_one_iff 1 x
  rw [div_one] at h
  rw [h, wholeTurn_iff one_ne_zero]
  simp

/-- The chord from `e^{2πix}` to `1` has length `2|sin(πx)|`. Mathematics. -/
theorem norm_turnFactor_sub_one (x : ℝ) : ‖turnFactor x - 1‖ = 2 * |Real.sin (π * x)| := by
  unfold turnFactor
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * π * x / 2 = π * x by ring, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num

theorem sin_pi_mul_ne_zero_of_not_int {x : ℝ} (hx : ¬ ∃ m : ℤ, x = m) :
    Real.sin (π * x) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
  apply hx
  refine ⟨m, ?_⟩
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have : (m : ℝ) * π = x * π := by rw [hm]; ring
  exact (mul_right_cancel₀ hpi this).symm

/-- **Part A, integer case.** If `x` is an integer, every average over `N ≥ 1` trips is `1`. -/
theorem tripAvg_of_int {x : ℝ} (hx : ∃ m : ℤ, x = m) {N : ℕ} (hN : 0 < N) : tripAvg x N = 1 := by
  rw [tripAvg_eq, (turnFactor_eq_one_iff x).mpr hx]
  exact geomAvg_one hN

/-- **Part A, the bound.** If `x` is not an integer, every partial sum is bounded by
`1/|sin(πx)|`: `‖∑_{n<N} e^{2πinx}‖ ≤ 1/|sin(πx)|`. -/
theorem norm_tripSum_le {x : ℝ} (hx : ¬ ∃ m : ℤ, x = m) (N : ℕ) :
    ‖tripSum x N‖ ≤ 1 / |Real.sin (π * x)| := by
  have h1 : turnFactor x ≠ 1 := fun h => hx ((turnFactor_eq_one_iff x).mp h)
  rw [tripSum_eq]
  have hb := norm_geomSum_le (norm_turnFactor x) h1 N
  rw [norm_turnFactor_sub_one] at hb
  have hs : 0 < |Real.sin (π * x)| := abs_pos.mpr (sin_pi_mul_ne_zero_of_not_int hx)
  calc ‖geomSum (turnFactor x) N‖ ≤ 2 / (2 * |Real.sin (π * x)|) := hb
    _ = 1 / |Real.sin (π * x)| := by field_simp

/-- **Part A, non-integer case.** If `x` is not an integer, the averages tend to `0`. -/
theorem tendsto_tripAvg_zero {x : ℝ} (hx : ¬ ∃ m : ℤ, x = m) :
    Tendsto (tripAvg x) atTop (𝓝 0) := by
  have h1 : turnFactor x ≠ 1 := fun h => hx ((turnFactor_eq_one_iff x).mp h)
  have : tripAvg x = geomAvg (turnFactor x) := funext (tripAvg_eq x)
  rw [this]
  exact tendsto_geomAvg_zero (norm_turnFactor x) h1

/-- **Part A, both cases at once.** The averages tend to `1` if `x` is an integer and to `0`
otherwise. -/
theorem tendsto_tripAvg (x : ℝ) [Decidable (∃ m : ℤ, x = m)] :
    Tendsto (tripAvg x) atTop (𝓝 (if ∃ m : ℤ, x = m then 1 else 0)) := by
  split_ifs with hx
  · refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    exact ⟨1, fun N hN => (tripAvg_of_int hx hN).symm⟩
  · exact tendsto_tripAvg_zero hx

/-- **Part A, in the form Part B uses.** The averages `(1/N) ∑_{n<N} e^{2πinx}` have a nonzero
limit exactly when `x` is an integer. -/
theorem tripAvg_limit_ne_zero_iff (x : ℝ) :
    (∃ w : ℂ, w ≠ 0 ∧ Tendsto (tripAvg x) atTop (𝓝 w)) ↔ ∃ m : ℤ, x = m := by
  have : tripAvg x = geomAvg (turnFactor x) := funext (tripAvg_eq x)
  rw [this, geomAvg_limit_ne_zero_iff (norm_turnFactor x), turnFactor_eq_one_iff]

end CollapseFromObservation.Trips
