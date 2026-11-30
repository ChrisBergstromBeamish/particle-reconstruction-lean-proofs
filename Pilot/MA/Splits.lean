import Mathlib
import Patterns.Analysis.Targets
import Patterns.Analysis.Spectra
import Patterns.Analysis.IVP
import Pilot.MA.Shared
import Pilot.MA.Leaves

/-!
# Pilot.MA.Splits: the goals of agent B split in track MA (decomposition pilot, 29 November 2026)

Each `Pilot.Split.<goal>_split` assumes registered leaves only (all of kind M) and concludes the
frozen definition `Patterns.Analysis.Targets.<goal>` by name.  The proof of each split is the
part of the goal's argument that is done; the leaves are what is left, each with its estimate in
`Pilot.MA.Leaves`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped NNReal
open Pilot.MA.Shared

namespace Pilot.Split

/-- `W.TRACE.QCFIGE` at Q243-273 (F414): the energy of `C¹` fixed-end data equals its sine-mode
sum, given the completeness of the sine and cosine systems on `[0, L]`.  Done here: the
derivative's cosine coefficients are `((n+1)π/L) a_n` by integration by parts (the boundary terms
vanish at the fixed ends), the derivative has mean zero, and the two Parseval sums combine. -/
theorem electric_modal_identification_goal_split (hS : Pilot.Leaf.MA.sine_parseval)
    (hC : Pilot.Leaf.MA.cosine_parseval) :
    Patterns.Analysis.Targets.electric_modal_identification_goal := by
  intro L α v hL u₀ u₀' u₁ hu₀ hu₀' hu₁ h0 hL0
  have hmean : ∫ x in (0:ℝ)..L, u₀' x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu₀ x)
      (hu₀'.intervalIntegrable _ _), hL0, h0, sub_zero]
  have hs := hS L hL u₁ hu₁
  have hc := hC L hL u₀' hu₀' hmean
  have hibp : ∀ n : ℕ, ∫ x in (0:ℝ)..L, u₀' x * Real.cos (((n:ℝ) + 1) * π * x / L) =
      ((n:ℝ) + 1) * π / L * ∫ x in (0:ℝ)..L, u₀ x * Real.sin (((n:ℝ) + 1) * π * x / L) := by
    intro n
    set k := ((n:ℝ) + 1) * π with hk
    have hcos : ∀ x, HasDerivAt (fun x => Real.cos (k * x / L))
        (-Real.sin (k * x / L) * (k / L)) x := fun x => by
      have := (((hasDerivAt_id' x).const_mul k).div_const L).cos
      convert this using 1; ring
    have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
      (u := fun x => Real.cos (k * x / L)) (u' := fun x => -Real.sin (k * x / L) * (k / L))
      (v := u₀) (v' := u₀') (fun x _ => hcos x) (fun x _ => hu₀ x)
      ((by fun_prop : Continuous fun x => -Real.sin (k * x / L) * (k / L)).intervalIntegrable _ _)
      (hu₀'.intervalIntegrable _ _)
    rw [hL0, h0, mul_zero, mul_zero, sub_zero, zero_sub] at ibp
    have e1 : ∫ x in (0:ℝ)..L, u₀' x * Real.cos (k * x / L) =
        ∫ x in (0:ℝ)..L, Real.cos (k * x / L) * u₀' x := by
      congr 1; funext x; ring
    have e2 : ∫ x in (0:ℝ)..L, -Real.sin (k * x / L) * (k / L) * u₀ x =
        -(k / L * ∫ x in (0:ℝ)..L, u₀ x * Real.sin (k * x / L)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      congr 1; funext x; ring
    rw [e1, ibp, e2, neg_neg]
  have h := (hs.add (hc.mul_left (v ^ 2))).mul_left (α / 2)
  convert h using 1
  · funext n
    rw [hibp n]
    field_simp
    ring
  · rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x => u₁ x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => v ^ 2 * u₀' x ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]

end Pilot.Split

/-! Helper lemmas of the splits (mathematics; outside the `Pilot.Split` namespace, whose theorems
assume registered leaves only). -/
namespace Pilot.MA.Aux

lemma cmom_zero_left (L : ℝ) (k m : ℕ) : cmom L k 0 m = 0 := by simp [cmom]
lemma cmom_zero_right (L : ℝ) (k n : ℕ) : cmom L k n 0 = 0 := by simp [cmom]

/-- The inner series collapses to its diagonal term, and the diagonal term to `n = k`. -/
lemma readout_inner {v L : ℝ} (hL : 0 < L) (hv : 0 < v) (a₁ a₂ d₁ d₂ : ℕ → ℝ) {k : ℕ}
    (hk : 0 < k) (n : ℕ) :
    ∑' m : ℕ, cmom L k n m * Patterns.Analysis.Spectra.periodAverage v L
        (Patterns.Analysis.Spectra.cross a₁ a₂ d₁ d₂ v L n m) =
      if n = k then -(L / 4) * (Patterns.Analysis.Spectra.om v L k * (a₁ k * d₂ k - a₂ k * d₁ k))
      else 0 := by
  rw [tsum_eq_single n]
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [cmom_zero_left, (Nat.pos_iff_ne_zero.1 hk).symm]
    · rw [Patterns.Analysis.Spectra.periodAverage_cross hL hv a₁ a₂ d₁ d₂ hn hn]
      simp only [↓reduceIte]
      have hc : cmom L k n n = if k = n then -(L / 4) else 0 := by
        rw [← Patterns.Analysis.Spectra.cosine_moment_integral hL hk hn, cmom]
        congr 1; funext ξ; ring
      rw [hc]
      by_cases hkn : n = k
      · subst hkn; simp
      · simp [hkn, Ne.symm hkn]
  · intro m hmn
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [cmom_zero_left]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [cmom_zero_right]
    rw [Patterns.Analysis.Spectra.periodAverage_cross hL hv a₁ a₂ d₁ d₂ hn hm]
    simp [Ne.symm hmn]

/-- The propagated error of the pulse enclosure: `gronwallBound 0 (5/4) 10⁻¹⁵ π ≤ 4.4·10⁻¹⁴`. -/
lemma pulse_gronwall :
    gronwallBound 0 ((5 / 4 : ℝ≥0) : ℝ) (0 + 1 / 10 ^ 15) (π - 0) ≤ 44 / 10 ^ 15 := by
  rw [show ((5 / 4 : ℝ≥0) : ℝ) = 5 / 4 by norm_num, gronwallBound_of_K_ne_0 (by norm_num)]
  simp only [zero_mul, zero_add, sub_zero]
  have hpi : (5 / 4 : ℝ) * π ≤ 4 := by have := Real.pi_lt_d2; linarith
  have he1 := Real.exp_one_lt_d9
  have he4 : Real.exp 4 < 55 := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by
          gcongr
      _ < 55 := by norm_num
  have hexp : Real.exp (5 / 4 * π) ≤ 55 := (Real.exp_le_exp.2 hpi).trans he4.le
  have : 1 / 10 ^ 15 / (5 / 4) * (Real.exp (5 / 4 * π) - 1) ≤ 1 / 10 ^ 15 / (5 / 4) * (55 - 1) := by
    gcongr
  linarith

lemma abs_fst_le_dist {x y : ℝ × ℝ × ℝ} : |x.1 - y.1| ≤ dist x y := by
  rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _

lemma abs_snd_fst_le_dist {x y : ℝ × ℝ × ℝ} : |x.2.1 - y.2.1| ≤ dist x y := by
  rw [← Real.dist_eq, Prod.dist_eq, Prod.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)

lemma abs_snd_snd_le_dist {x y : ℝ × ℝ × ℝ} : |x.2.2 - y.2.2| ≤ dist x y := by
  rw [← Real.dist_eq, Prod.dist_eq, Prod.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

end Pilot.MA.Aux

namespace Pilot.Split

open Pilot.MA.Aux

/-- `Q.MOM`, Q342: the period average of the signed cosine moment is `−J_k/2` on finite-energy
modal data, given the interchange of the double series with the clock average.  Done here: the
termwise averages (certified `Spectra.periodAverage_cross`: distinct temporal frequencies are
orthogonal, the diagonal gives `ω_n(a₁d₂ − a₂d₁)_n`), the diagonal spatial coefficient (certified
`Spectra.cosine_moment_integral`: `−(L/4)δ_kn`), and the collapse of both series. -/
theorem signed_cosine_readout_finite_energy_goal_split (hR : Pilot.Leaf.MA.readout_interchange) :
    Patterns.Analysis.Targets.signed_cosine_readout_finite_energy_goal := by
  intro α v L hL hv a₁ a₂ d₁ d₂ hsum k hk
  dsimp only
  have hI := hR α v L hL hv a₁ a₂ d₁ d₂ hsum k hk
  change Patterns.Analysis.Spectra.periodAverage v L (fun τ => α * ∑' n : ℕ, ∑' m : ℕ,
      cmom L k n m * Patterns.Analysis.Spectra.cross a₁ a₂ d₁ d₂ v L n m τ) = _
  rw [hI]
  simp_rw [readout_inner hL hv a₁ a₂ d₁ d₂ hk]
  rw [tsum_ite_eq]
  simp only [Patterns.Analysis.Spectra.om, mul_zero, Real.cos_zero, Real.sin_zero, mul_one,
    add_zero, zero_add]
  ring

/-- `E.PULSE`, E535-682; D2 `ec_pulse_endpoint` (digits): the printed endpoint values to
`5·10⁻¹³`, given a validated approximate trajectory (`pulse_approx`).  Done here: every solution
of the goal's IVP is a trajectory of the certified pulse field; the field is `5/4`-Lipschitz
(`Shared.pulseField_lip`); mathlib's Gronwall comparison `dist_le_of_approx_trajectories_ODE`
bounds the distance at `π` by `gronwallBound 0 (5/4) 10⁻¹⁵ π < 4.4·10⁻¹⁴`; with the endpoint box
`4.5·10⁻¹³` of the leaf this is `< 5·10⁻¹³` for each of `z`, `p`, `W`. -/
theorem ec_pulse_endpoint_goal_split (hA : Pilot.Leaf.MA.pulse_approx) :
    Patterns.Analysis.Targets.ec_pulse_endpoint_goal := by
  intro z p W hz0 hp0 hW0 hz hp hW
  obtain ⟨g, g', hg0, hgc, hg', hgd, h1, h2, h3⟩ := hA
  set F := Patterns.Analysis.IVP.pulseField Patterns.Analysis.IVP.pulseB with hF
  have hα : ∀ t ∈ Icc 0 π, HasDerivWithinAt (fun t => (z t, p t, W t))
      (F t (z t, p t, W t)) (Icc 0 π) t :=
    fun t ht => (hz t ht).prodMk ((hp t ht).prodMk (hW t ht))
  have hcont : ContinuousOn (fun t => (z t, p t, W t)) (Icc 0 π) :=
    fun t ht => (hα t ht).continuousWithinAt
  have hd : ∀ t ∈ Ico 0 π, HasDerivWithinAt (fun t => (z t, p t, W t))
      (F t (z t, p t, W t)) (Ici t) t :=
    fun t ht => (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hG := dist_le_of_approx_trajectories_ODE (v := F) (K := 5 / 4) (εf := 0)
    (fun t => pulseField_lip t) hcont hd (fun t _ => by simp) hgc hg' hgd
    (by simp [hz0, hp0, hW0, hg0] : dist ((fun t => (z t, p t, W t)) 0) (g 0) ≤ 0)
    π ⟨Real.pi_pos.le, le_rfl⟩
  have hb := hG.trans pulse_gronwall
  have e1 := (abs_fst_le_dist (x := (z π, p π, W π)) (y := g π)).trans hb
  have e2 := (abs_snd_fst_le_dist (x := (z π, p π, W π)) (y := g π)).trans hb
  have e3 := (abs_snd_snd_le_dist (x := (z π, p π, W π)) (y := g π)).trans hb
  simp only at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · calc |z π - (-286967010141) / 10 ^ 12| ≤ |z π - (g π).1| + |(g π).1 - (-286967010141) / 10 ^ 12| :=
          abs_sub_le _ _ _
      _ ≤ 44 / 10 ^ 15 + 45 / 10 ^ 14 := add_le_add e1 h1
      _ ≤ 5 / 10 ^ 13 := by norm_num
  · calc |p π - 1316359474 / 10 ^ 12| ≤ |p π - (g π).2.1| + |(g π).2.1 - 1316359474 / 10 ^ 12| :=
          abs_sub_le _ _ _
      _ ≤ 44 / 10 ^ 15 + 45 / 10 ^ 14 := add_le_add e2 h2
      _ ≤ 5 / 10 ^ 13 := by norm_num
  · calc |W π - 41175898856 / 10 ^ 12| ≤ |W π - (g π).2.2| + |(g π).2.2 - 41175898856 / 10 ^ 12| :=
          abs_sub_le _ _ _
      _ ≤ 44 / 10 ^ 15 + 45 / 10 ^ 14 := add_le_add e3 h3
      _ ≤ 5 / 10 ^ 13 := by norm_num

/-- `G.STROKE`, G396-400; D2 `tidal_stroke`: the printed endpoint values to `5·10⁻¹³`, given the
series solution (`stroke_series`, the frozen `stroke_series_goal`), the order-30 tails
(`stroke_tail`) and the exact rational partial sums (`stroke_partial`, proved by computation).
Done here: the series with the exact G397 coefficients `bq` solves the stroke IVP, so by the
certified uniqueness `IVP.gc_stroke_unique` every solution's endpoint is the series at `s = 1`;
the series splits into its order-30 partial sum and its tail; the work is propagated from the
displacement and momentum enclosures. -/
theorem tidal_stroke_goal_split (hS : Pilot.Leaf.MA.stroke_series)
    (hT : Pilot.Leaf.MA.stroke_tail) (hP : Pilot.Leaf.MA.stroke_partial) :
    Patterns.Analysis.Targets.tidal_stroke_goal := by
  intro z p hz0 hp0 hz hp
  obtain ⟨h0, h1, h2, hrec⟩ := bR_hyps
  have hser := hS (fun k => ((bq k : ℚ) : ℝ)) h0 h1 h2 hrec
  set b : ℕ → ℝ := fun k => ((bq k : ℚ) : ℝ) with hb
  set S : ℝ → ℝ := fun s => ∑' k : ℕ, b k * s ^ k with hSdef
  set S1 : ℝ → ℝ := fun s => ∑' k : ℕ, ((k:ℝ) + 1) * b (k + 1) * s ^ k with hS1def
  have hS0 : S 0 = 1 := by
    simp only [hSdef]
    rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
    simpa [hb] using h0
  have hS10 : S1 0 = 0 := by
    simp only [hS1def]
    rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
    simpa [hb] using h1
  let u : Patterns.Analysis.IVP.StrokeSolution := ⟨z, p, hz0, hp0, hz, hp⟩
  let w : Patterns.Analysis.IVP.StrokeSolution := ⟨S, S1, hS0, hS10,
    fun s _ => (hser s).2.1.hasDerivWithinAt, fun s _ => (hser s).2.2.hasDerivWithinAt⟩
  obtain ⟨hz1, hp1⟩ := Patterns.Analysis.IVP.gc_stroke_unique u w 1 ⟨zero_le_one, le_rfl⟩
  change z 1 = S 1 at hz1
  change p 1 = S1 1 at hp1
  obtain ⟨t₀, t₁, ht₀, ht₀b, ht₁, ht₁b⟩ := hT
  have hbs : HasSum b (((psum 30).1 : ℚ) + t₀) :=
    (hasSum_nat_add_iff' 30).1 (by rw [(psum_eq 30).1, add_sub_cancel_left]; exact ht₀)
  have hbs1 : HasSum (fun k : ℕ => ((k:ℝ) + 1) * b (k + 1)) (((psum 30).2 : ℚ) + t₁) :=
    (hasSum_nat_add_iff' 30).1 (by rw [(psum_eq 30).2, add_sub_cancel_left]; exact ht₁)
  have eS : S 1 = ((psum 30).1 : ℝ) + t₀ := by
    simp only [hSdef, one_pow, mul_one]; exact hbs.tsum_eq
  have eS1 : S1 1 = ((psum 30).2 : ℝ) + t₁ := by
    simp only [hS1def, one_pow, mul_one]; exact hbs1.tsum_eq
  obtain ⟨q1, q2, q3⟩ := hP
  obtain ⟨a1q, a2q⟩ := abs_le.1 q1
  obtain ⟨b1q, b2q⟩ := abs_le.1 q2
  obtain ⟨c1q, c2q⟩ := abs_le.1 q3
  have a1 := (Rat.cast_le (K := ℝ)).2 a1q
  have a2 := (Rat.cast_le (K := ℝ)).2 a2q
  have b1 := (Rat.cast_le (K := ℝ)).2 b1q
  have b2 := (Rat.cast_le (K := ℝ)).2 b2q
  have c1 := (Rat.cast_le (K := ℝ)).2 c1q
  have c2 := (Rat.cast_le (K := ℝ)).2 c2q
  push_cast at a1 a2 b1 b2 c1 c2
  rw [hz1, hp1, eS, eS1]
  set Z : ℝ := ((psum 30).1 : ℝ)
  set P : ℝ := ((psum 30).2 : ℝ)
  obtain ⟨d1, d2⟩ := abs_le.1 ht₀b
  obtain ⟨e1, e2⟩ := abs_le.1 ht₁b
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨?_, ?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1),
      mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 b2), mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 b1),
      mul_nonneg (sub_nonneg.2 d2) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 d1) (sub_nonneg.2 a1),
      sq_nonneg t₀, sq_nonneg t₁]
  · nlinarith [mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 b2), mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 b1),
      mul_nonneg (sub_nonneg.2 d2) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 d1) (sub_nonneg.2 a1),
      mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 e1), mul_nonneg (sub_nonneg.2 d2) (sub_nonneg.2 d1),
      sq_nonneg t₀, sq_nonneg t₁]

end Pilot.Split

namespace Pilot.MA.Aux

/-- The majorant is decreasing in the index: `1/⌊j/3⌋! ≤ 1/⌊k/3⌋!` for `k ≤ j`. -/
lemma inv_fact_third_anti {j k : ℕ} (h : k ≤ j) :
    1 / ((j / 3).factorial : ℝ) ≤ 1 / ((k / 3).factorial : ℝ) := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.div_le_div_right h)

/-- The bound used three times: `(k+1)|b_i| R^k ≤ (k+1)(k+2) R^k/⌊k/3⌋!` for `i ≥ k`. -/
lemma maj_bound {b : ℕ → ℝ} (hb : ∀ k, |b k| ≤ 1 / ((k / 3).factorial : ℝ)) {R : ℝ} (hR : 0 ≤ R)
    {i k : ℕ} (h : k ≤ i) (c : ℝ) (hc : c ≤ (k:ℝ) + 2) :
    ((k:ℝ) + 1) * (c * |b i|) * R ^ k ≤
      ((k:ℝ) + 1) * ((k:ℝ) + 2) * R ^ k / ((k / 3).factorial : ℝ) := by
  have h1 := (hb i).trans (inv_fact_third_anti h)
  have hRk : 0 ≤ R ^ k := pow_nonneg hR k
  have hk1 : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
  calc ((k:ℝ) + 1) * (c * |b i|) * R ^ k ≤ ((k:ℝ) + 1) * (((k:ℝ) + 2) * (1 / ((k / 3).factorial : ℝ))) * R ^ k := by
        gcongr
    _ = ((k:ℝ) + 1) * ((k:ℝ) + 2) * R ^ k / ((k / 3).factorial : ℝ) := by ring

end Pilot.MA.Aux

namespace Pilot.Split

open Pilot.MA.Aux

/-- `G.STROKE`, G397-398: the coefficient recurrence gives a series that converges at every `s`
and solves the stroke equation, given the majorant (`stroke_majorant`), its summability
(`majorant_summable`) and termwise differentiation (`power_series_deriv`).  Done here: the
summability of the series and of the two derived series from the majorant, the two derivatives,
and the coefficient identity `(k+1)(k+2)b_{k+2} = −(5/4)b_k − b_{k−1}/2` summed into
`−(5/4 + s/2) Σ b_k s^k`. -/
theorem stroke_series_goal_split (hM : Pilot.Leaf.MA.stroke_majorant)
    (hSum : Pilot.Leaf.MA.majorant_summable) (hD : Pilot.Leaf.MA.power_series_deriv) :
    Patterns.Analysis.Targets.stroke_series_goal := by
  intro b hb0 hb1 hb2 hrec s
  have hmaj := hM b hb0 hb1 hb2 hrec
  -- (i) the series converges
  have hsum : Summable (fun k : ℕ => b k * s ^ k) := by
    refine Summable.of_norm_bounded (hSum |s| (abs_nonneg s)) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have := maj_bound hmaj (abs_nonneg s) (le_refl k) 1
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    have hk : |b k| * |s| ^ k ≤ ((k:ℝ) + 1) * (1 * |b k|) * |s| ^ k := by
      have : 0 ≤ |b k| * |s| ^ k := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hk.trans this
  -- (ii) the hypothesis of termwise differentiation for `b`
  have hc1 : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ => ((k:ℝ) + 1) * |b (k + 1)| * R ^ k) := by
    intro R hR
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hSum R hR)
    have := maj_bound hmaj hR (Nat.le_succ k) 1 (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    simpa using this
  -- (iii) and for `c k = (k+1) b_{k+1}`
  have hc2 : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ =>
      ((k:ℝ) + 1) * |((((k + 1 : ℕ) : ℝ)) + 1) * b (k + 1 + 1)| * R ^ k) := by
    intro R hR
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hSum R hR)
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)]
    exact maj_bound hmaj hR (by omega) _ (by push_cast; linarith)
  have hd1 := hD b hc1 s
  have hd2 := hD (fun k => ((k:ℝ) + 1) * b (k + 1)) hc2 s
  refine ⟨hsum, hd1, ?_⟩
  -- the coefficient identity
  have hA : HasSum (fun k : ℕ => b k * s ^ k) (∑' k : ℕ, b k * s ^ k) := hsum.hasSum
  set S := ∑' k : ℕ, b k * s ^ k with hS
  have hA1 : HasSum (fun j : ℕ => b (j + 1) * s ^ (j + 1)) (S - b 0) := by
    have := (hasSum_nat_add_iff' 1).2 hA
    simpa using this
  have hA2 : HasSum (fun j : ℕ => b j * s ^ (j + 1)) (s * S) := by
    have := hA.mul_left s
    convert this using 1; funext j; ring
  have htail : HasSum (fun j : ℕ => ((((j + 1 : ℕ) : ℝ)) + 1) *
      (((((j + 1 + 1 : ℕ) : ℝ)) + 1) * b (j + 1 + 1 + 1)) * s ^ (j + 1))
      (-(5 / 4) * (S - b 0) - 1 / 2 * (s * S)) := by
    have := (hA1.mul_left (-(5 / 4))).sub (hA2.mul_left (1 / 2))
    convert this using 1
    funext j
    rw [hrec j]
    push_cast
    have hj : ((j:ℝ) + 2) * ((j:ℝ) + 3) ≠ 0 := by positivity
    field_simp
    ring
  have hall : HasSum (fun k : ℕ => ((k:ℝ) + 1) * ((((k + 1 : ℕ) : ℝ) + 1) * b (k + 1 + 1)) * s ^ k)
      (-(5 / 4 + s / 2) * S) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.sum_range_one]
    convert htail using 1
    norm_num
    rw [hb2]
    ring
  have e := hall.tsum_eq
  rw [e] at hd2
  exact hd2

end Pilot.Split

namespace Pilot.MA.Aux

local notation "E3" => EuclideanSpace ℝ (Fin 3)

lemma le_one_add_cube {t : ℝ} (ht : 0 ≤ t) : t ≤ 1 + t ^ 3 := by nlinarith [sq_nonneg (t - 1)]
lemma sq_le_one_add_cube {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 1 + t ^ 3 := by
  nlinarith [sq_nonneg (t - 1), mul_nonneg ht (sq_nonneg (t - 1))]

lemma continuous_diag2 : Continuous (fun ξ : E3 => ![ξ, ξ]) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simpa using continuous_id'

/-- One finite measure: the decomposition of `∫ f(X + ξ) dμ` into the remainder, monopole,
dipole and quadrupole parts, and the bound of the remainder part. -/
lemma moment_one (f : E3 → ℝ) (X : E3) (M : ℝ) (μ : Measure E3) [IsFiniteMeasure μ]
    (hf : ContDiff ℝ 3 f) (h3 : Integrable (fun ξ => ‖ξ‖ ^ 3) μ)
    (hR : ∀ ξ, |f (X + ξ) - f X - fderiv ℝ f X ξ - 1 / 2 * iteratedFDeriv ℝ 2 f X ![ξ, ξ]| ≤
      M * ‖ξ‖ ^ 3 / 6) :
    ∫ ξ, f (X + ξ) ∂μ = (∫ ξ, (f (X + ξ) - f X - fderiv ℝ f X ξ -
        1 / 2 * iteratedFDeriv ℝ 2 f X ![ξ, ξ]) ∂μ) + f X * μ.real univ +
        fderiv ℝ f X (∫ ξ, ξ ∂μ) + 1 / 2 * ∫ ξ, iteratedFDeriv ℝ 2 f X ![ξ, ξ] ∂μ ∧
    |∫ ξ, (f (X + ξ) - f X - fderiv ℝ f X ξ - 1 / 2 * iteratedFDeriv ℝ 2 f X ![ξ, ξ]) ∂μ| ≤
      M * (∫ ξ, ‖ξ‖ ^ 3 ∂μ) / 6 := by
  set D1 := fderiv ℝ f X
  set D2 := iteratedFDeriv ℝ 2 f X
  set R : E3 → ℝ := fun ξ => f (X + ξ) - f X - D1 ξ - 1 / 2 * D2 ![ξ, ξ] with hRdef
  have hg : Integrable (fun ξ : E3 => 1 + ‖ξ‖ ^ 3) μ := (integrable_const 1).add h3
  have hid : Integrable (fun ξ : E3 => ξ) μ :=
    Integrable.mono' hg aestronglyMeasurable_id (ae_of_all _ fun ξ => le_one_add_cube (norm_nonneg ξ))
  have hD2c : Continuous (fun ξ : E3 => D2 ![ξ, ξ]) := D2.cont.comp continuous_diag2
  have hD2 : Integrable (fun ξ : E3 => D2 ![ξ, ξ]) μ := by
    refine Integrable.mono' (hg.const_mul ‖D2‖) hD2c.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have h1 := D2.le_opNorm ![ξ, ξ]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    calc ‖D2 ![ξ, ξ]‖ ≤ ‖D2‖ * (‖ξ‖ * ‖ξ‖) := h1
      _ ≤ ‖D2‖ * (1 + ‖ξ‖ ^ 3) := by
          gcongr
          have := sq_le_one_add_cube (norm_nonneg ξ)
          nlinarith
  have hfc : Continuous f := hf.continuous
  have hRc : Continuous R := by
    simp only [hRdef]
    exact ((hfc.comp (continuous_const.add continuous_id)).sub continuous_const).sub
      D1.continuous |>.sub (continuous_const.mul hD2c)
  have hRi : Integrable R μ :=
    Integrable.mono' ((h3.const_mul M).div_const 6) hRc.aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hR ξ)
  have hD1 : Integrable (fun ξ => D1 ξ) μ := D1.integrable_comp hid
  have e : (fun ξ => f (X + ξ)) = fun ξ => R ξ + f X + D1 ξ + 1 / 2 * D2 ![ξ, ξ] := by
    funext ξ; simp only [hRdef]; ring
  refine ⟨?_, ?_⟩
  · have i1 := MeasureTheory.integral_add (μ := μ) (f := fun ξ => R ξ + f X + D1 ξ)
      (g := fun ξ => 1 / 2 * D2 ![ξ, ξ]) ((hRi.add (integrable_const (f X))).add hD1)
      (hD2.const_mul _)
    have i2 := MeasureTheory.integral_add (μ := μ) (f := fun ξ => R ξ + f X) (g := fun ξ => D1 ξ)
      (hRi.add (integrable_const (f X))) hD1
    have i3 := MeasureTheory.integral_add (μ := μ) (f := R) (g := fun _ => f X) hRi
      (integrable_const (f X))
    rw [e, i1, i2, i3, MeasureTheory.integral_const, ContinuousLinearMap.integral_comp_comm D1 hid,
      MeasureTheory.integral_const_mul, smul_eq_mul, mul_comm (μ.real univ)]
  · have := norm_integral_le_of_norm_le ((h3.const_mul M).div_const 6)
      (ae_of_all μ fun ξ => by rw [Real.norm_eq_abs]; exact hR ξ)
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [MeasureTheory.integral_div, MeasureTheory.integral_const_mul]

end Pilot.MA.Aux

namespace Pilot.Split

open Pilot.MA.Aux

/-- `G.PROFILE`, G427-431; D2 `external_moment_bound`: with `dU = μ₊ − μ₋` of zero centroid, the
remainder after the monopole and the quadrupole is at most `sup‖D³f‖∫|ξ|³|dU|/(6f)`, given the
pointwise Taylor bound (`taylor3`).  Done here: the integrability of every term from the third
moment and the finiteness of the measures, the decomposition of `∫ f(X + ξ) dμ±` into remainder,
monopole, dipole and quadrupole, the vanishing of the dipole by the centroid condition, and the
bound of the two remainder integrals. -/
theorem external_moment_bound_goal_split (hT : Pilot.Leaf.MA.taylor3) :
    Patterns.Analysis.Targets.external_moment_bound_goal := by
  intro f X M μp μm hfp hfm hf hfX hM hip him hcent
  have hR := hT f M hf hM X
  obtain ⟨ep, bp⟩ := moment_one f X M μp hf hip hR
  obtain ⟨em, bm⟩ := moment_one f X M μm hf him hR
  set Rp := ∫ ξ, (f (X + ξ) - f X - fderiv ℝ f X ξ - 1 / 2 * iteratedFDeriv ℝ 2 f X ![ξ, ξ]) ∂μp
  set Rm := ∫ ξ, (f (X + ξ) - f X - fderiv ℝ f X ξ - 1 / 2 * iteratedFDeriv ℝ 2 f X ![ξ, ξ]) ∂μm
  have hdip : fderiv ℝ f X (∫ ξ, ξ ∂μp) - fderiv ℝ f X (∫ ξ, ξ ∂μm) = 0 := by
    rw [← map_sub, hcent, map_zero]
  have hexpr : (1 / f X) * ((∫ ξ, f (X + ξ) ∂μp) - ∫ ξ, f (X + ξ) ∂μm) -
      (μp.real univ - μm.real univ) -
      (1 / (2 * f X)) * ((∫ ξ, iteratedFDeriv ℝ 2 f X ![ξ, ξ] ∂μp) -
        ∫ ξ, iteratedFDeriv ℝ 2 f X ![ξ, ξ] ∂μm) = (1 / f X) * (Rp - Rm) := by
    rw [ep, em]
    have hfX0 : f X ≠ 0 := hfX.ne'
    field_simp
    linear_combination (2 : ℝ) * hdip
  rw [hexpr, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / f X)]
  have hsub : |Rp - Rm| ≤ M * (∫ ξ, ‖ξ‖ ^ 3 ∂μp) / 6 + M * (∫ ξ, ‖ξ‖ ^ 3 ∂μm) / 6 :=
    (abs_sub _ _).trans (add_le_add bp bm)
  calc 1 / f X * |Rp - Rm| ≤ 1 / f X * (M * (∫ ξ, ‖ξ‖ ^ 3 ∂μp) / 6 + M * (∫ ξ, ‖ξ‖ ^ 3 ∂μm) / 6) := by
        gcongr
    _ = M * ((∫ ξ, ‖ξ‖ ^ 3 ∂μp) + ∫ ξ, ‖ξ‖ ^ 3 ∂μm) / (6 * f X) := by
        field_simp

end Pilot.Split
