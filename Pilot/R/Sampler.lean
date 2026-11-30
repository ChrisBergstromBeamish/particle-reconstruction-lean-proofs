import Pilot.R.Algebra2
import Pilot.R.Data

/-!
# Pilot.R.Sampler: the neutrino gaps and the MG sampler waves (track R, decomposition pilot, 29 November 2026)

Faithful statements and closures for `F.PREP.neutrino`, `E.IMAGE.twomode` and `E.IMAGE.ratio`. The evaluated
listing values come from `Pilot.R.Data` (generated from the frozen evidence, each checked against its verbatim
text); the sampler readings come from agent B's certified `Spectra.signed_cosine_readout`, instantiated on the
waves the sources print.
-/

open Real Set Patterns.Analysis.Spectra Pilot.R.Data Pilot.R.Elec

namespace Pilot.R.Samp

/-- The three positive gaps of three lines `n₁ < n₂ < n₃`. -/
def gaps (n₁ n₂ n₃ : ℤ) : List ℤ := [n₂ - n₁, n₃ - n₂, n₃ - n₁]

/-- The window of gap ratios for one ordering, from the displayed error endpoints separately (F576). -/
def window (c dc b db : ℚ) : Set ℚ := Icc ((c - dc) / (b + db)) ((c + dc) / (b - db))

end Pilot.R.Samp

open Pilot.R.Samp

/-- **Faithful statement of `F.PREP.neutrino`** (F546, F576). Source, F576: "For the neutrino comparison with a
common clock and common `E_*`, adjacent gaps of three consecutive lines have ratio 1 and the outer-to-smaller gap
ratio is 2. The two evaluated spectral scales give absolute ratios `32.17` and `33.16` for the two orderings. Using
the displayed error endpoints separately gives `[31.17, 33.22]` and `[31.92, 34.45]`. **Three consecutive lines
cannot give these two scales under that comparison.** Nonconsecutive lines can. For example adjacent gaps 1 and 32
give ratio 32 on `(a, a+1, a+33)`." From the listing's S067DM3 (`Δm²₂₁`) and S067DM1 (`Δm²₃₂`, normal and inverted
ordering), evaluated, **IMPORT**, read from the evidence: the two ratios and the four endpoint ratios at the
printed decimals; no ratio of two gaps of three consecutive lines lies in either window; and the adjacent-gap ratio
32 of `(a, a+1, a+33)` lies in both. Audit (LEAN-3, M): "Inputs are the printed windows 31.17, 31.92, 33.22 (copied
from the claimed result); 32.17, 33.16 and [31.92,34.45] are not derived; the gap-32 witness is checked against
[31.17,33.22] only." -/
def Pilot.Faithful.F_PREP_neutrino : Prop :=
  |dm32N / dm21 - 3217 / 100| < 5 / 1000 ∧ |(-dm32I) / dm21 - 3316 / 100| < 5 / 1000 ∧
  |(dm32N - dm32N_err) / (dm21 + dm21_err) - 3117 / 100| < 5 / 1000 ∧
  |(dm32N + dm32N_err) / (dm21 - dm21_err) - 3322 / 100| < 5 / 1000 ∧
  |((-dm32I) - dm32I_err) / (dm21 + dm21_err) - 3192 / 100| < 5 / 1000 ∧
  |((-dm32I) + dm32I_err) / (dm21 - dm21_err) - 3445 / 100| < 5 / 1000 ∧
  (∀ a : ℤ, ∀ g ∈ gaps a (a + 1) (a + 2), ∀ g' ∈ gaps a (a + 1) (a + 2),
    ((g' : ℚ) / g) ∉ window dm32N dm32N_err dm21 dm21_err ∧
    ((g' : ℚ) / g) ∉ window (-dm32I) dm32I_err dm21 dm21_err) ∧
  (∀ a : ℤ, gaps a (a + 1) (a + 33) = [1, 32, 33] ∧
    ((32 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) ∈ window dm32N dm32N_err dm21 dm21_err ∧
    ((32 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) ∈ window (-dm32I) dm32I_err dm21 dm21_err)

theorem Pilot.Closed.F_PREP_neutrino : Pilot.Faithful.F_PREP_neutrino := by
  have hg : ∀ a : ℤ, gaps a (a + 1) (a + 2) = [1, 1, 2] := by intro a; simp [gaps]
  have hg' : ∀ a : ℤ, gaps a (a + 1) (a + 33) = [1, 32, 33] := by intro a; simp [gaps]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a g hg1 g' hg2 => ?_, fun a => ⟨hg' a, ?_, ?_⟩⟩
  all_goals try (simp only [dm21, dm21_err, dm32N, dm32N_err, dm32I, dm32I_err]; norm_num [abs_lt])
  · rw [hg a] at hg1 hg2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1 hg2
    simp only [window, dm21, dm21_err, dm32N, dm32N_err, dm32I, dm32I_err, mem_Icc, not_and_or, not_le]
    rcases hg1 with rfl | rfl | rfl <;> rcases hg2 with rfl | rfl | rfl <;> norm_num
  · simp only [window, dm21, dm21_err, dm32N, dm32N_err, mem_Icc]; norm_num
  · simp only [window, dm21, dm21_err, dm32I, dm32I_err, mem_Icc]; norm_num

namespace Pilot.R.Samp

/-- One circular line of sense `σ` and amplitude `A` on mode `m` (OP-R[MG] 248-249), as the two components'
cosine and sine amplitudes. -/
def line (m : ℕ) (A : ℝ) : ℕ → ℝ := fun k => if k = m then A else 0

/-- MG §12's two-mode wave `u = sin x (cos t, sin t) + 2^{−1/2} sin 2x (cos 2t, −sin 2t)`: component 1 cosine
amplitudes. -/
noncomputable def tmA₁ : ℕ → ℝ := fun k => if k = 1 then 1 else if k = 2 then (Real.sqrt 2)⁻¹ else 0
/-- Component 2 sine amplitudes. -/
noncomputable def tmD₂ : ℕ → ℝ := fun k => if k = 1 then 1 else if k = 2 then -(Real.sqrt 2)⁻¹ else 0

lemma om_unit (n : ℕ) : om 1 π n = n := by unfold om; field_simp

end Pilot.R.Samp

/-- **Faithful statement of `E.IMAGE.twomode`** (E421-425). Source: "In its declared units take
`u = sin x(cos t, sin t) + 2^{−1/2} sin 2x(cos 2t, −sin 2t)`, `0 ≤ x ≤ π`. Its two circulations are `+1, −1`, with
energies `1, 2`. Their total `J_Q = 0` gives `F_z = 0`. In the time-averaged signed density the cross frequencies
vanish, and `2sin²(mx) = 1 − cos(2mx)`. Thus the cosine sample is `W̄_{2m} = −J_m/2`: `W₂ = −1/2, W₄ = +1/2`.
Value-plane reflection reverses both signs while preserving neutrality and energy. An occupied linear wave instead
has zero determinant pointwise." In MG's units (`L = π`, `v = 1`, density factor `α = 2/π`, so `μ = 1`): the printed
wave is the modal superposition on lines `1, 2`; its modal circulations and energies are derived from the
coefficients; `J_Q = 0` makes the reciprocal force `F_z = −J_Q ∂_zΩ` vanish for every `∂_zΩ`; the period averages
of the signed cosine samples are computed by the certified readout; the active reflection `u₂ ↦ −u₂` reverses both
circulations and `W̄₂`, keeps `J_Q = 0` and both energies; and a wave whose two components are proportional has
zero circulation density at every point. Audit (LEAN-3, M): "ec_two_mode_samples takes J = +1, -1 and W = -J/2 as
given; the wave's circulations and energies 1, 2, vanishing cross terms and the instance of signed_cosine_readout
are not derived." -/
def Pilot.Faithful.E_IMAGE_twomode : Prop :=
  (∀ t x : ℝ,
    wave {1, 2} tmA₁ (fun _ => 0) 1 π t x = Real.sin x * Real.cos t +
      (Real.sqrt 2)⁻¹ * Real.sin (2 * x) * Real.cos (2 * t) ∧
    wave {1, 2} (fun _ => 0) tmD₂ 1 π t x = Real.sin x * Real.sin t -
      (Real.sqrt 2)⁻¹ * Real.sin (2 * x) * Real.sin (2 * t)) ∧
  Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ 1 0 = 1 ∧
  Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ 2 0 = -1 ∧
  En (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ 1 0 = 1 ∧
  En (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ 2 0 = 2 ∧
  (∀ dΩ : ℝ, -(Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ 1 0 +
      Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ 2 0) * dΩ = 0) ∧
  periodAverage 1 π (weightedCirculation {1, 2} tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ (2 / π) 1 π 1) = -1 / 2 ∧
  periodAverage 1 π (weightedCirculation {1, 2} tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ (2 / π) 1 π 2) = 1 / 2 ∧
  -- the active value-plane reflection
  Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) (fun k => -tmD₂ k) 1 0 = -1 ∧
  Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) (fun k => -tmD₂ k) 2 0 = 1 ∧
  En (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) (fun k => -tmD₂ k) 1 0 = 1 ∧
  En (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) (fun k => -tmD₂ k) 2 0 = 2 ∧
  periodAverage 1 π (weightedCirculation {1, 2} tmA₁ (fun _ => 0) (fun _ => 0) (fun k => -tmD₂ k)
    (2 / π) 1 π 1) = 1 / 2 ∧
  -- a linear wave: proportional components
  (∀ (S : Finset ℕ) (a d : ℕ → ℝ) (c t x : ℝ),
    wave S a d 1 π t x * waveDot S (fun k => c * a k) (fun k => c * d k) 1 π t x -
      wave S (fun k => c * a k) (fun k => c * d k) 1 π t x * waveDot S a d 1 π t x = 0)

theorem Pilot.Closed.E_IMAGE_twomode : Pilot.Faithful.E_IMAGE_twomode := by
  have hS : ∀ n ∈ ({1, 2} : Finset ℕ), 0 < n := by intro n hn; simp at hn; omega
  have hpi := Real.pi_pos
  have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hJ : ∀ n : ℕ, Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) tmD₂ n 0 =
      n * (tmA₁ n * tmD₂ n) := by
    intro n; rw [Jn_det, om_unit]; field_simp; ring
  have hJr : ∀ n : ℕ, Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) (fun k => -tmD₂ k) n 0 =
      -(n * (tmA₁ n * tmD₂ n)) := by
    intro n; rw [Jn_det, om_unit]; field_simp; ring
  have hE : ∀ (d : ℕ → ℝ) (n : ℕ), En (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) d n 0 =
      (n : ℝ) ^ 2 * (tmA₁ n ^ 2 + d n ^ 2) / 2 := by
    intro d n; rw [En_det, om_unit]; field_simp; ring
  have hW : ∀ (d : ℕ → ℝ) (k : ℕ), 0 < k →
      periodAverage 1 π (weightedCirculation {1, 2} tmA₁ (fun _ => 0) (fun _ => 0) d (2 / π) 1 π k) =
        -(if k ∈ ({1, 2} : Finset ℕ) then Jn (2 / π) 1 π tmA₁ (fun _ => 0) (fun _ => 0) d k 0 else 0) / 2 :=
    fun d k hk => signed_cosine_readout hpi one_pos {1, 2} hS tmA₁ (fun _ => 0) (fun _ => 0) d hk
  have hW' : ∀ (d : ℕ → ℝ) (k : ℕ), 0 < k →
      periodAverage 1 π (weightedCirculation {1, 2} tmA₁ (fun _ => 0) (fun _ => 0) d (2 / π) 1 π k) =
        -(if k ∈ ({1, 2} : Finset ℕ) then (k : ℝ) * (tmA₁ k * d k) else 0) / 2 := by
    intro d k hk
    rw [hW d k hk, Jn_det, om_unit]
    congr 2; split_ifs <;> field_simp <;> ring
  refine ⟨fun t x => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, fun dΩ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun S a d c t x => ?_⟩
  · unfold wave Xc
    rw [Finset.sum_pair (by norm_num)]
    simp [tmA₁, om_unit, hpi.ne']
    ring
  · unfold wave Xc
    rw [Finset.sum_pair (by norm_num)]
    simp [tmD₂, om_unit, hpi.ne']
    ring
  · rw [hJ]; simp [tmA₁, tmD₂]
  · rw [hJ]; simp [tmA₁, tmD₂]; rw [← sq, hs2]; norm_num
  · rw [hE]; simp [tmA₁, tmD₂]
  · rw [hE]; simp [tmA₁, tmD₂]; norm_num
  · rw [hJ, hJ]; simp [tmA₁, tmD₂]; rw [← sq, hs2]; norm_num
  · rw [hW' tmD₂ 1 one_pos]; simp [tmA₁, tmD₂]
  · rw [hW' tmD₂ 2 two_pos]; simp [tmA₁, tmD₂]; rw [← sq, hs2]; norm_num
  · rw [hJr]; simp [tmA₁, tmD₂]
  · rw [hJr]; simp [tmA₁, tmD₂]; rw [← sq, hs2]; norm_num
  · rw [hE]; simp [tmA₁, tmD₂]
  · rw [hE]; simp [tmA₁, tmD₂]; norm_num
  · rw [hW' (fun k => -tmD₂ k) 1 one_pos]; simp [tmA₁, tmD₂]
  · unfold wave waveDot Xc Vc
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro n _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro m _
    ring

/-- **Faithful statement of `E.IMAGE.ratio`** (E427). Source: "On the **additional MG-P9** common signed sampler,
compare the positive fundamental proton example with the reflected two-mode neutral example scaled by `a`. The moment
ratio is then `−a²`. The evaluated moments give `−1.9130428/2.7928473446 = −0.684979365`, or `a = 0.827634802` in
this example. An alternative proton preparation in MG gives `−3a²/2` with the same sampler." With MG's sampler
`w = cos 2x`: the time-averaged readings of the three preparations are computed by the certified readout (the
positive fundamental, the reflected two-mode wave scaled by `a`, and Color §13's lines of squared amplitudes
`2/3, 1/3, 1/9` and senses `+, +, −`); on MG-P9 (**UNTRACED**, `μ_h = (Λ/2)W̄_h`) the moment ratios are `−a²` and
`−3a²/2` for every strength `Λ ≠ 0` and every `a > 0`; and the evaluated moments S017MM and S016MM (**IMPORT**,
read from the evidence) give `−0.684979365` and `a = 0.827634802` to the printed places. Audit (LEAN-3, M): "Ratio =
-a^2 (MG-P9, UNTRACED) is a hypothesis without its label; the forward law and the alternative -3a^2/2 named in the
docstring are not derived (DIFF-13)." -/
def Pilot.Faithful.E_IMAGE_ratio : Prop :=
  (periodAverage 1 π (weightedCirculation {1} (line 1 1) (fun _ => 0) (fun _ => 0) (line 1 1) (2 / π) 1 π 1) =
    -1 / 2) ∧
  (∀ a : ℝ, periodAverage 1 π (weightedCirculation {1, 2} (fun k => a * tmA₁ k) (fun _ => 0) (fun _ => 0)
    (fun k => -(a * tmD₂ k)) (2 / π) 1 π 1) = a ^ 2 / 2) ∧
  (periodAverage 1 π (weightedCirculation {1, 2, 3}
    (fun k => if k = 1 then Real.sqrt (2 / 3) else if k = 2 then Real.sqrt (1 / 3) else
      if k = 3 then Real.sqrt (1 / 9) else 0) (fun _ => 0) (fun _ => 0)
    (fun k => if k = 1 then Real.sqrt (2 / 3) else if k = 2 then Real.sqrt (1 / 3) else
      if k = 3 then -Real.sqrt (1 / 9) else 0) (2 / π) 1 π 1) = -1 / 3) ∧
  (∀ (Λ a μp μn : ℝ), Λ ≠ 0 → 0 < a →
    Pilot.Leaf.H_MG_P9 Λ μp (-1 / 2) → Pilot.Leaf.H_MG_P9 Λ μn (a ^ 2 / 2) → μn / μp = -a ^ 2) ∧
  (∀ (Λ a μp μn : ℝ), Λ ≠ 0 → 0 < a →
    Pilot.Leaf.H_MG_P9 Λ μp (-1 / 3) → Pilot.Leaf.H_MG_P9 Λ μn (a ^ 2 / 2) → μn / μp = -3 * a ^ 2 / 2) ∧
  |((muN / muP : ℚ) : ℝ) - (-684979365 / 10 ^ 9)| < 5 / 10 ^ 10 ∧
  |Real.sqrt (-((muN / muP : ℚ) : ℝ)) - 827634802 / 10 ^ 9| < 5 / 10 ^ 10

theorem Pilot.Closed.E_IMAGE_ratio : Pilot.Faithful.E_IMAGE_ratio := by
  have hpi := Real.pi_pos
  have readout : ∀ (S : Finset ℕ), (∀ n ∈ S, 0 < n) → ∀ (a d : ℕ → ℝ), 1 ∈ S →
      periodAverage 1 π (weightedCirculation S a (fun _ => 0) (fun _ => 0) d (2 / π) 1 π 1) =
        -(a 1 * d 1) / 2 := by
    intro S hS a d h1
    rw [signed_cosine_readout hpi one_pos S hS a (fun _ => 0) (fun _ => 0) d one_pos, if_pos h1]
    show -(2 / π * π / 2 * (Xc a (fun _ => 0) 1 π 1 0 * Vc (fun _ => 0) d 1 π 1 0 -
      Xc (fun _ => 0) d 1 π 1 0 * Vc a (fun _ => 0) 1 π 1 0)) / 2 = -(a 1 * d 1) / 2
    unfold Xc Vc; rw [om_unit]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero]
    field_simp; ring
  have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, fun a => ?_, ?_, fun Λ a μp μn hΛ ha hp hn => ?_, fun Λ a μp μn hΛ ha hp hn => ?_, ?_, ?_⟩
  · rw [readout {1} (by simp) _ _ (by simp)]; simp [line]
  · rw [readout {1, 2} (by intro n hn; simp at hn; omega) _ _ (by simp)]; simp [tmA₁, tmD₂]; ring
  · rw [readout {1, 2, 3} (by intro n hn; simp at hn; omega) _ _ (by simp)]
    simp only [if_true]
    rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
  · unfold Pilot.Leaf.H_MG_P9 at hp hn
    rw [hp, hn]; field_simp
  · unfold Pilot.Leaf.H_MG_P9 at hp hn
    rw [hp, hn]; field_simp
  · simp only [muN, muP]; norm_num [abs_lt]
  · have hr : -(((muN / muP : ℚ)) : ℝ) = 23913035 / 34910591807500 * 1000000 := by
      simp only [muN, muP]; norm_num
    rw [hr, abs_lt]
    constructor
    · have : (827634802 / 10 ^ 9 - 5 / 10 ^ 10 : ℝ) < Real.sqrt (23913035 / 34910591807500 * 1000000) :=
        Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
      linarith
    · have : Real.sqrt (23913035 / 34910591807500 * 1000000) < 827634802 / 10 ^ 9 + 5 / 10 ^ 10 :=
        (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      linarith
