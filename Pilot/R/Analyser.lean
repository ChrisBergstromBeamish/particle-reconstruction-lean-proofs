import Patterns.Analysis.Receivers
import Patterns.Analysis.Spectra

/-!
# Pilot.R.Analyser: the complete output analyser of the flavour–spin pair (track R, 29 November 2026)

Faithful statements and closures for `T.CONNECT.HD` (T293-295) and `T.PAIR.fl-sp` (T267, T290-295). The source
(T293-295; `work/I-orth.md` 420-424): "With `Π_± = (1 ± N)/2, N² = 1, h = u_i†Nu_i`, summing
`|F_fi a_± u_f†Π_± u_i|²` over a complete output analyser gives
`W_fi = |F_fi|²[|a₊|²(1 + h) + |a₋|²(1 − h)]/2`." The analyser is HD's (**UNTRACED**, register B2 row
`PH, HG, HD, ...`: "HD supplies the registered flavour–spin analyser"); the statement is mathematics about every
Hermitian `N` with `N² = 1` and every complete orthonormal set of output vectors (the columns of a unitary `V`).
-/

open Matrix Complex

namespace Pilot.R.HD

variable {n : ℕ}

/-- `‖x‖² = x†x`, as a real number. -/
lemma sum_normSq (x : Fin n → ℂ) : (∑ k, Complex.normSq (x k) : ℂ) = star x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]; rfl

/-- A complete orthonormal output analyser (`V V† = 1`) keeps the squared norm: `Σ_k |v_k† x|² = x†x`. -/
lemma analyser_complete (V : Matrix (Fin n) (Fin n) ℂ) (hV : V * Vᴴ = 1) (x : Fin n → ℂ) :
    star (Vᴴ.mulVec x) ⬝ᵥ (Vᴴ.mulVec x) = star x ⬝ᵥ x := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

end Pilot.R.HD

open Pilot.R.HD

/-- **Faithful statement of `T.CONNECT.HD`** (T293-295). For every Hermitian `N` with `N² = 1`, every unit `u_i` and
every complete orthonormal output analyser (the columns `v_k` of a unitary `V`, `VV† = 1`): `h = u_i†Nu_i` is real;
`Π_± = (1 ± N)/2` are complementary Hermitian projectors; and the analyser sum
`Σ_k Σ_± |F a_± v_k†Π_±u_i|²` is `|F|²[|a₊|²(1 + h) + |a₋|²(1 − h)]/2`, so that
`W(h) − W(−h) = |F|²(|a₊|² − |a₋|²)h` (`work/I-orth.md` 424). Audit (LEAN-3, M): "Lean starts from |F|^2 sum
|a_+-|^2 u'Pi_+-u; the analyser sum (completeness, Pi_+- projectors from N Hermitian, N^2 = 1, real h) is not
formalized; no goal records it." -/
def Pilot.Faithful.T_CONNECT_HD : Prop :=
  ∀ (n : ℕ) (N V : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) (F ap am : ℂ),
    N.IsHermitian → N * N = 1 → V * Vᴴ = 1 → star u ⬝ᵥ u = 1 →
    (star u ⬝ᵥ N.mulVec u).im = 0 ∧
    ((1 / 2 : ℂ) • (1 + N)) * ((1 / 2 : ℂ) • (1 + N)) = (1 / 2 : ℂ) • (1 + N) ∧
    ((1 / 2 : ℂ) • (1 - N)) * ((1 / 2 : ℂ) • (1 - N)) = (1 / 2 : ℂ) • (1 - N) ∧
    ((1 / 2 : ℂ) • (1 + N)) * ((1 / 2 : ℂ) • (1 - N)) = 0 ∧
    (1 / 2 : ℂ) • (1 + N) + (1 / 2 : ℂ) • (1 - N) = 1 ∧
    ((1 / 2 : ℂ) • (1 + N))ᴴ = (1 / 2 : ℂ) • (1 + N) ∧ ((1 / 2 : ℂ) • (1 - N))ᴴ = (1 / 2 : ℂ) • (1 - N) ∧
    ∑ k, (Complex.normSq (F * ap * (Vᴴ.mulVec (((1 / 2 : ℂ) • (1 + N)).mulVec u)) k) +
        Complex.normSq (F * am * (Vᴴ.mulVec (((1 / 2 : ℂ) • (1 - N)).mulVec u)) k)) =
      Complex.normSq F / 2 * (Complex.normSq ap * (1 + (star u ⬝ᵥ N.mulVec u).re) +
        Complex.normSq am * (1 - (star u ⬝ᵥ N.mulVec u).re)) ∧
    (∀ h : ℝ, Complex.normSq F / 2 * (Complex.normSq ap * (1 + h) + Complex.normSq am * (1 - h)) -
      Complex.normSq F / 2 * (Complex.normSq ap * (1 + -h) + Complex.normSq am * (1 - -h)) =
        Complex.normSq F * (Complex.normSq ap - Complex.normSq am) * h)

theorem Pilot.Closed.T_CONNECT_HD : Pilot.Faithful.T_CONNECT_HD := by
  intro n N V u F ap am hN hNN hV hu
  have hNh : Nᴴ = N := hN
  -- `h` is real
  have hreal : star (star u ⬝ᵥ N.mulVec u) = star u ⬝ᵥ N.mulVec u :=
    hN.star_dotProduct_mulVec_comm u u
  have him : (star u ⬝ᵥ N.mulVec u).im = 0 := by
    have := congrArg Complex.im hreal
    rw [show star (star u ⬝ᵥ N.mulVec u) = starRingEnd ℂ (star u ⬝ᵥ N.mulVec u) from rfl,
      Complex.conj_im] at this
    linarith
  -- the projectors
  have hp2 : ((1 / 2 : ℂ) • (1 + N)) * ((1 / 2 : ℂ) • (1 + N)) = (1 / 2 : ℂ) • (1 + N) := by
    rw [smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, hNN]
    rw [show (1 : Matrix (Fin n) (Fin n) ℂ) + N + (N + 1) = (2 : ℂ) • (1 + N) by
      rw [two_smul]; abel, smul_smul]
    norm_num
  have hm2 : ((1 / 2 : ℂ) • (1 - N)) * ((1 / 2 : ℂ) • (1 - N)) = (1 / 2 : ℂ) • (1 - N) := by
    rw [smul_mul_smul_comm, sub_mul, one_mul, mul_sub, mul_one, hNN]
    rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - N - (N - 1) = (2 : ℂ) • (1 - N) by
      rw [two_smul]; abel, smul_smul]
    norm_num
  have hpm : ((1 / 2 : ℂ) • (1 + N)) * ((1 / 2 : ℂ) • (1 - N)) = 0 := by
    rw [smul_mul_smul_comm, add_mul, one_mul, mul_sub, mul_one, hNN]
    simp
  have hsum : (1 / 2 : ℂ) • (1 + N) + (1 / 2 : ℂ) • (1 - N) = 1 := by
    rw [← smul_add, show (1 : Matrix (Fin n) (Fin n) ℂ) + N + (1 - N) = (2 : ℂ) • 1 by
      rw [two_smul]; abel, smul_smul]
    norm_num
  have hpH : ((1 / 2 : ℂ) • (1 + N))ᴴ = (1 / 2 : ℂ) • (1 + N) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hNh]
    congr 1; simp
  have hmH : ((1 / 2 : ℂ) • (1 - N))ᴴ = (1 / 2 : ℂ) • (1 - N) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hNh]
    congr 1; simp
  -- `x†Π†Πx = x†Πx`
  have hproj : ∀ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P → P * P = P →
      star (P.mulVec u) ⬝ᵥ P.mulVec u = star u ⬝ᵥ P.mulVec u := by
    intro P hP hPP
    rw [Matrix.star_mulVec, hP, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPP]
  obtain ⟨ep, em⟩ := Patterns.Analysis.Receivers.projector_expectation N u hu
  have hk : ∀ (c : ℂ) (P : Matrix (Fin n) (Fin n) ℂ), Pᴴ = P → P * P = P →
      (∑ k, Complex.normSq (c * (Vᴴ.mulVec (P.mulVec u)) k) : ℂ) =
        (Complex.normSq c : ℂ) * (star u ⬝ᵥ P.mulVec u) := by
    intro c P hP hPP
    have e : (fun k => (Complex.normSq (c * (Vᴴ.mulVec (P.mulVec u)) k) : ℂ)) =
        fun k => (Complex.normSq c : ℂ) * (Complex.normSq ((Vᴴ.mulVec (P.mulVec u)) k) : ℂ) := by
      funext k; rw [Complex.normSq_mul, Complex.ofReal_mul]
    rw [show (∑ k, (Complex.normSq (c * (Vᴴ.mulVec (P.mulVec u)) k) : ℂ)) =
      ∑ k, (Complex.normSq c : ℂ) * (Complex.normSq ((Vᴴ.mulVec (P.mulVec u)) k) : ℂ) from
        congrArg (fun g => ∑ k, g k) e]
    rw [← Finset.mul_sum, sum_normSq, analyser_complete V hV, hproj P hP hPP]
  have key : ((∑ k, (Complex.normSq (F * ap * (Vᴴ.mulVec (((1 / 2 : ℂ) • (1 + N)).mulVec u)) k) +
      Complex.normSq (F * am * (Vᴴ.mulVec (((1 / 2 : ℂ) • (1 - N)).mulVec u)) k)) : ℝ) : ℂ) =
      ((Complex.normSq F / 2 * (Complex.normSq ap * (1 + (star u ⬝ᵥ N.mulVec u).re) +
        Complex.normSq am * (1 - (star u ⬝ᵥ N.mulVec u).re)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_add]
    rw [Finset.sum_add_distrib, hk _ _ hpH hp2, hk _ _ hmH hm2, ep, em]
    have hre : (star u ⬝ᵥ N.mulVec u) = (((star u ⬝ᵥ N.mulVec u).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hre]
    simp only [Complex.normSq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_re]
    ring
  refine ⟨him, hp2, hm2, hpm, hsum, hpH, hmH, Complex.ofReal_injective key, fun h => by ring⟩

/-- **Faithful statement of `T.PAIR.fl-sp`** (T267, T290-T295). Source, T267: "A specified flavour multiplication
and spin analyser give a joint channel weight"; T290-295: "`cos(πξ/L_F)φ_i = (φ_{i+1} + φ_{i−1})/2`,
`F_fi = (δ_{f,i+1} + δ_{f,i−1})/2`, `φ₀ = 0`. With `Π_± = (1 ± N)/2, N² = 1, h = u_i†Nu_i`, summing a complete
output analyser gives `W_fi = |F_fi|²[|a₊|²(1 + h) + |a₋|²(1 − h)]/2`." The flavour amplitude `F_fi` is the
projection `⟨φ_f, cos(πξ/L)φ_i⟩` (agent B's certified `flavour_multiplication_matrix`) and the joint weight is
the complete analyser sum with that amplitude. Audit (LEAN-3, M): "The joint channel weight: the multiplication
matrix is proved, but the complete-analyser sum is assumed as hd_weight's starting expression (as T.CONNECT.HD)." -/
def Pilot.Faithful.T_PAIR_fl_sp : Prop :=
  ∀ (L : ℝ) (f i : ℕ), 0 < L → 0 < f → 0 < i →
  ∀ (n : ℕ) (N V : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) (ap am : ℂ),
    N.IsHermitian → N * N = 1 → V * Vᴴ = 1 → star u ⬝ᵥ u = 1 →
    1 / L * ∫ ξ in (0:ℝ)..L, (Real.sqrt 2 * Real.sin (f * Real.pi / L * ξ)) *
        (Real.cos (Real.pi / L * ξ) * (Real.sqrt 2 * Real.sin (i * Real.pi / L * ξ))) =
      ((if f = i + 1 then 1 else 0) + (if f + 1 = i then 1 else 0)) / 2 ∧
    ∑ k, (Complex.normSq (((1 / L * ∫ ξ in (0:ℝ)..L, (Real.sqrt 2 * Real.sin (f * Real.pi / L * ξ)) *
          (Real.cos (Real.pi / L * ξ) * (Real.sqrt 2 * Real.sin (i * Real.pi / L * ξ))) : ℝ) : ℂ) * ap *
          (Vᴴ.mulVec (((1 / 2 : ℂ) • (1 + N)).mulVec u)) k) +
        Complex.normSq (((1 / L * ∫ ξ in (0:ℝ)..L, (Real.sqrt 2 * Real.sin (f * Real.pi / L * ξ)) *
          (Real.cos (Real.pi / L * ξ) * (Real.sqrt 2 * Real.sin (i * Real.pi / L * ξ))) : ℝ) : ℂ) * am *
          (Vᴴ.mulVec (((1 / 2 : ℂ) • (1 - N)).mulVec u)) k)) =
      (((if f = i + 1 then 1 else 0) + (if f + 1 = i then 1 else 0)) / 2 : ℝ) ^ 2 / 2 *
        (Complex.normSq ap * (1 + (star u ⬝ᵥ N.mulVec u).re) +
          Complex.normSq am * (1 - (star u ⬝ᵥ N.mulVec u).re))

theorem Pilot.Closed.T_PAIR_fl_sp : Pilot.Faithful.T_PAIR_fl_sp := by
  intro L f i hL hf hi n N V u ap am hN hNN hV hu
  have hF := Patterns.Analysis.Spectra.flavour_multiplication_matrix hL hf hi
  refine ⟨hF, ?_⟩
  set Ff : ℝ := 1 / L * ∫ ξ in (0:ℝ)..L, (Real.sqrt 2 * Real.sin (f * Real.pi / L * ξ)) *
    (Real.cos (Real.pi / L * ξ) * (Real.sqrt 2 * Real.sin (i * Real.pi / L * ξ))) with hFf
  have := (Pilot.Closed.T_CONNECT_HD n N V u (Ff : ℂ) ap am hN hNN hV hu).2.2.2.2.2.2.2.1
  rw [this, Complex.normSq_ofReal, hF]
  ring
