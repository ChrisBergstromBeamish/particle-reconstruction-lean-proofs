import Mathlib

/-!
# Exact algebra of readiness A (agent A, LEAN-2A)

Certified module. It imports only `Mathlib`. Every theorem is a statement about
exact real or rational algebra, finite sets or functions. A physical premise
enters only as a named hypothesis whose docstring gives the label the
documents give it (rule 7: DERIVED, OBSERVED, EXPLANATION, HINT, IMPORT,
UNTRACED).

Source aliases (contract A1): Q = `work/III-pat-q.md`, C = `work/III-pat-col.md`,
F = `work/III-pat-fl.md`, S = `work/III-pat-sp.md`, I = `work/III-pat-in.md`,
G = `work/III-pat-gc.md`, E = `work/III-pat-ec.md`, T = `work/III-patterns.md`.
A locator such as Q262 is the one-based line of the frozen file.
-/

namespace Patterns.Finite.Algebra

open Real

/-! ## Q.ELL : one electric mode (Q254-283, T289) -/

/-- The value-plane area form `ε(x, y) = x₁ y₂ - x₂ y₁` (Q262). -/
def eps (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- Euclidean squared length on the value plane `ℝ²`. -/
def sq2 (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- Single-mode displacement `X(τ) = (A cos ωτ, B sin ωτ)` (Q272). -/
noncomputable def modeX (A B ω τ : ℝ) : ℝ × ℝ := (A * Real.cos (ω * τ), B * Real.sin (ω * τ))

/-- Its velocity, the derivative proved in `modeX_hasDerivAt`. -/
noncomputable def modeV (A B ω τ : ℝ) : ℝ × ℝ :=
  (-(A * ω) * Real.sin (ω * τ), B * ω * Real.cos (ω * τ))

/-- Q.ELL, intermediate step: `modeV` is the time derivative of `modeX`. -/
theorem modeX_hasDerivAt (A B ω τ : ℝ) :
    HasDerivAt (fun t => modeX A B ω t) (modeV A B ω τ) τ := by
  have h1 : HasDerivAt (fun t => A * Real.cos (ω * t)) (-(A * ω) * Real.sin (ω * τ)) τ := by
    have := (((hasDerivAt_id' τ).const_mul ω).cos).const_mul A
    convert this using 1
    ring
  have h2 : HasDerivAt (fun t => B * Real.sin (ω * t)) (B * ω * Real.cos (ω * τ)) τ := by
    have := (((hasDerivAt_id' τ).const_mul ω).sin).const_mul B
    convert this using 1
    ring
  exact h1.prodMk h2

/-- Q.ELL, equation (1) at Q274-277 by direct substitution: with `P = μ Ẋ`,
`J = ε(X, P) = μ ω A B` and `E = (μ/2)(|Ẋ|² + ω²|X|²) = μ ω² (A² + B²)/2`
at every clock reading `τ`. -/
theorem single_mode_readings (μ A B ω τ : ℝ) :
    eps (modeX A B ω τ) (μ • modeV A B ω τ) = μ * ω * A * B ∧
    μ / 2 * (sq2 (modeV A B ω τ) + ω ^ 2 * sq2 (modeX A B ω τ)) =
      μ * ω ^ 2 * (A ^ 2 + B ^ 2) / 2 := by
  have h := Real.sin_sq_add_cos_sq (ω * τ)
  constructor
  · simp only [eps, modeX, modeV, Prod.smul_mk, smul_eq_mul]
    linear_combination (μ * ω * A * B) * h
  · simp only [sq2, modeX, modeV]
    linear_combination (μ / 2 * ω ^ 2 * (A ^ 2 + B ^ 2)) * h

/-- The single-mode circulation `J = μωAB` (equation (1)). -/
def modeJ (μ ω A B : ℝ) : ℝ := μ * ω * A * B

/-- The single-mode energy `E = μω²(A²+B²)/2` (equation (1)). -/
noncomputable def modeE (μ ω A B : ℝ) : ℝ := μ * ω ^ 2 * (A ^ 2 + B ^ 2) / 2

/-- Q.ELL, D1 signature `ellipse_floor`: the modal energy floor `ω|J| ≤ E` (Q266-269). -/
theorem ellipse_floor (μ ω A B : ℝ) (hm : 0 < μ) (hw : 0 < ω) :
    ω * |μ * ω * A * B| ≤ μ * ω ^ 2 * (A ^ 2 + B ^ 2) / 2 := by
  have hab : 2 * |A * B| ≤ A ^ 2 + B ^ 2 := by
    rcases abs_cases (A * B) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (A - B), sq_nonneg (A + B)]
  have hpos : 0 ≤ μ * ω ^ 2 := by positivity
  have : ω * |μ * ω * A * B| = μ * ω ^ 2 * |A * B| := by
    rw [show μ * ω * A * B = (μ * ω) * (A * B) by ring, abs_mul, abs_of_pos (mul_pos hm hw)]
    ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hab hpos]

/-- Q.ELL, Q279: the pairs `(r,r), (r,-r), (√2 r, 0)` have the same energy and
respectively positive, negative and zero circulation (positive for `r ≠ 0`). -/
theorem three_senses (μ ω r : ℝ) :
    modeE μ ω r r = μ * ω ^ 2 * r ^ 2 ∧ modeE μ ω r (-r) = μ * ω ^ 2 * r ^ 2 ∧
    modeE μ ω (Real.sqrt 2 * r) 0 = μ * ω ^ 2 * r ^ 2 ∧
    modeJ μ ω r r = μ * ω * r ^ 2 ∧ modeJ μ ω r (-r) = -(μ * ω * r ^ 2) ∧
    modeJ μ ω (Real.sqrt 2 * r) 0 = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [modeE, modeJ] <;> ring_nf
  rw [h2]; ring

/-- Q.ELL, Q279: the circular witness `r² = |q|/(κμω)` has `κ J = |q|`
(positive sense). `κ > 0` is the signed charge per circulation of P5 (UNTRACED). -/
theorem circular_witness (κ μ ω q : ℝ) (hk : 0 < κ) (hm : 0 < μ) (hw : 0 < ω) :
    let r := Real.sqrt (|q| / (κ * μ * ω))
    κ * modeJ μ ω r r = |q| := by
  intro r
  have hden : 0 < κ * μ * ω := by positivity
  have hr : r ^ 2 = |q| / (κ * μ * ω) := Real.sq_sqrt (div_nonneg (abs_nonneg q) hden.le)
  simp only [modeJ]
  have : κ * (μ * ω * r * r) = (κ * μ * ω) * r ^ 2 := by ring
  rw [this, hr]
  field_simp

/-- Q.ELL, sector table Q285-294: with `A = a r₀, B = b r₀`, `r₀² = s/(μω)`,
the readings are `J = s·ab` and `E = ω s (a²+b²)/2`. -/
theorem sector_scaling (μ ω s a b r0 : ℝ) (hm : 0 < μ) (hw : 0 < ω)
    (hr : r0 ^ 2 = s / (μ * ω)) :
    modeJ μ ω (a * r0) (b * r0) = s * (a * b) ∧
    modeE μ ω (a * r0) (b * r0) = ω * s * ((a ^ 2 + b ^ 2) / 2) := by
  have hmw : μ * ω ≠ 0 := (mul_pos hm hw).ne'
  constructor
  · simp only [modeJ]
    have : μ * ω * (a * r0) * (b * r0) = (μ * ω) * r0 ^ 2 * (a * b) := by ring
    rw [this, hr]; field_simp
  · simp only [modeE]
    have : μ * ω ^ 2 * ((a * r0) ^ 2 + (b * r0) ^ 2) / 2 =
        ω * ((μ * ω) * r0 ^ 2) * ((a ^ 2 + b ^ 2) / 2) := by ring
    rw [this, hr]; field_simp

/-- Q.ELL, the five rows of the sector table Q288-294 in the normalized amplitudes
`a = A/r₀, b = B/r₀`: `(J/s, E/(ω s)) = (ab, (a²+b²)/2)` equals
`(-2,2), (-1,1), (0,1), (1,1), (2,2)`. -/
theorem sector_rows :
    (Real.sqrt 2 * (-Real.sqrt 2), (Real.sqrt 2 ^ 2 + (-Real.sqrt 2) ^ 2) / 2) = ((-2 : ℝ), (2 : ℝ)) ∧
    ((1 : ℝ) * (-1), ((1 : ℝ) ^ 2 + (-1) ^ 2) / 2) = ((-1 : ℝ), (1 : ℝ)) ∧
    (Real.sqrt 2 * 0, (Real.sqrt 2 ^ 2 + 0 ^ 2) / 2) = ((0 : ℝ), (1 : ℝ)) ∧
    ((1 : ℝ) * 1, ((1 : ℝ) ^ 2 + 1 ^ 2) / 2) = ((1 : ℝ), (1 : ℝ)) ∧
    (Real.sqrt 2 * Real.sqrt 2, (Real.sqrt 2 ^ 2 + Real.sqrt 2 ^ 2) / 2) = ((2 : ℝ), (2 : ℝ)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.mk.injEq, neg_sq, h2, h2', mul_neg] <;> norm_num

/-- Q.ELL and Q.SHARE: the single-mode reading pair `(J, E/ω)` ranges exactly over
`{(J, I) : |J| ≤ I}` (realizability, with `ellipse_floor` for the converse). -/
theorem single_mode_realizable (μ ω J I : ℝ) (hm : 0 < μ) (hw : 0 < ω) :
    (∃ A B : ℝ, modeJ μ ω A B = J ∧ modeE μ ω A B / ω = I) ↔ |J| ≤ I := by
  constructor
  · rintro ⟨A, B, hJ, hI⟩
    have hf := ellipse_floor μ ω A B hm hw
    have hE : modeE μ ω A B = I * ω := by rw [← hI]; field_simp
    simp only [modeJ] at hJ
    simp only [modeE] at hE
    rw [hJ, hE] at hf
    nlinarith [abs_nonneg J]
  · intro h
    have hc : 0 < μ * ω := mul_pos hm hw
    have hp : 0 ≤ 2 * (I + J) / (μ * ω) := div_nonneg (by linarith [neg_abs_le J]) hc.le
    have hn : 0 ≤ 2 * (I - J) / (μ * ω) := div_nonneg (by linarith [le_abs_self J]) hc.le
    set p := Real.sqrt (2 * (I + J) / (μ * ω))
    set m := Real.sqrt (2 * (I - J) / (μ * ω))
    have hp2 : p ^ 2 = 2 * (I + J) / (μ * ω) := Real.sq_sqrt hp
    have hm2 : m ^ 2 = 2 * (I - J) / (μ * ω) := Real.sq_sqrt hn
    refine ⟨(p + m) / 2, (p - m) / 2, ?_, ?_⟩
    · simp only [modeJ]
      have : μ * ω * ((p + m) / 2) * ((p - m) / 2) = (μ * ω) * (p ^ 2 - m ^ 2) / 4 := by ring
      rw [this, hp2, hm2]; field_simp; ring
    · simp only [modeE]
      have : μ * ω ^ 2 * (((p + m) / 2) ^ 2 + ((p - m) / 2) ^ 2) / 2 / ω =
          (μ * ω) * (p ^ 2 + m ^ 2) / 4 := by field_simp; ring
      rw [this, hp2, hm2]; field_simp; ring

/-- Q.SHARE, D1 signature `signed_shares`: equation (3) at Q300-303. -/
theorem signed_shares (J I j : ℝ) (h : |J| ≤ I) :
    |j| + |J - j| ≤ I ↔ (J - I) / 2 ≤ j ∧ j ≤ (J + I) / 2 := by
  constructor
  · intro hs
    have h1 := le_abs_self j
    have h2 := neg_abs_le j
    have h3 := le_abs_self (J - j)
    have h4 := neg_abs_le (J - j)
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    have hJ1 := le_abs_self J
    have hJ2 := neg_abs_le J
    rcases abs_cases j with ⟨hj, _⟩ | ⟨hj, _⟩ <;>
      rcases abs_cases (J - j) with ⟨hk, _⟩ | ⟨hk, _⟩ <;> rw [hj, hk] <;> linarith

/-- Q.SHARE, sufficiency at Q304: on the range (3) two circular modes carrying
`j` and `J - j` and a line mode carrying the unused ordinary action realize the
share. Each pair is `(signed action Jₙ, ordinary action Iₙ = Eₙ/ωₙ)`, and each
satisfies the single-mode condition `|Jₙ| ≤ Iₙ` of `single_mode_realizable`. -/
theorem share_realization (J I j : ℝ) (h : |J| ≤ I)
    (hj : (J - I) / 2 ≤ j ∧ j ≤ (J + I) / 2) :
    ∃ a : Fin 3 → ℝ × ℝ, (∀ n, |(a n).1| ≤ (a n).2) ∧ (a 0).1 = j ∧ (a 0).2 = |j| ∧
      (a 1).2 = |(a 1).1| ∧ (a 2).1 = 0 ∧ ∑ n, (a n).1 = J ∧ ∑ n, (a n).2 = I := by
  have hb := (signed_shares J I j h).mpr hj
  refine ⟨![(j, |j|), (J - j, |J - j|), (0, I - |j| - |J - j|)], ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro n
    fin_cases n <;> simp
    linarith
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]

/-- Q.SHARE, Q309-321: the three-mode example. With `ωₙ = n ω₁`, squared radii
`rₙ² = (s/(μω₁))·(2/3, 1/3, 1/9)` and senses `(+,+,-)`, a circular mode has
`Jₙ = σₙ μ ωₙ rₙ²` and `Eₙ = μ ωₙ² rₙ²`. The readings are
`J/s = (2/3, 2/3, -1/3)`, `E/(ω₁ s) = (2/3, 4/3, 1)`, `J_Q = s`, `I = 5s/3`, `E_Q = 3 ω₁ s`. -/
theorem three_mode_example (μ ω₁ s : ℝ) (hm : 0 < μ) (hw : 0 < ω₁) :
    let c : Fin 3 → ℝ := ![2/3, 1/3, 1/9]
    let σ : Fin 3 → ℝ := ![1, 1, -1]
    let ω : Fin 3 → ℝ := fun n => ((n : ℕ) + 1 : ℝ) * ω₁
    let r2 : Fin 3 → ℝ := fun n => s / (μ * ω₁) * c n
    let Jn : Fin 3 → ℝ := fun n => σ n * μ * ω n * r2 n
    let En : Fin 3 → ℝ := fun n => μ * ω n ^ 2 * r2 n
    (Jn 0 = 2/3 * s ∧ Jn 1 = 2/3 * s ∧ Jn 2 = -(1/3) * s) ∧
    (En 0 = 2/3 * (ω₁ * s) ∧ En 1 = 4/3 * (ω₁ * s) ∧ En 2 = 1 * (ω₁ * s)) ∧
    (∑ n, Jn n = s) ∧ (∑ n, En n / ω n = 5/3 * s) ∧ (∑ n, En n = 3 * (ω₁ * s)) := by
  intro c σ ω r2 Jn En
  have hm' : μ ≠ 0 := hm.ne'
  have hw' : ω₁ ≠ 0 := hw.ne'
  simp only [Jn, En, ω, r2, c, σ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Q.SHARE, Q317: reflection of the value plane reverses every signed action and
preserves every energy (`ε(Rx, Ry) = -ε(x, y)`, `|Rx|² = |x|²` for `R(a,b) = (a,-b)`). -/
theorem reflection_reverses (x y : ℝ × ℝ) :
    eps (x.1, -x.2) (y.1, -y.2) = -eps x y ∧ sq2 (x.1, -x.2) = sq2 x := by
  constructor <;> simp only [eps, sq2] <;> ring

/-- Q.SHARE, Q322: the ordinary-action counterexample. Circular actions `2s/3` and
`s/3` of opposite sense in one mode give ordinary action `s` and signed action `s/3`,
and `s/3` is no integer multiple of `s ≠ 0`. -/
theorem ordinary_action_counterexample (s : ℝ) (hs : s ≠ 0) :
    (2 * s / 3 + s / 3 = s) ∧ (2 * s / 3 - s / 3 = s / 3) ∧ ¬ ∃ m : ℤ, s / 3 = m * s := by
  refine ⟨by ring, by ring, ?_⟩
  rintro ⟨m, hm⟩
  have h1 : (m : ℝ) = 1 / 3 := by
    have := hm
    field_simp at this
    linarith [this]
  have h3 : (3 : ℝ) * m = 1 := by rw [h1]; norm_num
  have h4 : (3 : ℤ) * m = 1 := by exact_mod_cast h3
  omega

/-- Q.SHARE, Q306 (isolated versus component distinction): for coincident coherent
contributions the circulation retains the cross terms. -/
theorem eps_add (x y p q : ℝ × ℝ) :
    eps (x + y) (p + q) = eps x p + eps y q + (eps x q + eps y p) := by
  simp only [eps, Prod.fst_add, Prod.snd_add]; ring

/-! ## Q.DELTA, Q.REVERSE (Q346-350, Q454-458, Q681, Q748) and E1 `Q.REVERSE.UNIT` -/

/-- Q.DELTA, Q346: `Q_k = (N-k)Q_u + k(Q_u - 1) = N Q_u - k` on H-ADD (UNTRACED selection). -/
theorem delta_share_identity (N k Qu : ℚ) : (N - k) * Qu + k * (Qu - 1) = N * Qu - k := by ring

/-- Q.DELTA, D1 signature `delta_exhaustion`: if the `N+1` values `N u - k` exhaust
the four charges `2, 1, 0, -1`, then `N = 3, u = 2/3, u - 1 = -1/3` (Q347). -/
theorem delta_exhaustion (N : ℕ) (u : ℚ)
    (h : (Finset.range (N+1)).image (fun k : ℕ => (N:ℚ)*u-k) =
         ({2,1,0,-1} : Finset ℚ)) :
    N = 3 ∧ u = 2/3 ∧ u-1 = -1/3 := by
  have hinj : Function.Injective (fun k : ℕ => (N:ℚ)*u-k) := by
    intro a b hab
    simp only [sub_right_inj, Nat.cast_inj] at hab
    exact hab
  have hcard := congrArg Finset.card h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  have h4 : ({2,1,0,-1} : Finset ℚ).card = 4 := by decide
  have hN : N = 3 := by omega
  have hmem0 : (N:ℚ)*u - ((0:ℕ):ℚ) ∈ ({2,1,0,-1} : Finset ℚ) := by
    rw [← h]; exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩
  have hmem2 : (2:ℚ) ∈ (Finset.range (N+1)).image (fun k : ℕ => (N:ℚ)*u-k) := by
    rw [h]; simp
  obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp hmem2
  have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg k
  rw [hN] at hmem0 hk2
  push_cast at hmem0 hk2
  simp only [sub_zero, Finset.mem_insert, Finset.mem_singleton] at hmem0
  have hge : (2:ℚ) ≤ 3 * u := by linarith
  have hu : u = 2/3 := by
    rcases hmem0 with h0 | h0 | h0 | h0 <;> linarith
  exact ⟨hN, hu, by rw [hu]; norm_num⟩

/-- Q.DELTA, Q348: the two nucleon equations `2u + d = 1, u + 2d = 0` are
equivalent to `u = 2/3, d = -1/3` (their inversion on the two-and-one compositions). -/
theorem nucleon_inverse (u d : ℚ) : (2*u + d = 1 ∧ u + 2*d = 0) ↔ (u = 2/3 ∧ d = -1/3) := by
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Q.DELTA, Q348-349: the two pion relations follow from H-ADD's one-unit
difference `u - d = 1` and the charge reversal of a reversed share, for any share values. -/
theorem pion_relations (u d : ℚ) (hdiff : u - d = 1) : u + (-d) = 1 ∧ d + (-u) = -1 := by
  constructor <;> linarith

/-- Q.REVERSE, D1 signature `reversed_proton`: the signed reversed proton. -/
theorem reversed_proton (u d : ℚ) : 2*(-u)+(-d) = -(2*u+d) := by ring

/-- Q.REVERSE, D1 signature `reversed_proton_unit`: with the measured proton total. -/
theorem reversed_proton_unit (u d : ℚ) (hp : 2*u+d = 1) :
    2*(-u)+(-d) = -1 := by linarith

/-- E1 `Q.REVERSE.UNIT`, D1 signature `difference_alone_counterexample`: the one-unit
difference does not fix the antiproton value `-1` (in-domain test `u = 1, d = 0`). -/
theorem difference_alone_counterexample :
    ∃ u d : ℚ, u-d = 1 ∧ -(2*u+d) ≠ -1 := ⟨1, 0, by norm_num, by norm_num⟩

/-- E1 `Q.REVERSE.UNIT`, the exact value of the in-domain test: `-(2·1+0) = -2`. -/
theorem difference_alone_value : -(2*(1:ℚ)+0) = -2 := by norm_num

/-- E1 `Q.REVERSE.UNIT`, the exact closing relationship: under the one-unit difference,
the antiproton relation `-(2u+d) = -1` holds iff the proton total `2u+d = 1` holds,
iff `u = 2/3` (DN-4 thirds). -/
theorem antiproton_closure (u d : ℚ) (hdiff : u - d = 1) :
    (-(2*u+d) = -1 ↔ 2*u+d = 1) ∧ (2*u+d = 1 ↔ u = 2/3 ∧ d = -1/3) := by
  constructor
  · constructor <;> intro h <;> linarith
  · constructor
    · intro h; constructor <;> linarith
    · rintro ⟨rfl, rfl⟩; norm_num

/-- E1 `Q.REVERSE.UNIT`, Q468: the signed-circle inverse `κ = q_c ω / E_c` uses the
positive reference orientation. A circle of sense `σ = ±1` has `q_c = σ κ E_c/ω`;
the orientation-free formula returns `σ κ`. -/
theorem signed_circle_inverse (κ ω Ec σ : ℝ) (hw : ω ≠ 0) (hE : Ec ≠ 0) :
    (σ * κ * Ec / ω) * ω / Ec = σ * κ := by field_simp

/-! ## C.CONE, C.FIBRE, C.SPLIT (C358-424) -/

/-- C.CONE, D1 signature `colour_cone`: `e± = (e ± νj)/2` are nonnegative exactly on `e ≥ ν|j|`. -/
theorem colour_cone (ν e j : ℝ) (hn : 0 < ν) :
    (∃ ep em : ℝ, 0 ≤ ep ∧ 0 ≤ em ∧ ep+em=e ∧ ep-em=ν*j) ↔
    ν*|j| ≤ e := by
  constructor
  · rintro ⟨ep, em, hp, hm, hs, hd⟩
    rcases abs_cases j with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  · intro h
    refine ⟨(e + ν*j)/2, (e - ν*j)/2, ?_, ?_, by ring, by ring⟩
    · have : -(ν * j) ≤ ν * |j| := by nlinarith [neg_abs_le j]
      linarith
    · have : ν * j ≤ ν * |j| := by nlinarith [le_abs_self j]
      linarith

/-- C.CONE, the directional energies solve the two linear equations uniquely (C373-375). -/
theorem colour_directional_unique (ν e j ep em : ℝ) (hn : 0 < ν)
    (hs : ep + em = e) (hd : ep - em = ν * j) :
    ep = (e + ν*j)/2 ∧ em = (e - ν*j)/2 := by
  constructor <;> linarith

/-- C.CONE, C391-392: at specified ordinary action `I = Σ xₘ` on half-odd bands
(`|m| ≥ 1/2`, `xₘ = |bₘ|² ≥ 0`), the energy `E = ν Σ |m| xₘ` satisfies `E ≥ νI/2`. -/
theorem colour_fixed_action_floor {ι : Type*} (S : Finset ι) (m x : ι → ℝ) (ν : ℝ)
    (hn : 0 < ν) (hm : ∀ i ∈ S, 1/2 ≤ |m i|) (hx : ∀ i ∈ S, 0 ≤ x i) :
    ν * (∑ i ∈ S, x i) / 2 ≤ ν * ∑ i ∈ S, |m i| * x i := by
  have : (∑ i ∈ S, x i) / 2 ≤ ∑ i ∈ S, |m i| * x i := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [hm i hi, hx i hi]
  nlinarith

/-- C.SPLIT, C392-393: two adjacent half-odd bands with a directional split realize
every triple `(I, E, j)` with `I > 0`, `E ≥ νI/2`, `E ≥ ν|j|` on coefficient data.
The four weights are `(x_{+a}, x_{-a}, x_{+b}, x_{-b})` on the bands `a, b = a + 1`,
`a = ⌊E/(νI) - 1/2⌋ + 1/2`; then `Σx = I`, `ν Σ|m|x = E`, `Σ m x = j`. -/
theorem colour_two_band_realization (ν I E j : ℝ) (hn : 0 < ν) (hI : 0 < I)
    (hE : ν * I / 2 ≤ E) (hj : ν * |j| ≤ E) :
    ∃ a : ℝ, 1/2 ≤ a ∧ (∃ k : ℤ, a = k + 1/2) ∧
      ∃ xpa xma xpb xmb : ℝ, 0 ≤ xpa ∧ 0 ≤ xma ∧ 0 ≤ xpb ∧ 0 ≤ xmb ∧
        xpa + xma + xpb + xmb = I ∧
        ν * (a * (xpa + xma) + (a + 1) * (xpb + xmb)) = E ∧
        a * (xpa - xma) + (a + 1) * (xpb - xmb) = j := by
  have hνI : 0 < ν * I := mul_pos hn hI
  have hEpos : 0 < E := by linarith
  set c := E / (ν * I) with hc
  have hc2 : 1/2 ≤ c := by rw [hc, le_div_iff₀ hνI]; linarith
  set k : ℤ := ⌊c - 1/2⌋ with hk
  set a : ℝ := k + 1/2 with ha
  have hfl1 : (k : ℝ) ≤ c - 1/2 := Int.floor_le _
  have hfl2 : c - 1/2 < k + 1 := Int.lt_floor_add_one _
  have hk0 : (0 : ℤ) ≤ k := by
    rw [hk]; exact Int.floor_nonneg.mpr (by linarith)
  have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  have ha1 : 1/2 ≤ a := by rw [ha]; linarith
  have hac : a ≤ c := by rw [ha]; linarith
  have hcb : c < a + 1 := by rw [ha]; linarith
  -- band shares: xa = I (a+1-c), xb = I (c-a)
  set xa := I * (a + 1 - c)
  set xb := I * (c - a)
  have hxa : 0 ≤ xa := mul_nonneg hI.le (by linarith)
  have hxb : 0 ≤ xb := mul_nonneg hI.le (by linarith)
  have hjE : |ν * j / E| ≤ 1 := by
    rw [abs_div, abs_of_pos hEpos, abs_mul, abs_of_pos hn, div_le_one hEpos]; exact hj
  set f := ν * j / E
  have hf1 : -1 ≤ f := (abs_le.mp hjE).1
  have hf2 : f ≤ 1 := (abs_le.mp hjE).2
  refine ⟨a, ha1, ⟨k, rfl⟩, xa * (1 + f) / 2, xa * (1 - f) / 2, xb * (1 + f) / 2, xb * (1 - f) / 2,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · simp only [xa, xb]; ring
  · have hcE : c * (ν * I) = E := by rw [hc]; field_simp
    simp only [xa, xb]
    have : ν * (a * (I * (a + 1 - c) * (1 + f) / 2 + I * (a + 1 - c) * (1 - f) / 2) +
        (a + 1) * (I * (c - a) * (1 + f) / 2 + I * (c - a) * (1 - f) / 2)) = c * (ν * I) := by ring
    rw [this, hcE]
  · have hcE : c * (ν * I) = E := by rw [hc]; field_simp
    simp only [xa, xb, f]
    have : a * (I * (a + 1 - c) * (1 + ν * j / E) / 2 - I * (a + 1 - c) * (1 - ν * j / E) / 2) +
        (a + 1) * (I * (c - a) * (1 + ν * j / E) / 2 - I * (c - a) * (1 - ν * j / E) / 2) =
        (c * (ν * I)) * j / E := by ring
    rw [this, hcE]; field_simp

/-- C.CONE examples at `ν = 2` (C397-409): `(E,J) = (1/2, 0)` from `E± = 1/4`;
`(1, 1/4)` from `e± = 3/4, 1/4`; reflection gives `(1, -1/4)`; the trial
`j = 3/4` at `e = 1` gives `e₋ = -1/4 < 0`, so `3/4` is outside the `E = 1`
interval `[-1/2, 1/2]`. -/
theorem colour_examples :
    ((1:ℚ)/4 + 1/4 = 1/2 ∧ ((1:ℚ)/4 - 1/4) / 2 = 0) ∧
    ((3:ℚ)/4 + 1/4 = 1 ∧ ((3:ℚ)/4 - 1/4) / 2 = 1/4) ∧
    ((1:ℚ)/4 + 3/4 = 1 ∧ ((1:ℚ)/4 - 3/4) / 2 = -1/4) ∧
    ((1:ℚ) - 2 * (3/4)) / 2 = -1/4 ∧ ¬ ((2:ℚ) * |(3:ℚ)/4| ≤ 1) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, ?_⟩
  rw [abs_of_pos (by norm_num)]; norm_num

/-- C.SPLIT, C411-415: three resolved harmonics `m = 1/2, 3/2, 5/2` with
`|aₘ|² = 1/(24 m²)`, `ωₘ = 2m` (`a = M = 1, ν = 2`): each `Eₘ = 1/6`, `Jₘ = 1/12`,
whole `E = 1/2, J = 1/4`, shares `Jₘ/J_* = 1/3` at `J_* = Mν/8 = 1/4`. -/
theorem three_harmonics :
    let ms : Fin 3 → ℚ := ![1/2, 3/2, 5/2]
    let a2 : Fin 3 → ℚ := fun i => 1 / (24 * ms i ^ 2)
    let Em : Fin 3 → ℚ := fun i => (2 * ms i) ^ 2 * a2 i
    let Jm : Fin 3 → ℚ := fun i => (2 * ms i) * ms i * a2 i
    (∀ i, Em i = 1/6) ∧ (∀ i, Jm i = 1/12) ∧ ∑ i, Em i = 1/2 ∧ ∑ i, Jm i = 1/4 ∧
      (∀ i, Jm i / ((1:ℚ) * 2 / 8) = 1/3) := by
  intro ms a2 Em Jm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [Em, a2, ms] <;> norm_num
  · intro i; fin_cases i <;> simp [Jm, a2, ms] <;> norm_num
  · simp [Em, a2, ms, Fin.sum_univ_succ]; norm_num
  · simp [Jm, a2, ms, Fin.sum_univ_succ]; norm_num
  · intro i; fin_cases i <;> simp [Jm, a2, ms] <;> norm_num

/-- C.SPLIT, C415: splitting the positive-direction energy `1/2` into `k ≥ 1` positive
harmonics with `Eₘ = 1/(2k)`, `Jₘ = Eₘ/ν` (`ν = 2`) preserves `E = 1/2, J = 1/4`. -/
theorem k_harmonics (k : ℕ) (hk : 0 < k) :
    (∑ _i : Fin k, (1:ℚ) / (2 * k)) = 1/2 ∧ (∑ _i : Fin k, ((1:ℚ) / (2 * k)) / 2) = 1/4 := by
  have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor <;> field_simp <;> ring

/-- C.SPLIT, C417: on distinct bands, energies `ν max(t,0)` and `ν max(-t,0)` realize
the signed action `t` exactly (`(E_h - E_{-h})/ν = t`). -/
theorem band_signed_action (ν t : ℝ) (hn : 0 < ν) :
    (ν * max t 0 - ν * max (-t) 0) / ν = t ∧ 0 ≤ ν * max t 0 ∧ 0 ≤ ν * max (-t) 0 := by
  refine ⟨?_, by positivity, by positivity⟩
  have key : ν * max t 0 - ν * max (-t) 0 = ν * t := by
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [key]; field_simp

/-- C.SPLIT, C417: five arbitrary signed values are compensated by a sixth,
`t₆ = -Σ tᵢ`, giving zero total. -/
theorem sixth_compensates (t : Fin 5 → ℝ) :
    (∑ i, t i) + (-(∑ i, t i)) = 0 := by ring

/-- C.FIBRE, D1 signature `factors_on_fibres` (C419-421): a classified value factors
through the reading exactly when it is constant on the reading's fibres. -/
theorem factors_on_fibres {X Y Z : Type*} [Nonempty Z]
    (r : X → Y) (b : X → Z) :
    (∃ f : Y → Z, b = f ∘ r) ↔
    ∀ x y, r x = r y → b x = b y := by
  classical
  constructor
  · rintro ⟨f, rfl⟩ x y h
    simp [Function.comp, h]
  · intro h
    refine ⟨fun y => if hy : ∃ x, r x = y then b hy.choose else Classical.arbitrary Z, ?_⟩
    funext x
    have hx : ∃ x', r x' = r x := ⟨x, rfl⟩
    simp only [Function.comp, dif_pos hx]
    exact (h _ _ hx.choose_spec).symm

/-- C.FIBRE, C421: the common-neutral fixture. If `n, π⁰, n̄` share the reading `J = 0`
and carry the classified counts `b = 1, 0, -1` (BN signed count, IMPORT), no
single-valued `b(J)` exists on that assignment. -/
theorem common_neutral_no_function :
    ¬ ∃ f : ℝ → ℤ, (fun i : Fin 3 => ![(1:ℤ), 0, -1] i) = f ∘ (fun _ : Fin 3 => (0:ℝ)) := by
  rw [factors_on_fibres]
  intro h
  have := h 0 1 rfl
  simp at this

/-! ## F.PREP (F546-588) -/

/-- F546-548: six names and six selected indices admit `6! = 720` bijections, or
`3!·3! = 36` with two fixed groups of three. -/
theorem f_prep_counts : Nat.factorial 6 = 720 ∧ Nat.factorial 3 * Nat.factorial 3 = 36 := by
  decide

/-- F546: three consecutive lines `(a, a+1, a+2)` have adjacent-gap ratio `1` and
outer-to-smaller ratio `2`, both outside the windows `[31.17, 33.22]`, `[31.92, 34.45]`;
the nonconsecutive `(a, a+1, a+33)` has gaps `1, 32`, ratio `32`. -/
theorem f_neutrino_witness (a : ℤ) :
    ((a + 2) - (a + 1)) / ((a + 1) - a) = 1 ∧ ((a + 2) - a) / ((a + 1) - a) = 2 ∧
    ((a + 33) - (a + 1)) / ((a + 1) - a) = 32 ∧
    ¬ ((3117 : ℚ)/100 ≤ 1 ∨ (3192 : ℚ)/100 ≤ 1) ∧ ¬ ((3117 : ℚ)/100 ≤ 2 ∨ (3192 : ℚ)/100 ≤ 2) ∧
    (3117 : ℚ)/100 ≤ 32 ∧ (32 : ℚ) ≤ 3322/100 := by
  refine ⟨by ring_nf; simp, by ring_nf; simp, by ring_nf; simp, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- F582-585: with positive matched action `J_*Ω > 0`, an index `n` fits under `E_max`
(`n J_*Ω ≤ E_max`) exactly when `n ≤ ⌊E_max/(J_*Ω)⌋`, so the ceiling is
`⌊E_max/(J_*Ω)⌋`. -/
theorem f_matched_ceiling (Emax x : ℝ) (hx : 0 < x) (hE : 0 ≤ Emax) (n : ℕ) :
    (n : ℝ) * x ≤ Emax ↔ n ≤ ⌊Emax / x⌋₊ := by
  rw [Nat.le_floor_iff (div_nonneg hE hx.le), le_div_iff₀ hx]

/-! ## C.RANK (C716-739): the alternating count and determinant -/

/-- C.RANK, contract D1 `alternating_three_count`: `C(d,3) > 0` exactly for `d ≥ 3`. -/
theorem alternating_three_count (d : ℕ) :
    0 < Nat.choose d 3 ↔ 3 ≤ d := by
  constructor
  · intro h
    by_contra hc
    have : d < 3 := Nat.lt_of_not_le hc
    rw [Nat.choose_eq_zero_of_lt this] at h
    exact (lt_irrefl 0) h
  · intro h; exact Nat.choose_pos h

/-- C.RANK: the determinant is alternating: exchanging two rows of a `3 × 3` matrix
reverses its sign. -/
theorem det_swap_rows (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) (hij : i ≠ j) :
    (A.submatrix (Equiv.swap i j) id).det = -A.det := by
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

/-! ## S.DEG (S251-266) -/

/-- S.DEG, D1 signature `spin_bidegree_count`: `(p+1)(q+1) - pq = p+q+1` (equation (2)). -/
theorem spin_bidegree_count (p q : ℕ) :
    (p+1)*(q+1)-p*q = p+q+1 := by
  have : (p+1)*(q+1) = p*q + (p+q+1) := by ring
  omega

/-- S.DEG, D1 signature `spin_character_parity`: `ℓ = p+q ≡ k = q-p (mod 2)`, so
`(-1)^{2j} = (-1)^ℓ = (-1)^k` (S259, S263). -/
theorem spin_character_parity (p q : ℕ) :
    ((p+q : ℕ) : ℤ) ≡ ((q : ℤ)-(p : ℤ)) [ZMOD 2] := by
  apply Int.ModEq.symm
  apply (Int.modEq_iff_dvd).mpr
  exact ⟨p, by push_cast; ring⟩

/-- S.DEG, equation (2): the bidegrees with `q - p = k, p + q = ℓ` exist exactly when
`ℓ = |k| + 2h` for some `h ≥ 0`. -/
theorem spin_degree_lattice (k : ℤ) (ℓ : ℕ) :
    (∃ p q : ℕ, (q:ℤ) - p = k ∧ p + q = ℓ) ↔ ∃ h : ℕ, ℓ = k.natAbs + 2*h := by
  constructor
  · rintro ⟨p, q, hk, hl⟩
    refine ⟨min p q, ?_⟩
    rcases le_total p q with h | h
    · rw [min_eq_left h]
      have : k.natAbs = q - p := by omega
      omega
    · rw [min_eq_right h]
      have : k.natAbs = p - q := by omega
      omega
  · rintro ⟨h, hl⟩
    rcases le_total 0 k with hk | hk
    · refine ⟨h, h + k.natAbs, ?_, ?_⟩ <;> omega
    · refine ⟨h + k.natAbs, h, ?_, ?_⟩ <;> omega

/-- S.DEG, S263: the `2j+1 = ℓ+1` weights `2m ∈ {-ℓ, -ℓ+2, …, ℓ}` are distinct. -/
theorem spin_weight_count (ℓ : ℕ) :
    ((Finset.range (ℓ+1)).image (fun i : ℕ => (2*(i:ℤ) - ℓ))).card = ℓ + 1 := by
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  simp only at h
  omega

/-- S.DEG, the witness table S328-344: for each row `(2J, k, ℓ, p, q, ω²/Ω²)` the
bidegree satisfies `q - p = k`, `p + q = ℓ = 2J` and `ω_ℓ²/Ω² = ℓ(ℓ+2)`. -/
def spinWitnessRows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,0,0,0,0), (1,1,1,0,1,3), (2,2,2,0,2,8), (3,1,3,1,2,15), (4,2,4,1,3,24),
   (5,1,5,2,3,35), (6,2,6,2,4,48), (7,1,7,3,4,63), (8,2,8,3,5,80), (9,1,9,4,5,99),
   (10,2,10,4,6,120), (11,1,11,5,6,143), (12,2,12,5,7,168), (13,1,13,6,7,195),
   (15,1,15,7,8,255)]

theorem spin_witness_rows :
    spinWitnessRows.all (fun ⟨twoJ, k, ℓ, p, q, w⟩ =>
      q - p == k && p ≤ q && p + q == ℓ && ℓ == twoJ && ℓ * (ℓ + 2) == w &&
      (twoJ % 2 == k % 2)) = true := by decide

/-- S.DEG, S346: `(ℓ+1)!/(p! q!)` at `p = 1, q = 2` is `12`, the normalization of
`√12 z₂ z̄₁²`, and the squared-frequency gap from the doublet is `15 - 3 = 12`. -/
theorem spin_three_halves_normalization :
    Nat.factorial 4 / (Nat.factorial 1 * Nat.factorial 2) = 12 ∧ 3 * 5 - 1 * 3 = 12 := by
  decide

/-- S.DEG, S283: in the doublet the Bloch identity gives `|S|² = Q²/4` for a coherent
state: `(2 Re(ū₁u₂))² + (2 Im(ū₁u₂))² + (|u₁|²-|u₂|²)² = (|u₁|²+|u₂|²)²`, written in
real coordinates `u₁ = a + i b`, `u₂ = c + i d`. -/
theorem bloch_identity (a b c d : ℝ) :
    (2 * (a*c + b*d)) ^ 2 + (2 * (a*d - b*c)) ^ 2 + ((a^2+b^2) - (c^2+d^2)) ^ 2 =
      ((a^2+b^2) + (c^2+d^2)) ^ 2 := by ring

/-- S.DEG, S283: `|S|² = (Q/2)²·|Bloch vector|² = Q²/4` on a unit spinor. -/
theorem doublet_vector_square (Q a b c d : ℝ) (hu : a^2+b^2+c^2+d^2 = 1) :
    (Q/2 * (2 * (a*c + b*d))) ^ 2 + (Q/2 * (2 * (a*d - b*c))) ^ 2 +
      (Q/2 * ((a^2+b^2) - (c^2+d^2))) ^ 2 = Q^2/4 := by
  have h := bloch_identity a b c d
  have : ((a^2+b^2) + (c^2+d^2)) ^ 2 = 1 := by rw [show (a^2+b^2) + (c^2+d^2) = 1 by linarith]; norm_num
  nlinarith [h, this]

/-- S.DEG, S283: the operator-square result. With `J_a = σ_a/2`,
`J_x² + J_y² + J_z² = (3/4)·1`, so `Q² Σ J_a² = 3Q²/4`. -/
theorem doublet_operator_square :
    let sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let sz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    ((1/2 : ℂ) • sx) * ((1/2 : ℂ) • sx) + ((1/2 : ℂ) • sy) * ((1/2 : ℂ) • sy) +
      ((1/2 : ℂ) • sz) * ((1/2 : ℂ) • sz) = (3/4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro sx sy sz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sx, sy, sz, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply] <;> ring_nf <;>
    simp [Complex.ext_iff] <;> norm_num

/-! ## S.EVENT, S.OWNER (S366-413) -/

/-- S.EVENT, S380-386: in the prepared doublet with `n·S = Q/4`, the shares
`p_σ = (Q + 2σ n·S)/(2Q)` are `3/4, 1/4`; the drive `Γ(9Q/2 + n·S) = 19ΓQ/4`; the
trigger time `s_*/W = 4/(19Γ)` at `Q = s_*`; final buffers `3/2, 1/2` (units `ΓQ`). -/
theorem spin_event_numbers (Q Γ : ℝ) (hQ : 0 < Q) (hΓ : 0 < Γ) :
    (Q + 2 * (Q/4)) / (2*Q) = 3/4 ∧ (Q - 2 * (Q/4)) / (2*Q) = 1/4 ∧
    Γ * (9*Q/2 + Q/4) = 19*Γ*Q/4 ∧ Q / (19*Γ*Q/4) = 4/(19*Γ) ∧
    ((1:ℚ) + 1/4 - (1/4 - 1/2) = 3/2) ∧ ((1:ℚ) + 1/4 - (1/4 + 1/2) = 1/2) := by
  have hQ' := hQ.ne'
  have hΓ' := hΓ.ne'
  refine ⟨?_, ?_, by ring, ?_, by norm_num, by norm_num⟩ <;> field_simp <;> ring

/-- S.EVENT, S384-386 and T.EVENT: the integer allocations `n₊ + n₋ = 1` in
nonnegative integers are exactly `(1,0), (0,1)`. -/
theorem doublet_allocations (np nm : ℕ) : np + nm = 1 ↔ (np, nm) = (1, 0) ∨ (np, nm) = (0, 1) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos np with h0 | h0
    · right; simp [h0] at h ⊢; omega
    · left; simp; omega
  · rintro (h | h) <;> simp [Prod.mk.injEq] at h <;> omega

/-- S.EVENT, S384-386: each supported branch balances energy (buffer, pointer and
spin-interaction changes sum to zero) and the total angular momentum
(`L' = L - (S' - S)` gives `S' + L' = S + L`), with `D_σ = 1/4 - σ/2`. -/
theorem spin_event_balance (σ : ℚ) (S S' L : Fin 3 → ℝ) :
    let D := (1:ℚ)/4 - σ/2
    let buffer' := 1 + 1/4 - D
    (buffer' - 1) + (-(1:ℚ)/4) + D = 0 ∧ (S' + (L - (S' - S))) = S + L := by
  intro D buffer'
  constructor
  · simp only [buffer', D]; ring
  · abel

/-- S.OWNER, S395 and S412: the evaluated central differences of whole rest energies
(S016M, S017M, B033M, evaluated IMPORT) and the endpoints of the listing range. -/
theorem spin_owner_differences :
    (1232 : ℚ) - 938.27208943 = 293.72791057 ∧
    (1230 : ℚ) - 938.27208943 = 291.72791057 ∧ (1234 : ℚ) - 938.27208943 = 295.72791057 ∧
    (1232 : ℚ) - 939.5654219 = 292.4345781 ∧
    (1230 : ℚ) - 939.5654219 = 290.4345781 ∧ (1234 : ℚ) - 939.5654219 = 294.4345781 := by
  norm_num

/-- S.OWNER, equation (8) at S398-401: the identity `ΔD = ΔE_sp + Δ(other + U)` for
distinct owned stores holds by additivity; equation (9) at S405:
`ΔE_sp = Ω s_*(n_Δ √15 - n_p √3)` from `E = n s_* ω_ℓ`, `ω_ℓ = Ω √(ℓ(ℓ+2))`. -/
theorem spin_store_difference (Ω s nD np : ℝ) :
    nD * s * (Ω * Real.sqrt (3 * (3 + 2))) - np * s * (Ω * Real.sqrt (1 * (1 + 2))) =
      Ω * s * (nD * Real.sqrt 15 - np * Real.sqrt 3) := by
  norm_num; ring

/-- S.OWNER, equation (8): for distinct owned stores the whole difference splits. -/
theorem whole_difference_split (Esp Esp' O O' U U' : ℝ) :
    (Esp' + O' + U') - (Esp + O + U) = (Esp' - Esp) + ((O' + U') - (O + U)) := by ring

/-! ## I.MODE, I.OWNER (I286-381, I406-479) -/

/-- I.MODE, equation (1): `E = κ A² n² ν²/2`. Every `e > 0` at every `n ≥ 1` is
attained with `A² = 2e/(κ ωₙ²)`, `ωₙ = nν`. -/
theorem inertia_positive_amplitude (κ ν e : ℝ) (n : ℕ) (hκ : 0 < κ) (hν : 0 < ν)
    (hn : 1 ≤ n) (he : 0 < e) :
    let A := Real.sqrt (2 * e / (κ * ((n:ℝ) * ν) ^ 2))
    κ * A ^ 2 * (n:ℝ) ^ 2 * ν ^ 2 / 2 = e := by
  intro A
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < κ * ((n:ℝ) * ν) ^ 2 := by positivity
  have hA : A ^ 2 = 2 * e / (κ * ((n:ℝ) * ν) ^ 2) := Real.sq_sqrt (by positivity)
  rw [hA]; field_simp <;> ring

/-- I.MODE, I318: `(n, A) ↦ (2n, A/2)` preserves the energy and halves `J = E/(nν)`. -/
theorem inertia_doubling (κ ν A : ℝ) (n : ℝ) (hn : n ≠ 0) (hν : ν ≠ 0) :
    κ * (A/2) ^ 2 * (2*n) ^ 2 * ν ^ 2 / 2 = κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2 ∧
    (κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2) / ((2*n) * ν) =
      ((κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2) / (n * ν)) / 2 := by
  constructor
  · ring
  · field_simp <;> ring

/-- I.MODE, I375: two cycle actions on one returning wave. With `J₁ = s/2, J₂ = s/4`
on modes `n = 1, 2`, a common rotation gives `Q = ΣJ = 3s/4`, one period gives
`E/ν = Σ nⱼ Jⱼ = s`. -/
theorem inertia_two_cycle_actions (s : ℝ) :
    s/2 + s/4 = 3*s/4 ∧ 1 * (s/2) + 2 * (s/4) = s := by
  constructor <;> ring

/-- I.OWNER, I347: the coherent energy on one circle has the cross term; in
particular `E[2u] = 4E[u]` for the quadratic form `E[u] = (κ/2)(a² + ν² b²)` of the
data `(a, b) = (u_τ, u_θ)` at a point (pointwise integrand). -/
theorem inertia_coherent_energy (κ ν a b c d : ℝ) :
    κ/2 * ((a+c)^2 + ν^2*(b+d)^2) =
      κ/2 * (a^2 + ν^2*b^2) + κ/2 * (c^2 + ν^2*d^2) + κ * (a*c + ν^2*(b*d)) ∧
    κ/2 * ((2*a)^2 + ν^2*(2*b)^2) = 4 * (κ/2 * (a^2 + ν^2*b^2)) := by
  constructor <;> ring

/-- I.OWNER, I349-350 and equation V1: a centre term `-q E_I - E_F` with
`q = dτ/dt > 0`, `q² = 1 - V²/C²` (IP3 clock, IMPORT from local special relativity)
gives `P = E_I V/(C² q)`, `H = P V + q E_I + E_F` and
`H² - C²P² = E_I² + 2 E_I E_F / q + E_F²`; if both stores run on the centre clock the
same expression is `(E_I + E_F)²`. -/
theorem inertia_two_carriage (EI EF V C q : ℝ) (hC : 0 < C) (hq : 0 < q)
    (hclock : q ^ 2 = 1 - V ^ 2 / C ^ 2) :
    let P := EI * V / (C ^ 2 * q)
    let H := P * V + q * EI + EF
    H ^ 2 - C ^ 2 * P ^ 2 = EI ^ 2 + 2 * EI * EF / q + EF ^ 2 ∧
    (let P2 := (EI + EF) * V / (C ^ 2 * q)
     let H2 := P2 * V + q * (EI + EF)
     H2 ^ 2 - C ^ 2 * P2 ^ 2 = (EI + EF) ^ 2) := by
  have hC' : C ≠ 0 := hC.ne'
  have hq' : q ≠ 0 := hq.ne'
  have hV : V ^ 2 = C ^ 2 * (1 - q ^ 2) := by rw [hclock]; field_simp <;> ring
  intro P H
  constructor
  · simp only [P, H]
    field_simp
    rw [hV]; ring
  · intro P2 H2
    simp only [P2, H2]
    field_simp
    rw [hV]; ring

/-- I.OWNER, I349-350: at `E_I = 3, E_F = 2` and `V = 0.9 C`, `q = √0.19`, the
two invariant readings are `√(13 + 12/√0.19)`, displayed `6.36631`, and `5`.
This theorem proves the exact bracket `6.366305 < √(13 + 12/√0.19) < 6.366315`. -/
theorem inertia_two_carriage_value :
    6.366305 < Real.sqrt (13 + 12 / Real.sqrt 0.19) ∧
    Real.sqrt (13 + 12 / Real.sqrt 0.19) < 6.366315 ∧ Real.sqrt ((3 + 2 : ℝ) ^ 2) = 5 := by
  have hq1 : (0.43588989 : ℝ) < Real.sqrt 0.19 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hq2 : Real.sqrt 0.19 < 0.4358899 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hqpos : 0 < Real.sqrt 0.19 := by linarith
  have hlow : (13 : ℝ) + 12 / 0.4358899 < 13 + 12 / Real.sqrt 0.19 := by
    have : 12 / 0.4358899 < 12 / Real.sqrt 0.19 := by
      apply div_lt_div_of_pos_left (by norm_num) hqpos hq2
    linarith
  have hhigh : (13 : ℝ) + 12 / Real.sqrt 0.19 < 13 + 12 / 0.43588989 := by
    have : 12 / Real.sqrt 0.19 < 12 / 0.43588989 := by
      apply div_lt_div_of_pos_left (by norm_num) (by norm_num) hq1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    have : (6.366305 : ℝ) ^ 2 < 13 + 12 / 0.4358899 := by norm_num
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    have : (13 : ℝ) + 12 / 0.43588989 < 6.366315 ^ 2 := by norm_num
    linarith
  · rw [Real.sqrt_sq (by norm_num)]; norm_num

/-- I.OWNER, equation (4) at I369: with `D = e + B`, a measured difference constrains
only `(e_i + B_i) - (e_j + B_j)`; for two positive single-store targets any
`e_j > max(0, -d)` and `e_i = e_j + d` realize the difference `d` (I371). -/
theorem inertia_difference_freedom (d ej : ℝ) (h : max 0 (-d) < ej) :
    0 < ej ∧ 0 < ej + d ∧ (ej + d) - ej = d := by
  have h1 : 0 < ej := lt_of_le_of_lt (le_max_left _ _) h
  have h2 : -d < ej := lt_of_le_of_lt (le_max_right _ _) h
  exact ⟨h1, by linarith, by ring⟩

/-- I.OWNER, Higgs branch (I352-354 and the opening table): on the bounded two-store
scalar branch `e_H = D_H`; then equation (1) gives `n (v/a) √κ |A| = √(2 D_H)`.
The printed `15.819608(6953) GeV^{1/2}` is `√(2 D_H)` at the evaluated `D_H`; this
theorem proves the exact relation (the numerical value is in `Patterns.Finite.Numerics`). -/
theorem higgs_preparation_combination (κ ν A n DH : ℝ) (hκ : 0 < κ) (hν : 0 < ν) (hn : 0 < n)
    (hE : κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2 = DH) :
    n * ν * Real.sqrt κ * |A| = Real.sqrt (2 * DH) := by
  rw [← hE]
  have : 2 * (κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2) = (n * ν * Real.sqrt κ * |A|) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hκ.le, sq_abs]; ring
  rw [this, Real.sqrt_sq]
  have := Real.sqrt_nonneg κ
  positivity

/-! ## G.MODE (G316-325, G396-412, G432-442) -/

/-- G.MODE: `ω = n (v/a) √F` with `F = 1 + λχ cos²α > 0` (GP2-GP4, UNTRACED); the
squared-frequency ratios are `F(α)/F(β)`. GP6 (`a = v = κ = λ = χ = n = 1`, G396):
`(1 + 3/4)/(1 + 1/4) = 7/5` between `30°` and `60°`. -/
theorem gc_ratio_30_60 : ((1:ℚ) + 3/4) / (1 + 1/4) = 7/5 := by norm_num

/-- G.MODE, the cosines: `cos² 30° = 3/4`, `cos² 60° = 1/4`, `cos² 45° = 1/2`. -/
theorem gc_cos_squares :
    Real.cos (π/6) ^ 2 = 3/4 ∧ Real.cos (π/3) ^ 2 = 1/4 ∧ Real.cos (π/4) ^ 2 = 1/2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- G.MODE, G432-436: `ω∥²/ω⊥² = 1 + λχ` and `ω₄₅²/ω⊥² = 1 + λχ/2`, from
`ω² = n² (v/a)² (1 + λχ cos²α)` at `α = 0, 45°, 90°`. -/
theorem gc_orientation_ratios (n v a lam chi : ℝ) (hn : n ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) :
    let w2 : ℝ → ℝ := fun c2 => n ^ 2 * (v/a) ^ 2 * (1 + lam * chi * c2)
    w2 1 / w2 0 = 1 + lam * chi ∧ w2 (1/2) / w2 0 = 1 + lam * chi / 2 := by
  intro w2
  simp only [w2]
  constructor <;> field_simp <;> ring

/-- G.MODE, G316-325: `Jₙ = Eₙ/ωₙ` and the tide reading
`q_tid = λ Eₙ cos²(ωₙ s + δ)/F` vanish exactly with `Eₙ` (an empty wave), while
a zero gradient contribution `cos(ωₙs+δ) = 0` gives zero tide at positive energy. -/
theorem gc_tide_reading_zero (lam E F c : ℝ) (hF : 0 < F) :
    lam * E * c ^ 2 / F = 0 ↔ lam = 0 ∨ E = 0 ∨ c = 0 := by
  constructor
  · intro h
    have : lam * E * c ^ 2 = 0 := by
      have := h; field_simp at this; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (pow_eq_zero_iff (by norm_num) |>.mp h1))
  · rintro (h | h | h) <;> simp [h]

/-- G.MODE, G514: the families `(a, v) ↦ (d a, d v)` and `(λ, χ) ↦ (b λ, χ/b)` preserve
every angular frequency `n (v/a) √(1 + λχ cos²α)`. -/
theorem gc_frequency_families (n v a lam chi c2 d b : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (hb : b ≠ 0) :
    n * ((d*v)/(d*a)) * Real.sqrt (1 + (b*lam) * (chi/b) * c2) =
      n * (v/a) * Real.sqrt (1 + lam * chi * c2) := by
  have h1 : (d*v)/(d*a) = v/a := by field_simp
  have h2 : (b*lam) * (chi/b) = lam * chi := by field_simp
  rw [h1, h2]

/-- G.RANK, the external torque inverse on its own branch: `G = K_tor Δθ/ΔS`
inverts the forward relation `Δθ = G ΔS / K_tor` (MET, IMPORT reduction). -/
theorem gc_torque_inverse (G K dS : ℝ) (hK : K ≠ 0) (hS : dS ≠ 0) :
    K * (G * dS / K) / dS = G := by field_simp

/-! ## E.IMAGE (E268-354, E376-429) -/

/-- E.IMAGE: at `B = g q q_s λ C_o`, `U = B sin(ηz)` has `F_z = -dU/dz = -Bη cos(ηz)`
(EQP4, UNTRACED selection; the differentiation is mathematical). -/
theorem ec_force_derivative (B η z : ℝ) :
    HasDerivAt (fun z => B * Real.sin (η * z)) (B * η * Real.cos (η * z)) z := by
  have := (((hasDerivAt_id' z).const_mul η).sin).const_mul B
  convert this using 1
  ring

/-- E.IMAGE: the joint normalized readings `(U/B, F_z/(Bη)) = (sin ηz, -cos ηz)` lie
on the unit circle at nonzero `B, η`; at `B = 0` both readings vanish. -/
theorem ec_joint_unit_circle (B η z : ℝ) (hB : B ≠ 0) (hη : η ≠ 0) :
    (B * Real.sin (η*z) / B) ^ 2 + (-(B * η * Real.cos (η*z)) / (B * η)) ^ 2 = 1 := by
  have h := Real.sin_sq_add_cos_sq (η*z)
  field_simp
  linarith [h]

theorem ec_zero_coupling (η z : ℝ) :
    (0:ℝ) * Real.sin (η*z) = 0 ∧ -((0:ℝ) * η * Real.cos (η*z)) = 0 := by simp

/-- E.IMAGE: at nonzero `B, η` the three phases `ηz = 0, π/2, π` give
`(U, F_z) = (0, -Bη), (B, 0), (0, Bη)`: both signs and zero of the force at equal
free energy. -/
theorem ec_three_phases (B η : ℝ) :
    (B * Real.sin 0, -(B * η * Real.cos 0)) = (0, -(B*η)) ∧
    (B * Real.sin (π/2), -(B * η * Real.cos (π/2))) = (B, 0) ∧
    (B * Real.sin π, -(B * η * Real.cos π)) = (0, B*η) := by
  simp

/-- E.IMAGE, E425: the signed two-mode samples. With circulations `+1, -1` the cosine
samples are `W = -J/2`: `-1/2, +1/2`; their total is neutral. -/
theorem ec_two_mode_samples : (-(1:ℚ)/2, -(-1:ℚ)/2) = (-1/2, 1/2) ∧ (1:ℚ) + (-1) = 0 := by
  norm_num

/-- E.IMAGE, E427: reflected moment ratio `-a²` (fundamental proton example against the
reflected neutral example scaled by `a`) and the alternative `-3a²/2`. With the
evaluated moments `-1.9130428/2.7928473446` the ratio fixes `a² = 1.9130428/2.7928473446`. -/
theorem ec_moment_ratio (a : ℝ) (ha : 0 < a)
    (h : -a ^ 2 = -1.9130428 / 2.7928473446) :
    a = Real.sqrt (1.9130428 / 2.7928473446) := by
  have : a ^ 2 = 1.9130428 / 2.7928473446 := by linarith
  rw [← this, Real.sqrt_sq ha.le]

/-- E.RANK, E504-512 (the design determinant is in `Patterns.Finite.Ranks`): regraduating `w' = d w, P' = P/d, κ' = κ/d², η' = η/d` preserves
both terms of `H_E = P²/(2κ) + κω²w²/2` and the angle `ηw`. -/
theorem ec_regraduation (P κ ω w η d : ℝ) (hκ : κ ≠ 0) (hd : d ≠ 0) :
    (P/d) ^ 2 / (2 * (κ/d^2)) = P ^ 2 / (2*κ) ∧
    (κ/d^2) * ω ^ 2 * (d*w) ^ 2 / 2 = κ * ω ^ 2 * w ^ 2 / 2 ∧ (η/d) * (d*w) = η * w := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ## T.IMAGE (T252-260) and T.SHEAR (T209-226) -/

/-- T.IMAGE, D1 signature `product_image`: the image of the product of local domains
equals the product of the local images (T256). -/
theorem product_image {n : ℕ} {X Y : Fin n → Type*}
    (R : ∀ i, X i → Y i) (A : ∀ i, Set (X i)) (y : ∀ i, Y i) :
    (∃ x : ∀ i, X i, (∀ i, x i ∈ A i) ∧ (∀ i, R i (x i) = y i)) ↔
      ∀ i, y i ∈ R i '' A i := by
  constructor
  · rintro ⟨x, hx, hy⟩ i
    exact ⟨x i, hx i, hy i⟩
  · intro h
    exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec.1, fun i => (h i).choose_spec.2⟩

/-- T.IMAGE, D1 signature `common_history_subset`: a single history projects into the
product of local images (T257). -/
theorem common_history_subset {H : Type*} {X Y : Fin 7 → Type*}
    (a : ∀ i, H → X i) (R : ∀ i, X i → Y i) (A : ∀ i, Set (X i))
    (ha : ∀ i h, a i h ∈ A i) (h : H) :
    ∀ i, R i (a i h) ∈ R i '' A i :=
  fun i => ⟨a i h, ha i h, rfl⟩

/-- T.SHEAR, the shear `r₂ ↦ r₂ + 2r₃, r₄ ↦ r₄ - 2r₃` (one-based mode indices). -/
def shear (r : Fin 5 → ℤ) : Fin 5 → ℤ := ![r 0, r 1 + 2 * r 2, r 2, r 3 - 2 * r 2, r 4]

/-- T.SHEAR, D1 signature `charge_shear`: the shear preserves every sum. -/
theorem charge_shear (r : Fin 5 → ℤ) :
    ∑ i, shear r i = ∑ i, r i := by
  simp [shear, Fin.sum_univ_succ]; ring

/-! ## The two historical inverses with exact algebra (T.VOLT, T.ARM) -/

/-- T.VOLT, D1 signature `oil_voltage_inverse`. -/
theorem oil_voltage_inverse (κ s K : ℝ)
    (hk : 0 < κ) (hs : 0 < s) (hK : 0 < K) :
    let Δ := κ*s
    let slope := K/κ
    K/slope = κ ∧ Δ*slope/K = s := by
  intro Δ slope
  have hk' := hk.ne'
  have hK' := hK.ne'
  constructor <;> simp only [Δ, slope] <;> field_simp

/-- T.ARM, D1 signature `torsion_inverse`. -/
theorem torsion_inverse (n B : ℚ) (hn : 0 < n) (hb : 0 < B) :
    let D := n^2/(10844*B)
    2*n^2/(10844*D) = 2*B := by
  intro D
  have hn' := hn.ne'
  have hb' := hb.ne'
  simp only [D]
  field_simp <;> ring

end Patterns.Finite.Algebra

section Axioms
open Patterns.Finite.Algebra
#print axioms modeX_hasDerivAt
#print axioms single_mode_readings
#print axioms ellipse_floor
#print axioms three_senses
#print axioms circular_witness
#print axioms sector_scaling
#print axioms sector_rows
#print axioms single_mode_realizable
#print axioms signed_shares
#print axioms share_realization
#print axioms three_mode_example
#print axioms reflection_reverses
#print axioms ordinary_action_counterexample
#print axioms eps_add
#print axioms delta_share_identity
#print axioms delta_exhaustion
#print axioms nucleon_inverse
#print axioms pion_relations
#print axioms reversed_proton
#print axioms reversed_proton_unit
#print axioms difference_alone_counterexample
#print axioms difference_alone_value
#print axioms antiproton_closure
#print axioms signed_circle_inverse
#print axioms colour_cone
#print axioms colour_directional_unique
#print axioms colour_fixed_action_floor
#print axioms colour_two_band_realization
#print axioms colour_examples
#print axioms three_harmonics
#print axioms k_harmonics
#print axioms band_signed_action
#print axioms sixth_compensates
#print axioms factors_on_fibres
#print axioms common_neutral_no_function
#print axioms f_prep_counts
#print axioms f_neutrino_witness
#print axioms f_matched_ceiling
#print axioms alternating_three_count
#print axioms det_swap_rows
#print axioms spin_bidegree_count
#print axioms spin_character_parity
#print axioms spin_degree_lattice
#print axioms spin_weight_count
#print axioms spin_witness_rows
#print axioms spin_three_halves_normalization
#print axioms bloch_identity
#print axioms doublet_vector_square
#print axioms doublet_operator_square
#print axioms spin_event_numbers
#print axioms doublet_allocations
#print axioms spin_event_balance
#print axioms spin_owner_differences
#print axioms spin_store_difference
#print axioms whole_difference_split
#print axioms inertia_positive_amplitude
#print axioms inertia_doubling
#print axioms inertia_two_cycle_actions
#print axioms inertia_coherent_energy
#print axioms inertia_two_carriage
#print axioms inertia_two_carriage_value
#print axioms inertia_difference_freedom
#print axioms higgs_preparation_combination
#print axioms gc_ratio_30_60
#print axioms gc_cos_squares
#print axioms gc_orientation_ratios
#print axioms gc_tide_reading_zero
#print axioms gc_frequency_families
#print axioms gc_torque_inverse
#print axioms ec_force_derivative
#print axioms ec_joint_unit_circle
#print axioms ec_zero_coupling
#print axioms ec_three_phases
#print axioms ec_two_mode_samples
#print axioms ec_moment_ratio
#print axioms ec_regraduation
#print axioms product_image
#print axioms common_history_subset
#print axioms charge_shear
#print axioms oil_voltage_inverse
#print axioms torsion_inverse
end Axioms
