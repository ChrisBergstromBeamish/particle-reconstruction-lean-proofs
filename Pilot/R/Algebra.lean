import Pilot.R.Leaves
import Patterns.Finite.Ranks
import Patterns.Analysis.Colour

/-!
# Pilot.R.Algebra: finite and algebraic repairs (track R, decomposition pilot, 29 November 2026)

Faithful statements and closures for `C.COMP.det`, `I.TEST.heldout.roots`, `F.PREP.bij`, `T.REG.blocks`,
`C.LIFT.scale`, `C.SPECT.freq`, `F.CLOCK.phase` and `I.OWNER.carriage`. Each `Pilot.Faithful.*` states the claim
as its source states it; each `Pilot.Closed.*` proves it with no hypothesis. Premises the sources name enter as
leaves of `Pilot.R.Leaves` inside the statements, at their labels.
-/

open Real Set

namespace Pilot.R.Alg

/-! ## C.COMP.det -/

/-- The alternating three-index tensor `ε_{abc}` (`ε₀₁₂ = 1`). -/
def levi (a b c : Fin 3) : ℂ :=
  if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
  else if (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (2, 1, 0) ∨ (a, b, c) = (1, 0, 2) then -1 else 0

end Pilot.R.Alg

open Pilot.R.Alg

/-- **Faithful statement of `C.COMP.det`** (C722). Source: "Singlet tensors can be constructed inside the
assigned representations. For example an alternating three-index tensor transforms with `det U = 1`." The
alternating tensor `ε` transforms under every `3 × 3` matrix `U` by the factor `det U`,
`Σ U_{ia}U_{jb}U_{kc} ε_{abc} = det U · ε_{ijk}`, so it is invariant (a singlet) when `det U = 1`. Audit (LEAN-3,
M): "Source: an alternating three-index tensor transforms with det U (a singlet when det U=1). Lean: det changes
sign under a row swap. Transformation law not stated; no goal." The group and its assignment are the comparison
theory's (QCD, **IMPORT**, C722); the statement is mathematics about every matrix. -/
def Pilot.Faithful.C_COMP_det : Prop :=
  (∀ a b c : Fin 3, levi b a c = -levi a b c ∧ levi a c b = -levi a b c) ∧
  ∀ U : Matrix (Fin 3) (Fin 3) ℂ,
    (∀ i j k : Fin 3, ∑ a, ∑ b, ∑ c, U i a * U j b * U k c * levi a b c = U.det * levi i j k) ∧
    (U.det = 1 → ∀ i j k : Fin 3, ∑ a, ∑ b, ∑ c, U i a * U j b * U k c * levi a b c = levi i j k)

theorem Pilot.Closed.C_COMP_det : Pilot.Faithful.C_COMP_det := by
  have key : ∀ U : Matrix (Fin 3) (Fin 3) ℂ, ∀ i j k : Fin 3,
      ∑ a, ∑ b, ∑ c, U i a * U j b * U k c * levi a b c = U.det * levi i j k := by
    intro U i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_three, levi, Matrix.det_fin_three] <;> ring
  refine ⟨fun a b c => ?_, fun U => ⟨key U, fun hU i j k => by rw [key U, hU, one_mul]⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [levi]

/-! ## I.TEST.heldout.roots -/

/-- I270: the charged-lepton relation `K = (D_e + D_μ + D_τ)/(√D_e + √D_μ + √D_τ)²` (the relation is the
comparison literature's, **IMPORT**, comparison side, I267). -/
noncomputable def Pilot.R.Alg.Kfun (De Dmu Dtau : ℝ) : ℝ :=
  (De + Dmu + Dtau) / (Real.sqrt De + Real.sqrt Dmu + Real.sqrt Dtau) ^ 2

/-- **Faithful statement of `I.TEST.heldout.roots`** (I278). Source: "Put `u = √D_e + √D_μ`, `b = D_e + D_μ`,
`x = √D_τ`. Then `3(b + x²) = 2(u + x)²`, so `x = 2u ± √(6u² − 3b)`." For positive `D_e, D_μ`: the held-out
relation `K = 2/3` is exactly `3(b + x²) = 2(u + x)²`, the discriminant is nonnegative, and the solutions of that
equation are **exactly** the two roots. Audit (LEAN-3, M): "Source: 3(b+x²)=2(u+x)², so x=2u±√(6u²−3b). Lean
proves only the converse (each of the two roots satisfies the equation)". -/
def Pilot.Faithful.I_TEST_heldout_roots : Prop :=
  ∀ De Dmu : ℝ, 0 < De → 0 < Dmu →
    0 ≤ 6 * (Real.sqrt De + Real.sqrt Dmu) ^ 2 - 3 * (De + Dmu) ∧
    (∀ Dtau : ℝ, 0 ≤ Dtau → (Kfun De Dmu Dtau = 2 / 3 ↔
      3 * ((De + Dmu) + Real.sqrt Dtau ^ 2) = 2 * ((Real.sqrt De + Real.sqrt Dmu) + Real.sqrt Dtau) ^ 2)) ∧
    ∀ x : ℝ, (3 * ((De + Dmu) + x ^ 2) = 2 * ((Real.sqrt De + Real.sqrt Dmu) + x) ^ 2 ↔
      x = 2 * (Real.sqrt De + Real.sqrt Dmu) +
          Real.sqrt (6 * (Real.sqrt De + Real.sqrt Dmu) ^ 2 - 3 * (De + Dmu)) ∨
      x = 2 * (Real.sqrt De + Real.sqrt Dmu) -
          Real.sqrt (6 * (Real.sqrt De + Real.sqrt Dmu) ^ 2 - 3 * (De + Dmu)))

theorem Pilot.Closed.I_TEST_heldout_roots : Pilot.Faithful.I_TEST_heldout_roots := by
  intro De Dmu he hm
  set u := Real.sqrt De + Real.sqrt Dmu with hu
  set b := De + Dmu with hb
  have se := Real.sq_sqrt he.le
  have sm := Real.sq_sqrt hm.le
  have hpos : 0 < u := by rw [hu]; positivity
  have hdisc : 0 ≤ 6 * u ^ 2 - 3 * b := by
    have : u ^ 2 = b + 2 * (Real.sqrt De * Real.sqrt Dmu) := by rw [hu, hb]; nlinarith
    have : 0 ≤ Real.sqrt De * Real.sqrt Dmu := by positivity
    nlinarith
  refine ⟨hdisc, fun Dtau ht => ?_, fun x => ?_⟩
  · have hx : 0 < u + Real.sqrt Dtau := by have := Real.sqrt_nonneg Dtau; linarith
    unfold Kfun
    rw [Real.sq_sqrt ht, div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · set s := Real.sqrt (6 * u ^ 2 - 3 * b) with hs
    have hs2 : s ^ 2 = 6 * u ^ 2 - 3 * b := Real.sq_sqrt hdisc
    have e : 3 * (b + x ^ 2) = 2 * (u + x) ^ 2 ↔ (x - 2 * u) ^ 2 = s ^ 2 := by
      rw [hs2]; constructor <;> intro h <;> nlinarith
    rw [e, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · left; linarith
      · right; linarith

/-! ## F.PREP.bij -/

section Bij

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A bijection that sends `A` onto `B` is the same as a pair of bijections `A ≃ B`, `Aᶜ ≃ Bᶜ`. -/
def Pilot.R.Alg.splitEquiv (A : Finset α) (B : Finset β) :
    {e : α ≃ β // ∀ x, e x ∈ B ↔ x ∈ A} ≃
      ({x // x ∈ A} ≃ {y // y ∈ B}) × ({x // x ∉ A} ≃ {y // y ∉ B}) where
  toFun e := (e.1.subtypeEquiv (fun x => (e.2 x).symm),
    e.1.subtypeEquiv (fun x => not_congr (e.2 x).symm))
  invFun p := ⟨(Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr p.1 p.2).trans
      (Equiv.sumCompl (· ∈ B))), fun x => by
    by_cases hx : x ∈ A
    · simp [hx, Equiv.sumCompl_symm_apply_of_pos, (p.1 ⟨x, hx⟩).2]
    · simp [hx, Equiv.sumCompl_symm_apply_of_neg, (p.2 ⟨x, hx⟩).2]⟩
  left_inv e := by
    apply Subtype.ext; apply Equiv.ext; intro x
    by_cases hx : x ∈ A
    · simp [hx, Equiv.sumCompl_symm_apply_of_pos]
    · simp [hx, Equiv.sumCompl_symm_apply_of_neg]
  right_inv p := by
    ext x
    · simp [Equiv.sumCompl_symm_apply_of_pos, x.2]
    · simp [Equiv.sumCompl_symm_apply_of_neg, x.2]

end Bij

/-- **Faithful statement of `F.PREP.bij`** (F550). Source: "For six selected indices and six names there are
`6! = 720` bijections. Partitioning both lists into two independently given groups of three still leaves
`3!3! = 36`. Infinitely many six-index subsets exist." For any six indices and six names (any two six-element
types), the bijections number 720; for any groups of three on each side, the bijections that send the given
group of indices onto the given group of names number 36; and the six-element sets of positive indices form an
infinite family. Audit (LEAN-3, M): "Lean proves only 6! = 720 and 3!3! = 36; the counts of bijections and of
partition-respecting bijections, and infinitely many six-index subsets, are not stated." -/
def Pilot.Faithful.F_PREP_bij : Prop :=
  (∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β],
    Fintype.card α = 6 → Fintype.card β = 6 →
    Fintype.card (α ≃ β) = 720 ∧
    ∀ (A : Finset α) (B : Finset β), A.card = 3 → B.card = 3 →
      Fintype.card {e : α ≃ β // ∀ x, e x ∈ B ↔ x ∈ A} = 36) ∧
  Set.Infinite {S : Finset ℕ | S.card = 6 ∧ ∀ n ∈ S, 1 ≤ n}

theorem Pilot.Closed.F_PREP_bij : Pilot.Faithful.F_PREP_bij := by
  refine ⟨fun α β _ _ _ _ hα hβ => ⟨?_, fun A B hA hB => ?_⟩, ?_⟩
  · rw [Fintype.card_equiv (Fintype.equivOfCardEq (hα.trans hβ.symm)), hα]; rfl
  · rw [Fintype.card_congr (splitEquiv A B), Fintype.card_prod]
    have h1 : Fintype.card {x // x ∈ A} = 3 := by rw [Fintype.card_coe]; exact hA
    have h2 : Fintype.card {y // y ∈ B} = 3 := by rw [Fintype.card_coe]; exact hB
    have h3 : Fintype.card {x // x ∉ A} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hα, hA]
    have h4 : Fintype.card {y // y ∉ B} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hβ, hB]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (h1.trans h2.symm)),
      Fintype.card_equiv (Fintype.equivOfCardEq (h3.trans h4.symm)), h1, h3]
    rfl
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Finset.Icc (n + 1) (n + 6))
      (fun n m h => ?_) (fun n => ⟨by simp, fun k hk => by simp at hk; omega⟩)
    have h' : Finset.Icc (n + 1) (n + 6) = Finset.Icc (m + 1) (m + 6) := h
    have hn : n + 1 ∈ Finset.Icc (m + 1) (m + 6) := by rw [← h']; simp
    have hm : m + 1 ∈ Finset.Icc (n + 1) (n + 6) := by rw [h']; simp
    simp at hn hm
    omega

/-! ## T.REG.blocks -/

/-- The seven internal spaces of the register (T370-376). -/
inductive Pilot.R.Alg.Space
  | electric | colour | flavour | spin | inertia | gc | ec
  deriving DecidableEq, Fintype, Repr

open Patterns.Finite.Ranks in
/-- The register's assignment of each of the 27 physical constants to its space, row by row of T370-376:
`L_Q, v_Q, α_Q, κ_Q, s_Q` electric; `a_C, ν_C, M_C` colour; `L_F, v_F, 𝓘_F` flavour; `Ω_S, s_S` spin;
`a_I, v_I, κ_I` and the external `C` inertia; `a_G, v_G, κ_G, λ_G` and the external `G` ("counted here once")
gravitational coupling; `R_E, c_E, κ_E, g, η` charge coupling. -/
def Pilot.R.Alg.spaceOf : PhysicalScale → Space
  | .LQ | .vQ | .αQ | .κQ | .sQ => .electric
  | .aC | .νC | .MC => .colour
  | .LF | .vF | .IF => .flavour
  | .ΩS | .sS => .spin
  | .aI | .vI | .κI | .C => .inertia
  | .aG | .vG | .κG | .lamG | .G => .gc
  | .RE | .cE | .κE | .g | .η => .ec

/-- The printed physical counts of T370-376. -/
def Pilot.R.Alg.blockSize : Space → ℕ
  | .electric => 5 | .colour => 3 | .flavour => 3 | .spin => 2 | .inertia => 4 | .gc => 5 | .ec => 5

open Patterns.Finite.Ranks in
/-- **Faithful statement of `T.REG.blocks`** (T372-378). Source: the table of N1 assigns the constants row by row to
the seven spaces with physical counts `5, 3, 3, 2, 4, 5, 5`, and "**Union** 25 intrinsic physical constants plus
`C, G`. Including the spin amplitude convention gives 28 registered entries. **27**". With the register's map
`spaceOf` from the 27 constants to the seven spaces, each space's fibre has its printed count, the counts add to 27,
25 constants are intrinsic, `C` sits with inertia and `G` with gravitational coupling, and the registered entries
are 28. Audit (LEAN-3, M): "Docstring offers block sizes; the conjunct 5+3+3+2+4+5+5=27 is a numeral identity not
tied to the type; no space map, per-space counts unstated. Does not change what T may claim." -/
def Pilot.Faithful.T_REG_blocks : Prop :=
  (∀ s : Space, (Finset.univ.filter (fun x : PhysicalScale => spaceOf x = s)).card = blockSize s) ∧
  (∑ s : Space, blockSize s = 27) ∧ Fintype.card PhysicalScale = 27 ∧
  (Finset.univ.filter (fun x : PhysicalScale => intrinsic x = true)).card = 25 ∧
  spaceOf PhysicalScale.C = .inertia ∧ spaceOf PhysicalScale.G = .gc ∧
  Fintype.card RegisteredScale = 28

theorem Pilot.Closed.T_REG_blocks : Pilot.Faithful.T_REG_blocks := by
  refine ⟨fun s => ?_, by decide, rfl, by decide, rfl, rfl, rfl⟩
  cases s <;> decide

/-! ## C.LIFT.scale -/

namespace Pilot.R.Alg

/-- C352: `E = (M/2) ∫ (p² + ν² w_θ²) dμ`, `dμ = dθ/(2π)`, on the data `(w_θ, p)`. -/
noncomputable def colE (M ν : ℝ) (wθ p : ℝ → ℝ) : ℝ :=
  M / 2 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (p θ ^ 2 + ν ^ 2 * wθ θ ^ 2))

/-- C352: `J = −M ∫ p w_θ dμ`. -/
noncomputable def colJ (M : ℝ) (wθ p : ℝ → ℝ) : ℝ :=
  -M * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), p θ * wθ θ)

/-- The Fourier coefficient `f̂_m = ∫ f e^{−imθ} dμ` (half-integer `m` allowed, C330-337). -/
noncomputable def fhat (f : ℝ → ℝ) (m : ℝ) : ℂ :=
  1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (f θ : ℂ) * Complex.exp (-(((m * θ : ℝ) : ℂ) * Complex.I))

/-- C335: `a_m = (ŵ_m + i p̂_m/ω_m)/√2`, `ω_m = ν|m|`. -/
noncomputable def acoef (ν : ℝ) (w p : ℝ → ℝ) (m : ℝ) : ℂ :=
  (fhat w m + Complex.I * fhat p m / ((ν * |m| : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- C428-430: the action of the band `h`, `I = |b_h|² + |b_{−h}|²` with `b_m = √(Mω_m) a_m`, i.e.
`I = Mω_h(|a_h|² + |a_{−h}|²)` (`E_m = Mω_m²|a_m|²`, C358-360). -/
noncomputable def bandI (M ν : ℝ) (w p : ℝ → ℝ) (h : ℝ) : ℝ :=
  M * (ν * |h|) * (Complex.normSq (acoef ν w p h) + Complex.normSq (acoef ν w p (-h)))

/-- The free equation `w_ττ = ν² w_θθ` at every reading and position. -/
def FreeEq (ν : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ θ, deriv (fun t => deriv (fun t => w t θ) t) τ = ν ^ 2 * deriv (fun x => deriv (fun x => w τ x) x) θ

lemma fhat_smul (f : ℝ → ℝ) (lam m : ℝ) : fhat (fun θ => lam * f θ) m = (lam : ℂ) * fhat f m := by
  unfold fhat
  have : (fun θ : ℝ => (((lam * f θ : ℝ)) : ℂ) * Complex.exp (-(((m * θ : ℝ) : ℂ) * Complex.I))) =
      fun θ => (lam : ℂ) * ((f θ : ℂ) * Complex.exp (-(((m * θ : ℝ) : ℂ) * Complex.I))) := by
    funext θ; push_cast; ring
  rw [this, intervalIntegral.integral_const_mul]; ring

lemma bandI_smul (M ν : ℝ) (w p : ℝ → ℝ) (lam h : ℝ) :
    bandI M ν (fun θ => lam * w θ) (fun θ => lam * p θ) h = lam ^ 2 * bandI M ν w p h := by
  have ha : ∀ m, acoef ν (fun θ => lam * w θ) (fun θ => lam * p θ) m = (lam : ℂ) * acoef ν w p m := by
    intro m; unfold acoef; rw [fhat_smul, fhat_smul]; ring
  unfold bandI
  rw [ha, ha, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

end Pilot.R.Alg

/-- **Faithful statement of `C.LIFT.scale`** (C443). Source: "Scaling `w, p` by any `0 < λ < 1` also preserves the
free equation and scales `E, I, J` by `λ²`. The free Form has no least positive action." For every `0 < λ < 1`:
`λw` solves the free equation whenever `w` does; the energy `E`, the reading `J` (as integrals of the data) and the
band action `I` (from the Fourier coefficients of the data) scale by `λ²`; and every datum of positive band action
has a scaled datum of strictly smaller positive band action. The Form is C0's (CC-P01/P02, **UNTRACED**). Audit
(LEAN-3, M): "The docstring states λ² scaling of E, I, J; the theorem gives λ=1/2 for the action only. Scaling of
E and J for every 0<λ<1 and of the free equation is not stated; no goal." -/
def Pilot.Faithful.C_LIFT_scale : Prop :=
  ∀ (M ν lam : ℝ), 0 < lam → lam < 1 →
    (∀ w : ℝ → ℝ → ℝ, FreeEq ν w → FreeEq ν (fun τ θ => lam * w τ θ)) ∧
    (∀ wθ p : ℝ → ℝ,
      colE M ν (fun θ => lam * wθ θ) (fun θ => lam * p θ) = lam ^ 2 * colE M ν wθ p ∧
      colJ M (fun θ => lam * wθ θ) (fun θ => lam * p θ) = lam ^ 2 * colJ M wθ p) ∧
    (∀ (w p : ℝ → ℝ) (h : ℝ),
      bandI M ν (fun θ => lam * w θ) (fun θ => lam * p θ) h = lam ^ 2 * bandI M ν w p h ∧
      (0 < bandI M ν w p h →
        0 < bandI M ν (fun θ => lam * w θ) (fun θ => lam * p θ) h ∧
        bandI M ν (fun θ => lam * w θ) (fun θ => lam * p θ) h < bandI M ν w p h))

theorem Pilot.Closed.C_LIFT_scale : Pilot.Faithful.C_LIFT_scale := by
  intro M ν lam h0 h1
  refine ⟨fun w hw τ θ => ?_, fun wθ p => ⟨?_, ?_⟩, fun w p h => ⟨bandI_smul M ν w p lam h, fun hpos => ?_⟩⟩
  · simp only [deriv_const_mul_field']
    rw [hw τ θ]; ring
  · unfold colE
    have : (fun θ => (lam * p θ) ^ 2 + ν ^ 2 * (lam * wθ θ) ^ 2) =
        fun θ => lam ^ 2 * (p θ ^ 2 + ν ^ 2 * wθ θ ^ 2) := by funext θ; ring
    rw [this, intervalIntegral.integral_const_mul]; ring
  · unfold colJ
    have : (fun θ => lam * p θ * (lam * wθ θ)) = fun θ => lam ^ 2 * (p θ * wθ θ) := by funext θ; ring
    rw [this, intervalIntegral.integral_const_mul]; ring
  · rw [bandI_smul]
    have hl : lam ^ 2 < 1 := by nlinarith
    exact ⟨by positivity, by nlinarith⟩

/-! ## C.SPECT.freq -/

/-- A directed harmonic `a e^{i(mθ − ωτ)}` of the colour loop. -/
noncomputable def Pilot.R.Alg.harmonic (a : ℂ) (m ω τ θ : ℝ) : ℂ :=
  a * Complex.exp (Complex.I * (((m * θ - ω * τ : ℝ)) : ℂ))

namespace Pilot.R.Alg

lemma harmonic_dt (a : ℂ) (m ω θ : ℝ) :
    deriv (fun t => harmonic a m ω t θ) = fun t => (-(ω : ℂ) * Complex.I) * harmonic a m ω t θ := by
  funext t
  have hin : HasDerivAt (fun t : ℝ => (((m * θ - ω * t : ℝ)) : ℂ)) ((-ω : ℝ) : ℂ) t := by
    have := ((hasDerivAt_id' t).const_mul ω).const_sub (m * θ)
    exact (this.ofReal_comp).congr_deriv (by push_cast; ring)
  have := ((hin.const_mul Complex.I).cexp).const_mul a
  unfold harmonic
  rw [this.deriv]
  push_cast; ring

lemma harmonic_dx (a : ℂ) (m ω τ : ℝ) :
    deriv (fun x => harmonic a m ω τ x) = fun x => ((m : ℂ) * Complex.I) * harmonic a m ω τ x := by
  funext x
  have hin : HasDerivAt (fun x : ℝ => (((m * x - ω * τ : ℝ)) : ℂ)) ((m : ℝ) : ℂ) x := by
    have := ((hasDerivAt_id' x).const_mul m).sub_const (ω * τ)
    exact (this.ofReal_comp).congr_deriv (by push_cast; ring)
  have := ((hin.const_mul Complex.I).cexp).const_mul a
  unfold harmonic
  rw [this.deriv]
  ring

lemma harmonic_dtt (a : ℂ) (m ω τ θ : ℝ) :
    deriv (fun t => deriv (fun t => harmonic a m ω t θ) t) τ = -((ω : ℂ) ^ 2) * harmonic a m ω τ θ := by
  rw [harmonic_dt]
  simp only [deriv_const_mul_field']
  rw [harmonic_dt]
  simp only
  ring_nf
  rw [Complex.I_sq]; ring

lemma harmonic_dxx (a : ℂ) (m ω τ θ : ℝ) :
    deriv (fun x => deriv (fun x => harmonic a m ω τ x) x) θ = -((m : ℂ) ^ 2) * harmonic a m ω τ θ := by
  rw [harmonic_dx]
  simp only [deriv_const_mul_field']
  rw [harmonic_dx]
  simp only
  ring_nf
  rw [Complex.I_sq]; ring

lemma harmonic_ne (a : ℂ) (ha : a ≠ 0) (m ω τ θ : ℝ) : harmonic a m ω τ θ ≠ 0 :=
  mul_ne_zero ha (Complex.exp_ne_zero _)

end Pilot.R.Alg

/-- **Faithful statement of `C.SPECT.freq`** (C331). Source: "A harmonic `e^{imθ}` has the required return exactly
when `e^{2πim} = −1`, hence `m ∈ ℤ + 1/2`. ... Substitution in the free equation gives `ω_m = ν|m|`. There are two
directions per positive band and no zero mode." For a half-odd `m`, a nonzero amplitude and `ν, ω ≥ 0`, the
directed harmonic `a e^{i(mθ − ωτ)}` solves the free equation `w_ττ = ν²w_θθ` (the second derivatives computed)
exactly when `ω = ν|m|`; `m ≠ 0`; and `−m` is half-odd with the same frequency. Audit (LEAN-3, M): "Lean proves
only ω²=ν²m² ⟺ ω=ν|m| (ω,ν≥0); the substitution into the free equation that yields ω²=ν²m² is not stated, and no
Targets goal records it." -/
def Pilot.Faithful.C_SPECT_freq : Prop :=
  ∀ (ν ω m : ℝ) (a : ℂ), 0 ≤ ν → 0 ≤ ω → a ≠ 0 → (∃ k : ℤ, m = k + 1 / 2) →
    ((∀ τ θ, deriv (fun t => deriv (fun t => harmonic a m ω t θ) t) τ =
        (ν : ℂ) ^ 2 * deriv (fun x => deriv (fun x => harmonic a m ω τ x) x) θ) ↔ ω = ν * |m|) ∧
    m ≠ 0 ∧ (∃ k : ℤ, -m = k + 1 / 2) ∧ ν * |-m| = ν * |m|

theorem Pilot.Closed.C_SPECT_freq : Pilot.Faithful.C_SPECT_freq := by
  intro ν ω m a hν hω ha ⟨k, hk⟩
  refine ⟨?_, ?_, ⟨-k - 1, by rw [hk]; push_cast; ring⟩, by rw [abs_neg]⟩
  · rw [← Patterns.Analysis.Colour.harmonic_frequency m ω ν hω hν]
    constructor
    · intro h
      have h0 := h 0 0
      rw [harmonic_dtt, harmonic_dxx] at h0
      have hne := harmonic_ne a ha m ω 0 0
      have : ((ω : ℂ) ^ 2 - (ν : ℂ) ^ 2 * (m : ℂ) ^ 2) * harmonic a m ω 0 0 = 0 := by
        linear_combination (-1 : ℂ) * h0
      have h2 := (mul_eq_zero.1 this).resolve_right hne
      have : ((ω ^ 2 - ν ^ 2 * m ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h2
      have := Complex.ofReal_eq_zero.1 this
      linarith
    · intro h τ θ
      rw [harmonic_dtt, harmonic_dxx]
      have : ((ω : ℂ) ^ 2) = (ν : ℂ) ^ 2 * (m : ℂ) ^ 2 := by exact_mod_cast h
      rw [this]; ring
  · intro h0
    rw [h0] at hk
    have : (k : ℝ) = -1 / 2 := by linarith
    have h2 : (2 * k : ℝ) = -1 := by rw [mul_comm, this]; norm_num
    have : (2 * k : ℤ) = -1 := by exact_mod_cast h2
    omega

/-! ## F.CLOCK.phase -/

open Patterns.Analysis.Flavour in
/-- **Faithful statement of `F.CLOCK.phase`** (F13, F499-503, F518, F907). Source: "MX-P06 assigns `H_F = γE_F` to
this carried store and zero centre momentum at rest. MX-P05 and RP premise 2/H2 give the external comparison
`γ = (1 − V²/c²)^{−1/2}`. Therefore `g − Vg′ = γ`. ... For external baseline `ℓ`, whole rest energy `E_* > 0`,
laboratory energy `H = γE_*` and momentum `p = VH/c²`, `ΔΦ = dΩ ℓE_*/(VH) = dΩ ℓE_*/(c²p)`"; F518: "On the
MX-P06 branch this is exactly the flavour clock `τ_F = ℓE_*/(VH)`." For every carried store on the laboratory clock
(`CarriedAction`, the clock ratio `g = dτ_F/dt`) under MX-P06 (**UNTRACED**) and MX-P05/RP2 (**IMPORT**), over a
straight uniform flight of baseline `ℓ` at speed `0 < V < c` (elapsed laboratory time `ℓ/V`, own time
`τ_F = g(V)ℓ/V`), the clock is `√(1 − V²/c²)`, `τ_F = ℓE_*/(VH) = ℓE_*/(c²p)` and the beat phase `dΩτ_F` has the
two printed forms. The clock is **derived** here from MX-P06 by `carried_flavour_clock`, not defined. Audit
(LEAN-3, M): "ownTime is defined as sqrt(1-V^2/c^2) l/V: the MX-P06 branch is built into a definition;
flight_phase is not composed with carried_flavour_clock and carries no MX-P06 hypothesis." -/
def Pilot.Faithful.F_CLOCK_phase : Prop :=
  ∀ (r : MX05Clock) (a : CarriedAction r) (γ : ℝ → ℝ),
    Pilot.Leaf.H_MX_P05 r.c γ → Pilot.Leaf.H_MX_P06 r a γ →
    ∀ (V ℓ Es Ω : ℝ) (d : ℕ+), 0 < V → V < r.c → 0 < Es →
      a.g V = Real.sqrt (1 - V ^ 2 / r.c ^ 2) ∧
      a.g V * ℓ / V = ℓ * Es / (V * (γ V * Es)) ∧
      a.g V * ℓ / V = ℓ * Es / (r.c ^ 2 * (V * (γ V * Es) / r.c ^ 2)) ∧
      (d : ℝ) * Ω * (a.g V * ℓ / V) = d * Ω * ℓ * Es / (V * (γ V * Es)) ∧
      (d : ℝ) * Ω * (a.g V * ℓ / V) = d * Ω * ℓ * Es / (r.c ^ 2 * (V * (γ V * Es) / r.c ^ 2))

theorem Pilot.Closed.F_CLOCK_phase : Pilot.Faithful.F_CLOCK_phase := by
  intro r a γ h05 h06 V ℓ Es Ω d hV hVc hE
  have hc := r.hc
  have hVabs : |V| < r.c := by rw [abs_of_pos hV]; exact hVc
  have hP06 : ∀ W, |W| < r.c → a.hamiltonian W = r.gamma W * a.storeEnergy W := by
    intro W hW
    rw [h06.2.1 W hW, h05 W hW]; rfl
  have hg := Patterns.Analysis.Flavour.carried_flavour_clock r a h06.1 hP06 h06.2.2 V hVabs
  have hin : 0 < 1 - V ^ 2 / r.c ^ 2 := by
    have : V ^ 2 < r.c ^ 2 := by nlinarith
    rw [sub_pos, div_lt_one (by positivity)]; exact this
  have hs : 0 < Real.sqrt (1 - V ^ 2 / r.c ^ 2) := Real.sqrt_pos.2 hin
  have hγ : γ V = 1 / Real.sqrt (1 - V ^ 2 / r.c ^ 2) := h05 V hVabs
  have e1 : a.g V * ℓ / V = ℓ * Es / (V * (γ V * Es)) := by
    rw [hg, hγ]; field_simp
  have e2 : a.g V * ℓ / V = ℓ * Es / (r.c ^ 2 * (V * (γ V * Es) / r.c ^ 2)) := by
    rw [e1]; congr 1; field_simp
  refine ⟨hg, e1, e2, ?_, ?_⟩
  · rw [e1]; ring
  · rw [e2]; ring

/-! ## I.OWNER.carriage -/

/-- **Faithful statement of `I.OWNER.carriage`** (I347, I700). Source: "For independently specified `E_I = 3,
E_F = 2`, a centre term `−qE_I − E_F` gives `H² − C²P² = E_I² + 2E_IE_F/q + E_F²`. If both stores run on the centre
clock, the same expression is `(E_I + E_F)²`. At `V = 0.9C` the positive roots are `6.36631` and `5`." On the IP3
clock `q = √(1 − V²/C²)` (**IMPORT**), the momentum `P` of each centre term is **its derivative in `V`** (so it is
`E_IV/(C²q)`, resp. `(E_I + E_F)V/(C²q)`), the Hamiltonian is `H = PV − L`, and the two invariants are as printed for
every `E_I, E_F` and `|V| < C`; at `E_I = 3, E_F = 2, V = 0.9C` their positive roots are `6.36631` (to five places)
and `5`. Audit (LEAN-3, M): "P=E_IV/(C²q) and H=PV+qE_I+E_F are let-definitions, not derived from the centre term
−qE_I−E_F; the identity is then proved under IP3 (IMPORT)". -/
def Pilot.Faithful.I_OWNER_carriage : Prop :=
  ∀ (C EI EF : ℝ) (q : ℝ → ℝ), 0 < C → Pilot.Leaf.H_IP3_clock C q →
    (∀ V, |V| < C →
      HasDerivAt (fun W => -q W * EI - EF) (EI * V / (C ^ 2 * q V)) V ∧
      HasDerivAt (fun W => -q W * (EI + EF)) ((EI + EF) * V / (C ^ 2 * q V)) V) ∧
    (∀ V P, |V| < C → HasDerivAt (fun W => -q W * EI - EF) P V →
      (P * V - (-q V * EI - EF)) ^ 2 - C ^ 2 * P ^ 2 = EI ^ 2 + 2 * EI * EF / q V + EF ^ 2) ∧
    (∀ V P, |V| < C → HasDerivAt (fun W => -q W * (EI + EF)) P V →
      (P * V - (-q V * (EI + EF))) ^ 2 - C ^ 2 * P ^ 2 = (EI + EF) ^ 2) ∧
    (EI = 3 → EF = 2 → ∀ P₁ P₂, HasDerivAt (fun W => -q W * EI - EF) P₁ (9 / 10 * C) →
      HasDerivAt (fun W => -q W * (EI + EF)) P₂ (9 / 10 * C) →
      |Real.sqrt ((P₁ * (9 / 10 * C) - (-q (9 / 10 * C) * EI - EF)) ^ 2 - C ^ 2 * P₁ ^ 2) - 6.36631| <
        5 / 10 ^ 6 ∧
      Real.sqrt ((P₂ * (9 / 10 * C) - (-q (9 / 10 * C) * (EI + EF))) ^ 2 - C ^ 2 * P₂ ^ 2) = 5)

namespace Pilot.R.Alg

lemma ip3_deriv (C : ℝ) (q : ℝ → ℝ) (hC : 0 < C) (hq : Pilot.Leaf.H_IP3_clock C q) (V : ℝ)
    (hV : |V| < C) : 0 < q V ∧ HasDerivAt q (-V / (C ^ 2 * q V)) V := by
  have hin : ∀ W, |W| < C → 0 < 1 - W ^ 2 / C ^ 2 := by
    intro W hW
    have : W ^ 2 < C ^ 2 := by
      have := sq_lt_sq' (by linarith [neg_abs_le W]) (lt_of_le_of_lt (le_abs_self W) hW)
      simpa using this
    rw [sub_pos, div_lt_one (by positivity)]; exact this
  have hqV : q V = Real.sqrt (1 - V ^ 2 / C ^ 2) := hq V hV
  have hpos : 0 < q V := by rw [hqV]; exact Real.sqrt_pos.2 (hin V hV)
  refine ⟨hpos, ?_⟩
  have hev : (fun W => Real.sqrt (1 - W ^ 2 / C ^ 2)) =ᶠ[nhds V] q := by
    have hopen : IsOpen {W : ℝ | |W| < C} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hV] with W hW
    exact (hq W hW).symm
  have hd : HasDerivAt (fun W => Real.sqrt (1 - W ^ 2 / C ^ 2)) (-V / (C ^ 2 * q V)) V := by
    have hinner : HasDerivAt (fun W => 1 - W ^ 2 / C ^ 2) (-(2 * V / C ^ 2)) V := by
      have := ((hasDerivAt_pow 2 V).div_const (C ^ 2)).const_sub 1
      convert this using 1; push_cast; ring
    have := hinner.sqrt (hin V hV).ne'
    convert this using 1
    rw [hqV]; field_simp
  exact hd.congr_of_eventuallyEq hev.symm

end Pilot.R.Alg

theorem Pilot.Closed.I_OWNER_carriage : Pilot.Faithful.I_OWNER_carriage := by
  intro C EI EF q hC hq
  have dP : ∀ V, |V| < C →
      HasDerivAt (fun W => -q W * EI - EF) (EI * V / (C ^ 2 * q V)) V ∧
      HasDerivAt (fun W => -q W * (EI + EF)) ((EI + EF) * V / (C ^ 2 * q V)) V := by
    intro V hV
    obtain ⟨_, hd⟩ := ip3_deriv C q hC hq V hV
    refine ⟨((hd.neg.mul_const EI).sub_const EF).congr_deriv (by ring),
      (hd.neg.mul_const (EI + EF)).congr_deriv (by ring)⟩
  have hsq : ∀ V, |V| < C → q V ^ 2 = 1 - V ^ 2 / C ^ 2 := by
    intro V hV
    rw [hq V hV, Real.sq_sqrt]
    have : V ^ 2 < C ^ 2 := by
      have := sq_lt_sq' (by linarith [neg_abs_le V]) (lt_of_le_of_lt (le_abs_self V) hV)
      simpa using this
    rw [sub_nonneg, div_le_one (by positivity)]; exact this.le
  have inv1 : ∀ V P, |V| < C → HasDerivAt (fun W => -q W * EI - EF) P V →
      (P * V - (-q V * EI - EF)) ^ 2 - C ^ 2 * P ^ 2 = EI ^ 2 + 2 * EI * EF / q V + EF ^ 2 := by
    intro V P hV hP
    have hqp := (ip3_deriv C q hC hq V hV).1
    rw [hP.unique (dP V hV).1]
    have h2 := hsq V hV
    have hV2 : V ^ 2 = C ^ 2 * (1 - q V ^ 2) := by rw [h2]; field_simp; ring
    have hPV : EI * V / (C ^ 2 * q V) * V = EI * (1 - q V ^ 2) / q V := by
      rw [show EI * V / (C ^ 2 * q V) * V = EI * V ^ 2 / (C ^ 2 * q V) by ring, hV2]
      field_simp
    have hP2 : C ^ 2 * (EI * V / (C ^ 2 * q V)) ^ 2 = EI ^ 2 * (1 - q V ^ 2) / q V ^ 2 := by
      rw [div_pow, mul_pow, hV2]; field_simp
    rw [hPV, hP2]
    field_simp
    ring
  have inv2 : ∀ V P, |V| < C → HasDerivAt (fun W => -q W * (EI + EF)) P V →
      (P * V - (-q V * (EI + EF))) ^ 2 - C ^ 2 * P ^ 2 = (EI + EF) ^ 2 := by
    intro V P hV hP
    have hqp := (ip3_deriv C q hC hq V hV).1
    rw [hP.unique (dP V hV).2]
    have h2 := hsq V hV
    have hV2 : V ^ 2 = C ^ 2 * (1 - q V ^ 2) := by rw [h2]; field_simp; ring
    have hPV : (EI + EF) * V / (C ^ 2 * q V) * V = (EI + EF) * (1 - q V ^ 2) / q V := by
      rw [show (EI + EF) * V / (C ^ 2 * q V) * V = (EI + EF) * V ^ 2 / (C ^ 2 * q V) by ring, hV2]
      field_simp
    have hP2 : C ^ 2 * ((EI + EF) * V / (C ^ 2 * q V)) ^ 2 =
        (EI + EF) ^ 2 * (1 - q V ^ 2) / q V ^ 2 := by
      rw [div_pow, mul_pow, hV2]; field_simp
    rw [hPV, hP2]
    field_simp
    ring
  refine ⟨dP, inv1, inv2, fun h3 h2 P₁ P₂ hP₁ hP₂ => ?_⟩
  have hV : |9 / 10 * C| < C := by rw [abs_of_pos (by positivity)]; linarith
  have hq9 : q (9 / 10 * C) = Real.sqrt (19 / 100) := by
    rw [hq _ hV]; congr 1; field_simp; norm_num
  rw [inv1 _ P₁ hV hP₁, inv2 _ P₂ hV hP₂, h3, h2, hq9]
  refine ⟨?_, ?_⟩
  · have hs1 : (4358898943 / 10 ^ 10 : ℝ) < Real.sqrt (19 / 100) :=
      Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
    have hs2 : Real.sqrt (19 / 100) < 4358898944 / 10 ^ 10 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hspos : 0 < Real.sqrt (19 / 100) := by positivity
    have hx1 : 40529888 / 10 ^ 6 < (3:ℝ) ^ 2 + 2 * 3 * 2 / Real.sqrt (19 / 100) + 2 ^ 2 := by
      have : 12 / (4358898944 / 10 ^ 10 : ℝ) < 12 / Real.sqrt (19 / 100) :=
        div_lt_div_of_pos_left (by norm_num) hspos hs2
      norm_num at this ⊢; linarith
    have hx2 : (3:ℝ) ^ 2 + 2 * 3 * 2 / Real.sqrt (19 / 100) + 2 ^ 2 < 40529889 / 10 ^ 6 := by
      have : 12 / Real.sqrt (19 / 100) < 12 / (4358898943 / 10 ^ 10 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hs1
      norm_num at this ⊢; linarith
    have hl : (6366305 / 10 ^ 6 : ℝ) < Real.sqrt ((3:ℝ) ^ 2 + 2 * 3 * 2 / Real.sqrt (19 / 100) + 2 ^ 2) :=
      Real.lt_sqrt (by norm_num) |>.2 (by nlinarith)
    have hu : Real.sqrt ((3:ℝ) ^ 2 + 2 * 3 * 2 / Real.sqrt (19 / 100) + 2 ^ 2) < 6366315 / 10 ^ 6 :=
      (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
    rw [abs_lt]; constructor <;> norm_num at hl hu ⊢ <;> linarith
  · rw [show ((3:ℝ) + 2) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
