import Mathlib
import Patterns.Finite.Targets

/-!
# Pilot.MF.Splits: the six goals of readiness C and `spin_metric_family_goal`, split one level

Decomposition pilot, track MF (29 November 2026). For each goal: the leaves (namespace `Pilot.Leaf`, each a
`def … : Prop` with its kind in the docstring), the split (`Pilot.Split.<goal>_split : <leaves> → <goal>`,
proved), the leaves proved now (`Pilot.Proof`), and for the physical use of `projective_phase_lift` the claim
proved for every value of the free physical comparison (`Pilot.ForAll`, the author's `msg_811`).

Kinds (brief §5): **M** plain mathematics; **H** a premise of the register (contract B2) at its label; **R** a
relationship not yet derived; **O** an observation not on file. Every leaf here is M except the H leaf of the
physical lift (C-LIFT/C-DOMAIN, UNTRACED). No leaf here is physics left open: the missing steps of these goals are
mathematics (constructions of carriers and theorems about them), as their docstrings in `Targets.lean` say.
-/

open MeasureTheory Real

namespace Pilot.Leaf

/-! ## `full_energy_transform_goal` (W.TRACE.QCFIGE; contract D3, E2 M1) -/

/-- **M (schema).** The statement of `full_energy_transform_goal` on one factor of the carrier: an inverse pair
carrying one energy to the other. The carrier of the goal is `displacement × velocity`
(`H¹₀ × L²`, `H¹_tw × L²_tw`, `H¹_per,0 × L²_per,0`; contract B3) with the energy the sum of the two parts. -/
def fet_factor (X A : Type) (an : X → A) (sy : A → X) (E : X → ℝ) (e : A → ℝ) : Prop :=
  Function.LeftInverse sy an ∧ Function.RightInverse sy an ∧ ∀ x, E x = e (an x)

/-- **M (proved, `Pilot.Proof.fet_velocity_periodic`).** The velocity factor on the periodic carrier: `L²` of the
circle of length `T` (normalized Haar measure `dθ/(2π)` up to the length) and `ℓ²(ℤ)` by the Fourier
coefficients, with `‖f‖² = Σ |f̂(n)|²` (Parseval). mathlib: `fourierBasis`, `HilbertBasis.repr`,
`LinearIsometryEquiv.norm_map` (`tsum_sq_fourierCoeff` is the same identity in integral form). Complex-valued;
the real waves of the manuscript are the Hermitian-symmetric sequences (a restriction, not a further bridge). -/
def fet_velocity_periodic : Prop :=
  ∀ (T : ℝ) (hT : 0 < T), haveI : Fact (0 < T) := ⟨hT⟩
    fet_factor (Lp ℂ 2 (@AddCircle.haarAddCircle T _)) (lp (fun _ : ℤ => ℂ) 2)
      fourierBasis.repr fourierBasis.repr.symm (fun f => ‖f‖ ^ 2) (fun c => ‖c‖ ^ 2)

end Pilot.Leaf

/-! The carriers built here (constructions, not leaves; namespace `Pilot.MF.Carrier`). -/

namespace Pilot.MF.Carrier

/-- `v` is the weak derivative of `u` against every smooth `T`-periodic test function (the actual carrier's
derivative, contract D3: "the two-sided, correctly normalized trace/weak-derivative Fourier equivalence"). -/
def IsWeakDerivPer (T : ℝ) [Fact (0 < T)] (u v : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → Function.Periodic φ T →
    ∫ t in (0 : ℝ)..T, (u : AddCircle T → ℂ) (t : AddCircle T) * deriv φ t =
      -∫ t in (0 : ℝ)..T, (v : AddCircle T → ℂ) (t : AddCircle T) * φ t

/-- The periodic mean-zero displacement energy space `H¹_per,0`, built here on mathlib's `L²` of the circle:
elements with a weak derivative in `L²` and zero mean (the construction of the carrier, brief: "a goal whose
carrier must be built first gets the construction as its own M leaf"; the definition is the construction, its
properties are `fet_displacement_periodic`). -/
def H1per0 (T : ℝ) [Fact (0 < T)] : Type :=
  {u : Lp ℂ 2 (@AddCircle.haarAddCircle T _) //
    (∃ v, IsWeakDerivPer T u v) ∧ fourierCoeff (u : AddCircle T → ℂ) 0 = 0}

/-- The weighted coefficient space: `c₀ = 0` and `Σ (2πn/T)² |cₙ|² < ∞`. -/
def Wseq (T : ℝ) : Type := {c : ℤ → ℂ // c 0 = 0 ∧ Summable fun n : ℤ => ‖(2 * π * n / T : ℝ) • c n‖ ^ 2}

/-- The displacement energy `‖u'‖²` (the weak derivative is unique in `L²`; any choice serves). -/
noncomputable def derivEnergy (T : ℝ) [Fact (0 < T)] (u : H1per0 T) : ℝ := ‖Classical.choose u.2.1‖ ^ 2

/-- The weighted coefficient energy `Σ (2πn/T)² |cₙ|²`. -/
noncomputable def coeffEnergy (T : ℝ) (c : Wseq T) : ℝ := ∑' n : ℤ, ‖(2 * π * n / T : ℝ) • c.1 n‖ ^ 2

end Pilot.MF.Carrier

namespace Pilot.Leaf

open Pilot.MF.Carrier

/-- **M (open).** The displacement factor on the periodic carrier: the analysis map is the Fourier coefficient map
(pinned, so that no other bijection serves), it is onto the weighted space with a two-sided inverse, and it carries
`‖u'‖²` to `Σ (2πn/T)²|ûₙ|²`. Estimate: the coefficient identity `(u')^(n) = (2πin/T) û(n)` from the test
function `t ↦ e^{-2πint/T}` (`fourierCoeff_eq_intervalIntegral`, `hasDerivAt` of `fourier`), then Parseval for
`u'` (`tsum_sq_fourierCoeff`); onto-ness by the `L²` sums `Σ cₙ eₙ`, `Σ (2πin/T) cₙ eₙ`
(`fourierBasis.repr.symm`) and the weak-derivative identity against smooth `φ` through the Fourier coefficients of
`φ'`; about 300-500 lines. -/
def fet_displacement_periodic : Prop :=
  ∀ (T : ℝ) (hT : 0 < T), haveI : Fact (0 < T) := ⟨hT⟩
    ∃ (an : H1per0 T → Wseq T) (sy : Wseq T → H1per0 T),
      (∀ u, (an u).1 = fourierCoeff (u.1 : AddCircle T → ℂ)) ∧
      fet_factor (H1per0 T) (Wseq T) an sy (derivEnergy T) (coeffEnergy T)

/-- **M (proved, `Pilot.Proof.fet_transport`).** The factor statement transports along an energy-preserving
bijection of carriers (used for the twisted circle and the Dirichlet interval, below). -/
def fet_transport : Prop :=
  ∀ (X Y A : Type) (φ : X ≃ Y) (an : Y → A) (sy : A → Y) (EX : X → ℝ) (EY : Y → ℝ) (e : A → ℝ),
    (∀ x, EX x = EY (φ x)) → fet_factor Y A an sy EY e →
      fet_factor X A (an ∘ φ) (φ.symm ∘ sy) EX e

/-- **M (open).** The reductions of the other two carriers to the periodic one: for the twisted circle
(`H¹_tw × L²_tw`, contract B3 C), multiplication by `e^{-iθ/2}` (C.SPECT: "Multiplication by `e^{-iθ/2}` gives
the ordinary circle Fourier problem"); for the Dirichlet interval `H¹₀(0,L) × L²` (Q, F), the odd extension to the
circle of length `2L` (F.WAVE: "Odd periodic extension gives the sine modes"). Stated as the existence of an
energy-preserving bijection from the carrier `X` onto a periodic carrier `Y`; the carriers `X` (the actual twisted
and Dirichlet spaces) are built as `H1per0` is. Estimate: the two constructions and their energy identities
(the twist changes the frequency by `1/2`, the odd extension doubles the length), about 150-250 lines each. -/
def fet_reduction (X Y : Type) (EX : X → ℝ) (EY : Y → ℝ) : Prop := ∃ φ : X ≃ Y, ∀ x, EX x = EY (φ x)

/-! ## `round_character_spectrum_goal`, `_multiplicity_goal`, `_complete_goal` (S.ROUND; D3, E2 M2) -/

end Pilot.Leaf

namespace Pilot.MF.Carrier

/-- The round `S³ ⊂ ℂ²` carrier built from mathlib: `F : ℂ² → ℂ` homogeneous of degree
zero, smooth off the origin, of right character `k` (`F (e^{iξ} x) = e^{-ikξ} F x`); its round Laplacian is
`-(Δ F)(x/‖x‖)` with `Δ = InnerProductSpace.laplacianWithin · {x ≠ 0}` on `EuclideanSpace ℂ (Fin 2)` as a real
inner product space (for a degree-zero extension the ambient Laplacian on the unit sphere is the spherical one). The leaf is that
this operator maps the character-`k` class into itself, so that the goal's carrier and operator are these. -/
def SmoothRightChar (k : ℤ) (F : EuclideanSpace ℂ (Fin 2) → ℂ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) F {x | x ≠ 0} ∧ (∀ (t : ℝ) x, 0 < t → F ((t : ℂ) • x) = F x) ∧
    ∀ (ξ : ℝ) x, F (Complex.exp (ξ * Complex.I) • x) = Complex.exp (-(k * ξ) * Complex.I) * F x

/-- The round Laplacian of a degree-zero function, re-extended at degree zero. -/
noncomputable def negRoundLap (F : EuclideanSpace ℂ (Fin 2) → ℂ) : EuclideanSpace ℂ (Fin 2) → ℂ :=
  fun x => -(InnerProductSpace.laplacianWithin F {y | y ≠ 0} ((‖x‖⁻¹ : ℂ) • x))

/-- The bidegree `(p, q)` of character `k` and level `h`: `p + q = |k| + 2h`, `q - p = k`. -/
def bideg (k : ℤ) (h : ℕ) : ℕ × ℕ :=
  (h + (if k < 0 then k.natAbs else 0), h + (if 0 ≤ k then k.natAbs else 0))

/-- The variables `z₁, z₂` (`Sum.inl`) and the formal conjugates `w₁, w₂` (`Sum.inr`), with weights `(1,0)`, `(0,1)`. -/
def bweight : Fin 2 ⊕ Fin 2 → ℕ × ℕ := Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

/-- The harmonic operator `Σᵢ ∂_{zᵢ} ∂_{wᵢ}` on polynomials in `z, w`. -/
noncomputable def harmOp : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
  ∑ i : Fin 2, (MvPolynomial.pderiv (Sum.inl i)).toLinearMap ∘ₗ (MvPolynomial.pderiv (Sum.inr i)).toLinearMap

/-- The harmonic polynomials of bidegree `(p, q)`: a concrete carrier built from mathlib's `MvPolynomial`,
`weightedHomogeneousSubmodule` and `pderiv`. -/
noncomputable def harmonicPiece (p q : ℕ) : Submodule ℂ (MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ bweight (p, q) ⊓ LinearMap.ker harmOp

end Pilot.MF.Carrier

namespace Pilot.Leaf

open Pilot.MF.Carrier

/-- **M (open).** See `SmoothRightChar`. Estimate: smoothness of `Δ F` off the origin, homogeneity of degree `-2`
of `Δ F` (scaling of the second derivative), and invariance of the Laplacian under the unitary map
`x ↦ e^{iξ} x` (a linear isometry of `ℝ⁴`); about 150 lines. -/
def round_carrier_closed : Prop :=
  ∀ (k : ℤ) (F : EuclideanSpace ℂ (Fin 2) → ℂ), SmoothRightChar k F → SmoothRightChar k (negRoundLap F)

/-- **M (open).** Existence: for every `k` and `h` a nonzero eigenfunction with eigenvalue `ℓ(ℓ+2)`,
`ℓ = |k| + 2h` (the explicit harmonic polynomial `z̄₁^p z₂^q`-type eigenfunction of bidegree `(p, q)`,
`q - p = k`, `p + q = ℓ`, S251-266). Estimate: on the constructed carrier, compute `Δ` of the homogeneous
extension of a harmonic polynomial (Euler's identity for homogeneous functions); about 100 lines. -/
def rcs_existence (S : ℤ → Type) [∀ k, Zero (S k)] [∀ k, SMul ℝ (S k)] (L : ∀ k, S k → S k) : Prop :=
  ∀ (k : ℤ) (h : ℕ), ∃ u : S k, u ≠ 0 ∧
    L k u = (((k.natAbs + 2 * h : ℕ) : ℝ) * (((k.natAbs + 2 * h : ℕ) : ℝ) + 2)) • u

/-- **M (open).** Exhaustion: every eigenvalue of a nonzero character-`k` eigenfunction is `ℓ(ℓ+2)` with
`ℓ = |k| + 2h`. Estimate: the equivariant harmonic decomposition of `L²(S³)` (Peter-Weyl for `SU(2)` on this
carrier), with `round_character_complete`; the largest piece, about 800-1500 lines (no Peter-Weyl or spherical
harmonics in the pinned mathlib). -/
def rcs_exhaustion (S : ℤ → Type) [∀ k, Zero (S k)] [∀ k, SMul ℝ (S k)] (L : ∀ k, S k → S k) : Prop :=
  ∀ (k : ℤ) (lam : ℝ) (u : S k), u ≠ 0 → L k u = lam • u →
    ∃ h : ℕ, lam = ((k.natAbs + 2 * h : ℕ) : ℝ) * (((k.natAbs + 2 * h : ℕ) : ℝ) + 2)

/-- **M (open).** The polynomial dimension: `dim harmonicPiece (p, q) = p + q + 1`, i.e. `(p+1)(q+1) - pq` (agent
A proved the arithmetic, `Patterns.Finite.Algebra`). Estimate: `harmOp` maps bidegree `(p,q)` onto `(p-1,q-1)`
(a triangular argument on monomials), then rank-nullity with `dim = (p+1)(q+1)` of the bihomogeneous piece;
about 200-300 lines. -/
def rcm_polynomial_dimension : Prop := ∀ p q : ℕ, Module.finrank ℂ (harmonicPiece p q) = p + q + 1

/-- **M (open).** The identification: the geometric eigenspace of degree `ℓ` and character `k` is linearly
equivalent to the harmonic polynomials of the bidegree `bideg k h` (restriction to `S³` is injective on harmonic
polynomials; every eigenfunction is such a restriction). Needs `round_carrier_closed`, `rcs_exhaustion` and
completeness. Estimate: about 300 lines after those. -/
def rcm_identification (V : ℤ → ℕ → Type) [∀ k l, AddCommGroup (V k l)] [∀ k l, Module ℂ (V k l)] : Prop :=
  ∀ (k : ℤ) (h : ℕ), Nonempty (V k (k.natAbs + 2 * h) ≃ₗ[ℂ] harmonicPiece (bideg k h).1 (bideg k h).2)

/-- **M (open).** A dense subspace of the character-`k` subspace `E` (polynomial restrictions projected to the
character, dense by Stone-Weierstrass, mathlib `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`,
and continuous functions dense in `L²`, `ContinuousMap.toLp_denseRange`; the character projection is a
continuous averaging). Estimate: about 150 lines once the carrier `E` is built. -/
def rcc_dense (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : Submodule ℂ E) : Prop :=
  D.topologicalClosure = ⊤

/-- **M (open).** That dense subspace lies in the span of the character-`k` harmonics (every polynomial restricted
to `S³` is a finite sum of harmonics: the harmonic decomposition `P_d = H_d ⊕ |x|² P_{d-2}`). Estimate: about 200
lines with `rcm_polynomial_dimension`'s surjectivity. -/
def rcc_contained (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D span : Submodule ℂ E) : Prop :=
  D ≤ span

/-! ## `projective_phase_lift_goal` (S.BUNDLE; D3, E2 M2) -/

/-- **M (open).** Integrality (the converse direction, S291-318): if a lift with curvature `c` exists on a
projective line of an admitted family (`d ≥ 2`), then `c` is a positive integer (chart curvature integral `2πc`
and exponential return; B5 `S.CHART`: "On a projective line the chart curvature integral is `2πQ`; exponential
return gives `Q = ns_*`"). Estimate: on the constructed bundle, Chern-Weil for a line bundle on `ℂP¹` (not in the
pinned mathlib): about 400-800 lines. -/
def ppl_integrality (Lift : ℕ → ℝ → Prop) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c : ℝ, 0 < c → Lift d c → ∃ n : ℕ+, c = n

/-- **M (open).** Existence by the `n`-th tensor power (S708-717): for every positive integer `n` the lift with
curvature `n` exists, with compatible chart transitions on the family. Estimate: the bundle `O(n)` with its
connection on each projective line and the restriction to every line; about 300-600 lines (needs the
construction of `PhaseLiftWithPrescribedCurvature` itself, contract D3). -/
def ppl_tensor_power (Lift : ℕ → ℝ → Prop) : Prop := ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ+, Lift d n

/-- **H, UNTRACED.** C-LIFT/C-DOMAIN (OPL-0031/0032; contract B2 row `S0, Slift, Sport`: "OPL-0031/0032 are
C-LIFT/C-DOMAIN", L2 **UNTRACED**; `Targets.lean`: "its physical use still requires C-LIFT/C-DOMAIN (L2,
UNTRACED)"): on every projective line of an admitted finite family the physical phase comparison `Phys` is the
geometric lift `Lift`. `Phys` is the free function of the author's `msg_811`; this is the only condition the
documents state on it. -/
def ppl_C_LIFT_C_DOMAIN (Phys Lift : ℕ → ℝ → Prop) : Prop := ∀ d : ℕ, 2 ≤ d → ∀ c : ℝ, Phys d c ↔ Lift d c

/-! ## `spin_metric_family_goal` (S.FIN, S650-693; I-sp-V lines 693-698) -/

/-- **M (open).** The dispersion of the diagnostic metric family of `work/I-sp.md` lines 693-698 ("multiply the
unit right-circle metric by `λ²` along its generator `V`", `Δ_λ = Δ_K + (λ⁻² - 1)V²`, `VΦ = -ikΦ`): at `|k| = 1`
the squared frequencies of the degrees `ℓ = 1, 3, 5` are `D(ℓ(ℓ+2) - 1 + λ⁻²)` with `D = Ω_λ² > 0` (I-sp prints
`ω₁² = Ω_λ²(2 + λ⁻²)`, `ω₃² = Ω_λ²(14 + λ⁻²)` and uses `ω₅` for the "independent degree-five prediction").
Mathematics: the round spectrum `ℓ(ℓ+2)` (M2, `rcs_*`) and the operator identity for the deformed metric.
Estimate: after `rcs_existence`/`rcs_exhaustion`, the identity `Δ_λ = Δ_K + (λ⁻²-1)V²` on the constructed carrier,
about 100 lines. -/
def smf_dispersion (omegaSq : ℕ → ℝ) (D lamInvSq : ℝ) : Prop :=
  0 < D ∧ ∀ l ∈ [1, 3, 5], omegaSq l = D * ((l : ℝ) * ((l : ℝ) + 2) - 1 + lamInvSq)

/-! ## `row_join_goal`: the part the closed instance does not cover -/

/-- **M (open).** `T.ROW.r.s` (contract B3: "Join the actual signed source row to the corresponding source appendix.
770 cells, including the seven dispositions of the joint row"): for each row `r` and coordinate
`s ∈ {q, col, fl, sp, in, gc, ec}`, the closing table's disposition tag `Tcell r s` is the image, under one legend
per coordinate (T47-52), of the leading disposition word `App r s` of row `r` in that coordinate's appendix (for
example Q's `Relative`, `Balance`, `Share`, `Class`; C's `W`). The statement is falsifiable: one appendix word
must always give the same tag. Estimate: transcribe the 770 tags and the 770 appendix words with the generator of
`Pilot/MF/DataClosures.lean` (two more columns per table), write the seven legends from T47-52 and check by
`decide +kernel`; one generator extension. -/
def rowjoin_T_coordinates (Tcell App : ℕ → Fin 7 → String) : Prop :=
  ∃ legend : Fin 7 → String → String, ∀ r ∈ List.range' 1 110, ∀ s : Fin 7, Tcell r s = legend s (App r s)

end Pilot.Leaf

/-! ## Proofs of M leaves -/

theorem Pilot.Proof.fet_velocity_periodic : Pilot.Leaf.fet_velocity_periodic := by
  intro T hT
  haveI : Fact (0 < T) := ⟨hT⟩
  refine ⟨fun f => fourierBasis.repr.symm_apply_apply f, fun c => fourierBasis.repr.apply_symm_apply c,
    fun f => ?_⟩
  simp

theorem Pilot.Proof.fet_transport : Pilot.Leaf.fet_transport := by
  intro X Y A φ an sy EX EY e hE ⟨hl, hr, hen⟩
  refine ⟨fun x => ?_, fun a => ?_, fun x => ?_⟩
  · simp [Function.comp, hl (φ x)]
  · simp [Function.comp, hr a]
  · simp [Function.comp, hE x, hen (φ x)]

/-! ## The splits -/

/-- **Split** of `full_energy_transform_goal`: on a carrier `displacement × velocity` with the energy the sum of
the two parts, the goal is the factor statement on each part. -/
theorem Pilot.Split.full_energy_transform_goal_split (X A V B : Type) (anX : X → A) (syX : A → X)
    (EX : X → ℝ) (eX : A → ℝ) (anV : V → B) (syV : B → V) (EV : V → ℝ) (eV : B → ℝ)
    (hX : Pilot.Leaf.fet_factor X A anX syX EX eX) (hV : Pilot.Leaf.fet_factor V B anV syV EV eV) :
    Patterns.Finite.Targets.full_energy_transform_goal (X × V) (A × B) (Prod.map anX anV) (Prod.map syX syV)
      (fun p => EX p.1 + EV p.2) (fun c => eX c.1 + eV c.2) := by
  obtain ⟨hlX, hrX, heX⟩ := hX
  obtain ⟨hlV, hrV, heV⟩ := hV
  refine ⟨fun p => ?_, fun c => ?_, fun p => ?_⟩
  · simp [Prod.map, hlX p.1, hlV p.2]
  · simp [Prod.map, hrX c.1, hrV c.2]
  · simp [Prod.map, heX p.1, heV p.2]

/-- **Split** of `round_character_spectrum_goal`: existence and exhaustion. -/
theorem Pilot.Split.round_character_spectrum_goal_split (S : ℤ → Type) [∀ k, Zero (S k)] [∀ k, SMul ℝ (S k)]
    (L : ∀ k, S k → S k) (hE : Pilot.Leaf.rcs_existence S L) (hX : Pilot.Leaf.rcs_exhaustion S L) :
    Patterns.Finite.Targets.round_character_spectrum_goal S L := by
  intro k lam
  constructor
  · rintro ⟨u, hu, hL⟩
    exact hX k lam u hu hL
  · rintro ⟨h, rfl⟩
    exact hE k h

theorem Pilot.MF.bideg_sum (k : ℤ) (h : ℕ) :
    (Pilot.MF.Carrier.bideg k h).1 + (Pilot.MF.Carrier.bideg k h).2 = k.natAbs + 2 * h := by
  unfold Pilot.MF.Carrier.bideg
  by_cases hk : k < 0
  · have : ¬ (0 ≤ k) := by omega
    simp [hk, this]; omega
  · have : 0 ≤ k := by omega
    simp [hk, this]; omega

/-- **Split** of `round_character_multiplicity_goal`: the identification with the harmonic polynomials of the
bidegree and the polynomial dimension `p + q + 1`. -/
theorem Pilot.Split.round_character_multiplicity_goal_split (V : ℤ → ℕ → Type) [∀ k l, AddCommGroup (V k l)]
    [∀ k l, Module ℂ (V k l)] (hI : Pilot.Leaf.rcm_identification V) (hD : Pilot.Leaf.rcm_polynomial_dimension) :
    Patterns.Finite.Targets.round_character_multiplicity_goal V := by
  intro k h
  obtain ⟨e⟩ := hI k h
  rw [LinearEquiv.finrank_eq e, hD, Pilot.MF.bideg_sum]

/-- **Split** of `round_character_complete_goal`: a dense subspace contained in the span. -/
theorem Pilot.Split.round_character_complete_goal_split (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D span : Submodule ℂ E) (hD : Pilot.Leaf.rcc_dense E D) (hC : Pilot.Leaf.rcc_contained E D span) :
    Patterns.Finite.Targets.round_character_complete_goal E span := by
  unfold Patterns.Finite.Targets.round_character_complete_goal
  apply top_unique
  rw [← hD]
  exact Submodule.topologicalClosure_mono hC

/-- **Split** of `projective_phase_lift_goal`: integrality and the tensor-power existence. -/
theorem Pilot.Split.projective_phase_lift_goal_split (Lift : ℕ → ℝ → Prop)
    (hI : Pilot.Leaf.ppl_integrality Lift) (hT : Pilot.Leaf.ppl_tensor_power Lift) :
    Patterns.Finite.Targets.projective_phase_lift_goal Lift := by
  intro d hd Q s hQ hs
  constructor
  · intro hL
    obtain ⟨n, hn⟩ := hI d hd (Q / s) (div_pos hQ hs) hL
    exact ⟨n, by rw [div_eq_iff hs.ne'] at hn; exact hn⟩
  · rintro ⟨n, rfl⟩
    rw [mul_div_assoc, div_self hs.ne', mul_one]
    exact hT d hd n

/-- **Split** of `spin_metric_family_goal`: the dispersion of the metric family gives the three identities by algebra. -/
theorem Pilot.Split.spin_metric_family_goal_split (omegaSq : ℕ → ℝ) (D lamInvSq : ℝ)
    (h : Pilot.Leaf.smf_dispersion omegaSq D lamInvSq) :
    Patterns.Finite.Targets.spin_metric_family_goal omegaSq D lamInvSq := by
  obtain ⟨hD, hw⟩ := h
  have h1 := hw 1 (by simp)
  have h3 := hw 3 (by simp)
  have h5 := hw 5 (by simp)
  push_cast at h1 h3 h5
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h3]; ring
  · rw [h1]; field_simp; ring
  · rw [h3, h5]; ring

/-! ## The physical use of the lift, for every value of the free physical comparison (`msg_811`) -/

/-- The physical statement: on every projective line of an admitted family, a physical phase comparison with
curvature `Q/s` exists iff `Q = ns` for a positive integer `n`. -/
def Pilot.MF.PhysicalQuantization (Phys : ℕ → ℝ → Prop) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (Q s : ℝ), 0 < Q → 0 < s → (Phys d (Q / s) ↔ ∃ n : ℕ+, Q = (n : ℝ) * s)

/-- **For every** physical comparison `Phys` meeting the documents' one condition (C-LIFT/C-DOMAIN, UNTRACED),
the physical quantization holds, given the two mathematical leaves. The physical content is conditional on the H
leaf at its label, never more. -/
theorem Pilot.ForAll.projective_phase_lift_physical (Phys Lift : ℕ → ℝ → Prop)
    (hI : Pilot.Leaf.ppl_integrality Lift) (hT : Pilot.Leaf.ppl_tensor_power Lift)
    (hH : Pilot.Leaf.ppl_C_LIFT_C_DOMAIN Phys Lift) : Pilot.MF.PhysicalQuantization Phys := by
  intro d hd Q s hQ hs
  rw [hH d hd]
  exact Pilot.Split.projective_phase_lift_goal_split Lift hI hT d hd Q s hQ hs

/-- Without the H leaf the physical outcome is not fixed by the mathematics: two comparisons, both on the same
geometric lift, one meeting C-LIFT/C-DOMAIN and one not, give different outcomes at curvature `3/2` on a line of a
family with `d = 2` (`Lift` the integer curvatures; the second admits every curvature). -/
theorem Pilot.ForAll.projective_phase_lift_needs_C_LIFT :
    let Lift : ℕ → ℝ → Prop := fun _ c => ∃ n : ℕ+, c = n
    Pilot.Leaf.ppl_C_LIFT_C_DOMAIN Lift Lift ∧ ¬ Pilot.Leaf.ppl_C_LIFT_C_DOMAIN (fun _ _ => True) Lift ∧
      ¬ Lift 2 (3 / 2) ∧ (fun (_ : ℕ) (_ : ℝ) => True) 2 (3 / 2) := by
  intro Lift
  have h32 : ¬ Lift 2 (3 / 2) := by
    rintro ⟨n, hn⟩
    have h1 : (1 : ℝ) < n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (PNat.pos n)
      rcases this.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h] at hn; norm_num at hn
    have h2 : (n : ℝ) < 2 := by rw [← hn]; norm_num
    have : (1 : ℕ) < (n : ℕ) := by exact_mod_cast h1
    have : (n : ℕ) < 2 := by exact_mod_cast h2
    omega
  refine ⟨fun d _ c => Iff.rfl, fun h => h32 ((h 2 le_rfl (3 / 2)).mp trivial), h32, trivial⟩
