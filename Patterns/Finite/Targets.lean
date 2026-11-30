import Mathlib

/-!
# Residual goals of agent A's share (NOT CERTIFIED)

This module is not a certified module. It contains no theorem: every entry is a
`def <Name>_goal : Prop`, the exact statement that remains to be proved, with its claim ID,
its source location and the exact missing step. No certified module imports it, and no
certified theorem assumes any of these propositions (prompt 2, CERTIFICATION: "Its
downstream results must not receive unconditional certification by assuming it").

Where a goal needs a carrier that mathlib does not supply (an energy space with trace or
weak derivative, the round `S³` with its Laplacian, a phase bundle on a projective line),
the carrier and its operations are explicit parameters of the goal. Instantiating them with
the actual construction is then part of the missing step; a goal never fixes them by an
added physical rule.
-/

namespace Patterns.Finite.Targets

/-! ## D3, readiness C (contract B5 `W.TRACE.QCFIGE`, `S.ROUND`, `S.BUNDLE`; D3; E2 M1, M2) -/

/-- `W.TRACE.QCFIGE`, Q245-273, C319-369, F406-447, I288-323, G351-379, E268-307; contract D3
`full_energy_transform`. For a carrier (Dirichlet interval `H¹₀ × L²`, twisted circle
`H¹_tw × L²_tw`, or periodic mean-zero `H¹ × L²`) with its analysis map to coefficient data
and its Fourier synthesis, both inverse identities and the identification of the integral
energy with the coefficient energy.
**Missing step:** the two-sided, correctly normalized trace/weak-derivative Fourier
equivalence for the actual carrier (mathlib has `L²` Fourier series on `AddCircle` and
Parseval, but not the energy-space equivalence with the weighted sequence space). -/
def full_energy_transform_goal (Carrier Coeff : Type) (energyAnalysis : Carrier → Coeff)
    (energySynthesis : Coeff → Carrier) (integralEnergy : Carrier → ℝ)
    (coefficientEnergy : Coeff → ℝ) : Prop :=
  Function.LeftInverse energySynthesis energyAnalysis ∧
  Function.RightInverse energySynthesis energyAnalysis ∧
  ∀ x, integralEnergy x = coefficientEnergy (energyAnalysis x)

/-- `S.ROUND`, S242-266, S311-345; contract D3 `round_character_spectrum`. On the smooth
right-character-`k` functions of the round `S³`, the eigenvalues of `-Δ` are exactly
`ℓ(ℓ+2)` with `ℓ = |k| + 2h`.
**Missing step:** the round Laplacian on `S³ ≃ SU(2)` and its identification with the
harmonic-polynomial action, with spectral exhaustion (an explicit polynomial eigenfunction
proves existence only). The eigenspace must be the geometric one, not defined as the
polynomial span. -/
def round_character_spectrum_goal (SmoothRightCharacter : ℤ → Type) [∀ k, Zero (SmoothRightCharacter k)]
    [∀ k, SMul ℝ (SmoothRightCharacter k)]
    (negRoundLaplacian : ∀ k, SmoothRightCharacter k → SmoothRightCharacter k) : Prop :=
  ∀ (k : ℤ) (lam : ℝ), (∃ u : SmoothRightCharacter k, u ≠ 0 ∧ negRoundLaplacian k u = lam • u) ↔
    ∃ h : ℕ, lam = ((k.natAbs + 2*h : ℕ) : ℝ) * (((k.natAbs + 2*h : ℕ) : ℝ) + 2)

/-- `S.ROUND`; contract D3 `round_character_multiplicity`: the geometric eigenspace of degree
`ℓ = |k| + 2h` has complex dimension `ℓ + 1`.
**Missing step:** as for `round_character_spectrum_goal`, with the equivariant harmonic
decomposition on this carrier and normalization. -/
def round_character_multiplicity_goal (roundHarmonicSpace : ℤ → ℕ → Type)
    [∀ k l, AddCommGroup (roundHarmonicSpace k l)] [∀ k l, Module ℂ (roundHarmonicSpace k l)] : Prop :=
  ∀ (k : ℤ) (h : ℕ), Module.finrank ℂ (roundHarmonicSpace k (k.natAbs + 2*h)) = k.natAbs + 2*h + 1

/-- `S.ROUND`; contract D3 `round_character_complete`: the span of the character-`k`
harmonics is dense in the character-`k` subspace.
**Missing step:** completeness of the round harmonics on the right-character subspace (a
Peter-Weyl statement for `SU(2)` on this carrier). -/
def round_character_complete_goal (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (spanOfRoundCharacterHarmonics : Submodule ℂ E) : Prop :=
  spanOfRoundCharacterHarmonics.topologicalClosure = ⊤

/-- `S.BUNDLE`, S291-318, S708-717; contract D3 `projective_phase_lift`: on a projective line
of an admitted finite family, a phase lift with prescribed curvature `Q da_c/s_*` exists iff
`Q = n s_*` for a positive integer `n`.
**Missing step:** the specific bundle construction with the manuscript's chart normalization
on every projective line and the converse by the `n`-th tensor power; its **physical** use
still requires C-LIFT/C-DOMAIN (L2, UNTRACED). -/
def projective_phase_lift_goal (PhaseLiftWithPrescribedCurvature : ℕ → ℝ → Prop) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Q s : ℝ), 0 < Q → 0 < s →
    (PhaseLiftWithPrescribedCurvature d (Q/s) ↔ ∃ n : ℕ+, Q = (n:ℝ)*s)

/-! ## Readiness-A claims not completed here -/

/-- `C.COMP`, `C.RANK`, C466-539: "Check dimension eight for traceless Hermitian
three-by-three matrices". Stated exactly over `ℝ`.
**Missing step:** an explicit real basis (or a linear equivalence with `ℝ⁸`) of the real
subspace; not completed in this run. -/
def traceless_hermitian_dimension_goal : Prop :=
  ∃ S : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ),
    (∀ A, A ∈ S ↔ (A.IsHermitian ∧ A.trace = 0)) ∧ Module.finrank ℝ S = 8

/-- `V.G`, `G.WIDTH`, G711-730: "The values `10.8, 1.5, 0.09` are expectations under the
separate Gaussian comparison", `34·P(|Z| > k)` for `k = 1, 2, 3`.
**Missing step:** certified enclosures of the standard Gaussian tail `1 - Φ(k)` at
`k = 1, 2, 3` (mathlib defines `gaussianReal` and `cdf` but supplies no numerical bounds). -/
def gaussian_expectations_goal : Prop :=
  let tail := fun k : ℝ => 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) k
  |34 * (2 * tail 1) - 10.8| < 0.05 ∧ |34 * (2 * tail 2) - 1.5| < 0.05 ∧
  |34 * (2 * tail 3) - 0.09| < 0.005

/-- `I.TEST`, I273: the Coleman-Glashow combination from the listed differences S020D
(`D_{Σ⁻} - D_{Σ⁺}`, FC), S017D (`D_n - D_p`, AC), S023D (`D_{Ξ⁻} - D_{Ξ⁰}`, FC) is
`-0.0633325` MeV, uncertainty at most `0.2900004` MeV.
**Missing step:** generating the three difference entries (central value and error) from
`evidence/III-pat/properties_baryons.md`; the arithmetic is then exact. -/
def coleman_glashow_goal (dSigma dN dXi eSigma eN eXi : ℚ) : Prop :=
  dSigma - dN - dXi = -633325/10^7 ∧ eSigma + eN + eXi ≤ 2900004/10^7

/-- `I.TEST`, I272: `D_{Σc⁺⁺} + D_{Σc⁰} - 2D_{Σc⁺} = 2.420^{+0.173}_{-0.333}` MeV from the
differences B104D13 and B104D14 (the copied `Σ_c` mass cells of the frozen list would give
a spurious zero, which `Census` does not use).
**Missing step:** generating B104D13 and B104D14 from the evidence. -/
def sigma_c_spacing_goal (d13 d14 : ℚ) : Prop := d13 + d14 = 2420/1000

/-- `C.COMP`, C181-312, C673-682: on `R = N_c Σ Q_f²` with light sum `2/3`, the BAI 01 point
gives `N_eff = 3.570 ± 0.090_stat` and `0.225` from the stated systematic term; the compiled
peak `3455.6–3540.1` and width ratio `20.785`; `ħ b/Γ = 8.33716·10⁻¹⁷` s at the printed
centres. **Missing step:** generating the BAI 01 row, the peak rows and the width/branching
centres from `evidence/III-pat/R_ratio_compilation.dat` and the listings (the light sum
`2/3` and the pion factor are exact: `(2/3)², (1/3)²` arithmetic). -/
def colour_comparison_values_goal (R dRstat dRsys : ℚ) : Prop :=
  |R / (2/3) - 3570/1000| < 5/10^4 ∧ |dRstat / (2/3) - 90/1000| < 5/10^4 ∧
  |dRsys / (2/3) - 225/1000| < 5/10^4

/-- `V.C`, C39-312, C673-675: 1,400 `R` points, 45 series, 876 `EXCLSUM` points, 16 selected
peak points, 9 S009T lines, the 218 S027 lines split `29+8+70+61+50`, ten `Δ, Ω` rows with
`j = 3/2`, and zero independently read `J_C` values.
**Missing step:** the generator for `R_ratio_compilation.dat`, `searches.md` (S027, S009T)
and the colour program's row rules; not attempted in this run. -/
def colour_census_goal (rPoints series exclsum peaks s009t : ℕ) (s027 : List ℕ) : Prop :=
  rPoints = 1400 ∧ series = 45 ∧ exclsum = 876 ∧ peaks = 16 ∧ s009t = 9 ∧
  s027 = [29, 8, 70, 61, 50] ∧ s027.sum = 218

/-- `T.SPIN`, T226: "Its 41 entries have 15 zero, 15 half, three unit, five three-half and
three undetermined spin labels." **Missing step:** a machine-readable map from the 41
roster names to frozen rows (the frozen list keys rows by roster line, `H01…H27`, which
`Roster.roster_spin_counts` uses for the 77 keyed rows; a name-level map is not in the
evidence). -/
def roster_name_spin_goal (spinOf : String → String) (names : List String) : Prop :=
  (["0", "1/2", "1", "3/2"].map (fun s => names.countP (fun n => spinOf n == s))) = [15, 15, 3, 5] ∧
  names.countP (fun n => spinOf n ∉ ["0", "1/2", "1", "3/2"]) = 3

/-- `Q.DELTA`, Q350: "III-bottom independently gives a family `0 < ρ < 1` with the same 41
total charges and different fifth-mode shares." **Missing step:** the `III-bottom.md`
family as data; then the statement is a finite identity in `ρ`. -/
def bottom_share_family_goal (totals : ℝ → List ℚ) (fifth : ℝ → List ℝ) : Prop :=
  ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ < 1 → 0 < ρ₂ → ρ₂ < 1 → ρ₁ ≠ ρ₂ →
    totals ρ₁ = totals ρ₂ ∧ fifth ρ₁ ≠ fifth ρ₂

/-- Row families `Q.ROW.r`, `C.ROW.r`, `F.ROW.r`, `S.ROW.r`, `I.ROW.r`, `G.ROW.r`, `E.ROW.r`,
`T.ROW.r.s` (contract B3, readiness A for transcription; D1 `row_join`): every target cell
equals the projection of its identified source row. **Missing step:** generators for the
eight row tables of the targets (Q72-181, C54-163, F56-165, S49-158, I57-166, G48-157,
E57-166, T54-163) and the per-column extraction rules; the frozen rows themselves are in
`Census.frozenRows` (row `r` at A.12 line `8 + r`, proved there). -/
def row_join_goal (TargetCell : Type) (targetCell sourceProjection : TargetCell → String) : Prop :=
  ∀ c, targetCell c = sourceProjection c

/-- `S.FIN`, S650-693: on the cited metric family, `D = (ω₃² - ω₁²)/12`,
`λ⁻² = ω₁²/D - 2`, `ω₅² - ω₃² = 20D`. **Missing step:** the metric family's dispersion
relation as stated in I-sp-V (not read in this run); with it the identities are algebra. -/
def spin_metric_family_goal (omegaSq : ℕ → ℝ) (D lamInvSq : ℝ) : Prop :=
  D = (omegaSq 3 - omegaSq 1) / 12 ∧ lamInvSq = omegaSq 1 / D - 2 ∧ omegaSq 5 - omegaSq 3 = 20 * D

end Patterns.Finite.Targets
