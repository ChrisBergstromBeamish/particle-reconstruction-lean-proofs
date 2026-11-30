import Mathlib
import Patterns.Finite.Targets

/-!
# Pilot.MF.Traceless: `traceless_hermitian_dimension_goal` (decomposition pilot, track MF)

`C.COMP`, `C.RANK`, C466-539 of `work/III-pat-col.md` (A.82): "Check dimension eight for traceless Hermitian
three-by-three matrices" (contract B4, `C.COMP, C.RANK` row). Plain mathematics (kind M): the real subspace of
traceless Hermitian `3 × 3` complex matrices is linearly equivalent to `ℝ⁸` by the eight real coordinates
`Re A₀₀, Re A₁₁, Re A₀₁, Im A₀₁, Re A₀₂, Im A₀₂, Re A₁₂, Im A₁₂`. No physical premise enters; the physical use of
the matrices (colour comparison, `COMP` **IMPORT** in the contract's B4 row) is not asserted here.
-/

namespace Pilot.MF.Traceless

open Matrix

/-- Traceless Hermitian `3 × 3` complex matrices, as a real subspace. -/
def S : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {A | A.IsHermitian ∧ A.trace = 0}
  add_mem' := by
    rintro A B ⟨hA, tA⟩ ⟨hB, tB⟩
    exact ⟨hA.add hB, by rw [Matrix.trace_add, tA, tB, add_zero]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero _ _⟩
  smul_mem' := by
    rintro r A ⟨hA, tA⟩
    refine ⟨Matrix.IsHermitian.ext fun i j => ?_, by rw [Matrix.trace_smul, tA, smul_zero]⟩
    simp only [Matrix.smul_apply, star_smul, star_trivial, hA.apply]

theorem herm_entry {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) (i j : Fin 3) :
    A j i = star (A i j) := by
  rw [← hA.apply i j, star_star]

theorem diag_im {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) (i : Fin 3) : (A i i).im = 0 := by
  have h := hA.apply i i
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

/-- The eight real coordinates. -/
def coords (A : Matrix (Fin 3) (Fin 3) ℂ) : Fin 8 → ℝ :=
  ![(A 0 0).re, (A 1 1).re, (A 0 1).re, (A 0 1).im, (A 0 2).re, (A 0 2).im, (A 1 2).re, (A 1 2).im]

/-- The matrix with given coordinates. -/
def build (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![⟨v 0, 0⟩, ⟨v 2, v 3⟩, ⟨v 4, v 5⟩;
     ⟨v 2, -v 3⟩, ⟨v 1, 0⟩, ⟨v 6, v 7⟩;
     ⟨v 4, -v 5⟩, ⟨v 6, -v 7⟩, ⟨-v 0 - v 1, 0⟩]

theorem build_mem (v : Fin 8 → ℝ) : build v ∈ S := by
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [build, Complex.ext_iff]
  · rw [Matrix.trace_fin_three]
    apply Complex.ext <;> simp [build]

/-- The linear equivalence of the subspace with `ℝ⁸`. -/
noncomputable def equiv : S ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun A := coords A.1
  map_add' A B := by
    ext i; fin_cases i <;> simp [coords]
  map_smul' r A := by
    ext i; fin_cases i <;> simp [coords]
  invFun v := ⟨build v, build_mem v⟩
  left_inv A := by
    obtain ⟨A, hH, hT⟩ := A
    have h10 := herm_entry hH 0 1
    have h20 := herm_entry hH 0 2
    have h21 := herm_entry hH 1 2
    have d0 := diag_im hH 0
    have d1 := diag_im hH 1
    have d2 := diag_im hH 2
    have tr : A 0 0 + A 1 1 + A 2 2 = 0 := by rw [← Matrix.trace_fin_three]; exact hT
    have tre := congrArg Complex.re tr
    simp only [Complex.add_re, Complex.zero_re] at tre
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [build, coords, Complex.ext_iff, h10, h20, h21, d0, d1, d2]
    linarith
  right_inv v := by
    ext i; fin_cases i <;> simp [coords, build]

theorem finrank_S : Module.finrank ℝ S = 8 := by
  rw [LinearEquiv.finrank_eq equiv, Module.finrank_fin_fun]

end Pilot.MF.Traceless

/-- **Closure** of `traceless_hermitian_dimension_goal` (C.COMP/C.RANK, C466-539): the traceless Hermitian
`3 × 3` matrices form a real subspace of dimension eight. Mathematics only; no hypothesis. -/
theorem Pilot.Closed.traceless_hermitian_dimension_goal_closed :
    Patterns.Finite.Targets.traceless_hermitian_dimension_goal :=
  ⟨Pilot.MF.Traceless.S, fun _ => Iff.rfl, Pilot.MF.Traceless.finrank_S⟩

#print axioms Pilot.Closed.traceless_hermitian_dimension_goal_closed
