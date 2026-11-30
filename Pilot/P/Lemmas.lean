import Mathlib

/-!
# Pilot.P.Lemmas: three general lemmas for constants that are fixed or not yet fixed

Plain mathematics (kind M), proved once, so that a program can generate the theorem for each
constant. The unknowns are a point `θ : ι → ℝ` (for the physical constants, the logarithms of the
27 constants, the columns of `Patterns.Finite.Ranks.PhysicalScale`); an observable of the
log-linear kind is a rational row `r : ι → ℚ`, with value `dot r θ = ∑ y, r y * θ y` (the
logarithmic derivatives of `Patterns.Finite.Ranks.historical` are such rows).

* `dot_add_of_qdot_zero`: moving `θ` by a rational vector `k` orthogonal to a row leaves that
  observable unchanged (used for "not yet fixed": a partner that fits the same observations).
* `coord_fixed_of_combination`: if the unit vector of `x` is a rational combination of rows, two
  points that agree on those rows agree on `x` (used for "this observation fixes it").
* `row_needed`: if `k` is orthogonal to every row but one and not to that one, two points that
  agree on all the other rows can still differ on the remaining one (used for "no observation in
  the list can be dropped").
-/

namespace Pilot.Lin

open Finset

variable {ι : Type*} [Fintype ι]

/-- The value at `θ` of the log-linear observable with row `r`. -/
noncomputable def dot (r : ι → ℚ) (θ : ι → ℝ) : ℝ := ∑ y, (r y : ℝ) * θ y

/-- The same sum over the rationals, for rational vectors (decidable by computation). -/
def qdot (r k : ι → ℚ) : ℚ := ∑ y, r y * k y

/-- A rational vector seen as a real point. -/
def toReal (k : ι → ℚ) : ι → ℝ := fun y => (k y : ℝ)

theorem dot_toReal (r k : ι → ℚ) : dot r (toReal k) = (qdot r k : ℝ) := by
  simp [dot, qdot, toReal]

theorem dot_add (r : ι → ℚ) (θ k : ι → ℝ) : dot r (θ + k) = dot r θ + dot r k := by
  simp [dot, mul_add, sum_add_distrib]

/-- Lemma 1. A rational vector orthogonal to a row moves no value of that observable. -/
theorem dot_add_of_qdot_zero (r k : ι → ℚ) (h : qdot r k = 0) (θ : ι → ℝ) :
    dot r (θ + toReal k) = dot r θ := by
  rw [dot_add, dot_toReal, h, Rat.cast_zero, add_zero]

omit [Fintype ι] in
/-- The coordinate `x` of the shifted point. -/
theorem add_toReal_apply (θ : ι → ℝ) (k : ι → ℚ) (x : ι) : (θ + toReal k) x = θ x + (k x : ℝ) := rfl

omit [Fintype ι] in
/-- A shift with a nonzero coordinate changes that coordinate. -/
theorem add_toReal_ne (θ : ι → ℝ) (k : ι → ℚ) (x : ι) (hx : k x ≠ 0) : (θ + toReal k) x ≠ θ x := by
  rw [add_toReal_apply]
  intro h
  have : ((k x : ℚ) : ℝ) = 0 := by linarith
  exact hx (by exact_mod_cast this)

/-- The coordinate `x` as a combination of rows, when its unit vector is that combination. -/
theorem coord_eq_combination [DecidableEq ι] {κ : Type*} [Fintype κ] (rows : κ → ι → ℚ) (w : κ → ℚ)
    (x : ι) (hw : ∀ y, ∑ a, w a * rows a y = if y = x then 1 else 0) (θ : ι → ℝ) :
    θ x = ∑ a, (w a : ℝ) * dot (rows a) θ := by
  have hR : ∀ y, (∑ a, (w a : ℝ) * (rows a y : ℝ)) = if y = x then (1 : ℝ) else 0 := by
    intro y
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hw y)
    simp only [Rat.cast_sum, Rat.cast_mul] at h
    rw [h]
    split_ifs <;> simp
  calc θ x = ∑ y, (if y = x then (1 : ℝ) else 0) * θ y := by simp
    _ = ∑ y, (∑ a, (w a : ℝ) * (rows a y : ℝ)) * θ y := by simp_rw [hR]
    _ = ∑ a, (w a : ℝ) * dot (rows a) θ := by
        simp only [dot, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl (fun a _ => sum_congr rfl (fun y _ => ?_))
        ring

/-- Lemma 2. If the unit vector of `x` is a combination of rows, two points that agree on every
row with a nonzero weight agree on `x`. -/
theorem coord_fixed_of_combination [DecidableEq ι] {κ : Type*} [Fintype κ] (rows : κ → ι → ℚ)
    (w : κ → ℚ) (x : ι) (hw : ∀ y, ∑ a, w a * rows a y = if y = x then 1 else 0) (θ θ' : ι → ℝ)
    (hag : ∀ a, w a ≠ 0 → dot (rows a) θ = dot (rows a) θ') : θ x = θ' x := by
  rw [coord_eq_combination rows w x hw θ, coord_eq_combination rows w x hw θ']
  refine sum_congr rfl (fun a _ => ?_)
  by_cases h : w a = 0
  · simp [h]
  · rw [hag a h]

/-- Lemma 3. If `k` is orthogonal to every row except `j` and not to row `j`, the shifted point
agrees with `θ` on every other row and differs on row `j`. -/
theorem row_needed {κ : Type*} (rows : κ → ι → ℚ) (j : κ) (k : ι → ℚ)
    (horth : ∀ a, a ≠ j → qdot (rows a) k = 0) (hj : qdot (rows j) k ≠ 0) (θ : ι → ℝ) :
    (∀ a, a ≠ j → dot (rows a) (θ + toReal k) = dot (rows a) θ) ∧
      dot (rows j) (θ + toReal k) ≠ dot (rows j) θ := by
  refine ⟨fun a ha => dot_add_of_qdot_zero _ _ (horth a ha) θ, ?_⟩
  rw [dot_add, dot_toReal]
  intro h
  have : ((qdot (rows j) k : ℚ) : ℝ) = 0 := by linarith
  exact hj (by exact_mod_cast this)

/-- The value of a row at a rational combination of rational vectors. -/
theorem dot_lincomb {κ : Type*} [Fintype κ] (r : ι → ℚ) (c : κ → ℝ) (u : κ → ι → ℚ) :
    dot r (fun y => ∑ j, c j * (u j y : ℝ)) = ∑ j, c j * (qdot r (u j) : ℝ) := by
  simp only [dot, qdot, Rat.cast_sum, Rat.cast_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun y _ => ?_))
  ring

/-- Lemma 4 (non-vacuity). If dual vectors exist for the anchors on file and the constraints
(each dual vector meets its own row with 1 and every other row with 0), then for EVERY observed
value `v` and every bound `b` some point fits: the predicate "fits all observed data" is never
empty, so a statement about every fitting point is not empty either. -/
theorem exists_fit {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (row : κ → ι → ℚ) (onFile : κ → Bool) (conRow : μ → ι → ℚ) (U : κ → ι → ℚ) (W : μ → ι → ℚ)
    (h1 : ∀ o, onFile o = true → ∀ o', qdot (row o) (U o') = if o' = o then 1 else 0)
    (h2 : ∀ o, onFile o = true → ∀ c, qdot (row o) (W c) = 0)
    (h3 : ∀ c o', qdot (conRow c) (U o') = 0)
    (h4 : ∀ c c', qdot (conRow c) (W c') = if c' = c then 1 else 0)
    (v : κ → ℝ) (b : μ → ℝ) :
    ∃ θ : ι → ℝ, (∀ o, onFile o = true → dot (row o) θ = v o) ∧ (∀ c, dot (conRow c) θ ≤ b c) := by
  refine ⟨(fun y => ∑ o', v o' * (U o' y : ℝ)) + (fun y => ∑ c', b c' * (W c' y : ℝ)), ?_, ?_⟩
  · intro o ho
    rw [dot_add, dot_lincomb, dot_lincomb]
    simp only [h1 o ho, h2 o ho]
    simp [apply_ite (fun q : ℚ => (q : ℝ))]
  · intro c
    rw [dot_add, dot_lincomb, dot_lincomb]
    simp only [h3 c, h4 c]
    simp [apply_ite (fun q : ℚ => (q : ℝ))]

end Pilot.Lin

/-! Every theorem rests on the standard foundations only. -/
#print axioms Pilot.Lin.exists_fit
#print axioms Pilot.Lin.dot_add_of_qdot_zero
#print axioms Pilot.Lin.add_toReal_ne
#print axioms Pilot.Lin.coord_fixed_of_combination
#print axioms Pilot.Lin.row_needed
