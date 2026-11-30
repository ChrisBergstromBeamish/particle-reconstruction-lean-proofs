import Mathlib

/-!
# Patterns.Analysis.IVP (agent B, LEAN-2B)

Existence and uniqueness for the two initial-value problems of the package, and their exact
energy identities on the stated intervals.

Contract claims (LEAN-1, B5): `G.STROKE` (G396-400: the IVP on `[0, 1]`, initial energy `5/8`,
the work identity `E′ = z²/4`) and `E.PULSE` (E535-682: "Prove existence and uniqueness by the
Lipschitz ODE, and the exact endpoint work equality by the power identity").  D2 signatures
`gc_stroke_exists`, `ec_pulse_exists`, and the work-equality part of `ec_pulse_endpoint`
(D2: "For the stroke and pulse also prove existence of the IVP solution from the specified
coefficients.  Uniqueness plus a validated enclosure then applies to every solution").  The
printed endpoint digits are not proved here; their exact goals are `tidal_stroke_goal` and
`ec_pulse_endpoint_goal` in `Targets.lean`.

Physical premises (labels of contract B2).  The stroke equation `z″ + (5/4 + s/2) z = 0` is the
GP2-GP6 receiver (UNTRACED) at the stated constants; the pulse system is EQP1-EQP6 (UNTRACED)
with the physical canonical evolution (IMPORT), at `g = 1/4`, `C_o = √3/2`, `λ = sin²t`, entered
as the explicit differential equations `z′ = p`, `p′ = −z − B sin²t cos z`, `W′ = B sin 2t sin z`,
`B = g C_o`.  The existence argument itself is mathematics only: Picard–Lindelöf steps of one
fixed length, glued along the interval; uniqueness is mathlib's Gronwall uniqueness theorem.
-/

namespace Patterns.Analysis.IVP

open Set Metric Filter Topology
open scoped NNReal Real

/-- Closes the goals left by `convert … using 1` on derivative statements. -/
macro "close_convert" : tactic => `(tactic| (all_goals (try (funext _)); all_goals (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Pi.div_apply, Function.comp, id]); all_goals (try field_simp); all_goals (try ring_nf)))

/-! ## General: global existence on a compact interval and uniqueness -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One Picard–Lindelöf step of the fixed length `1/(3K)` from an arbitrary initial point, for a
field that is `K`-Lipschitz in the state at every time, continuous in time, with `‖f t 0‖ ≤ C`. -/
theorem step_exists {f : ℝ → E → E} {K : ℝ≥0} {C : ℝ} (hK : 0 < K)
    (hlip : ∀ t, LipschitzWith K (f t)) (hcont : ∀ x, Continuous fun t => f t x)
    (hC : ∀ t, ‖f t 0‖ ≤ C) (c : ℝ) (x₀ : E) :
    ∃ β : ℝ → E, β c = x₀ ∧ ∀ t ∈ Icc c (c + 1 / (3 * (K:ℝ))),
      HasDerivWithinAt β (f t (β t)) (Icc c (c + 1 / (3 * (K:ℝ)))) t := by
  have hK' : (0:ℝ) < K := hK
  have hKne : (K:ℝ) ≠ 0 := hK'.ne'
  have hh : (0:ℝ) < 1 / (3 * (K:ℝ)) := by positivity
  set ρ : ℝ := ‖x₀‖ + max C 0 / K + 1 with hρ
  have hm : 0 ≤ max C 0 / K := by positivity
  have hρpos : 0 < ρ := by positivity
  have hx0ρ : ‖x₀‖ ≤ ρ := by have := norm_nonneg x₀; linarith
  have hCρ : C ≤ K * ρ := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : (K:ℝ) * (max C 0 / K) = max C 0 := by field_simp
    have h3 : (K:ℝ) * (max C 0 / K) ≤ K * ρ := by
      apply mul_le_mul_of_nonneg_left _ hK'.le
      have := norm_nonneg x₀
      linarith
    linarith
  have hPL : IsPicardLindelof f (tmin := c) (tmax := c + 1 / (3 * (K:ℝ)))
      ⟨c, left_mem_Icc.2 (by linarith)⟩ x₀ ⟨ρ, hρpos.le⟩ 0 ⟨3 * K * ρ, by positivity⟩ K := by
    refine ⟨fun t _ => (hlip t).lipschitzOnWith, fun x _ => (hcont x).continuousOn, ?_, ?_⟩
    · intro t _ x hx
      have hx' : ‖x - x₀‖ ≤ ρ := by
        rw [← dist_eq_norm]; exact hx
      have hlx := (hlip t).dist_le_mul x 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlx
      have hnx : ‖x‖ ≤ ‖x₀‖ + ρ := by
        have := norm_sub_norm_le x x₀
        linarith
      have hft := norm_sub_norm_le (f t x) (f t 0)
      have hKx : (K:ℝ) * ‖x‖ ≤ K * (‖x₀‖ + ρ) := mul_le_mul_of_nonneg_left hnx hK'.le
      have hKx0 : (K:ℝ) * ‖x₀‖ ≤ K * ρ := mul_le_mul_of_nonneg_left hx0ρ hK'.le
      have := hC t
      show ‖f t x‖ ≤ 3 * K * ρ
      linarith
    · show 3 * (K:ℝ) * ρ * max (c + 1 / (3 * (K:ℝ)) - c) (c - c) ≤ ρ - 0
      rw [show c + 1 / (3 * (K:ℝ)) - c = 1 / (3 * K) by ring, sub_self, max_eq_left hh.le,
        sub_zero]
      apply le_of_eq
      field_simp
  obtain ⟨β, hβ0, hβ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨β, hβ0, hβ⟩

omit [CompleteSpace E] in
/-- Two solutions on adjacent closed intervals that agree at the common end glue to a solution. -/
theorem glue_solutions {g : ℝ → E → E} {α β : ℝ → E} {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hα : ∀ t ∈ Icc a c, HasDerivWithinAt α (g t (α t)) (Icc a c) t)
    (hβ : ∀ t ∈ Icc c d, HasDerivWithinAt β (g t (β t)) (Icc c d) t) (hαβ : α c = β c) :
    ∀ t ∈ Icc a d, HasDerivWithinAt (fun s => if s ≤ c then α s else β s)
      (g t (if t ≤ c then α t else β t)) (Icc a d) t := by
  intro t _
  have hγα : ∀ s ∈ Icc a c, (if s ≤ c then α s else β s) = α s := fun s hs => by simp [hs.2]
  have hγβ : ∀ s ∈ Icc c d, (if s ≤ c then α s else β s) = β s := by
    intro s hs
    by_cases h : s ≤ c
    · have hsc : s = c := le_antisymm h hs.1
      subst hsc
      simp [hαβ]
    · simp [h]
  have h1 : HasDerivWithinAt (fun s => if s ≤ c then α s else β s)
      (g t (if t ≤ c then α t else β t)) (Icc a c) t := by
    by_cases htc : t ∈ Icc a c
    · rw [hγα t htc]; exact (hα t htc).congr_of_mem hγα htc
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Icc])
  have h2 : HasDerivWithinAt (fun s => if s ≤ c then α s else β s)
      (g t (if t ≤ c then α t else β t)) (Icc c d) t := by
    by_cases htc : t ∈ Icc c d
    · rw [hγβ t htc]; exact (hβ t htc).congr_of_mem hγβ htc
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Icc])
  rw [← Icc_union_Icc_eq_Icc hac hcd]
  exact h1.union h2

/-- `n + 1` glued steps. -/
theorem exists_solution_steps {f : ℝ → E → E} {K : ℝ≥0} {C : ℝ} (hK : 0 < K)
    (hlip : ∀ t, LipschitzWith K (f t)) (hcont : ∀ x, Continuous fun t => f t x)
    (hC : ∀ t, ‖f t 0‖ ≤ C) (a : ℝ) (n : ℕ) (x₀ : E) :
    ∃ α : ℝ → E, α a = x₀ ∧ ∀ t ∈ Icc a (a + ((n:ℝ) + 1) * (1 / (3 * (K:ℝ)))),
      HasDerivWithinAt α (f t (α t)) (Icc a (a + ((n:ℝ) + 1) * (1 / (3 * (K:ℝ))))) t := by
  have hh : (0:ℝ) < 1 / (3 * (K:ℝ)) := by have : (0:ℝ) < K := hK; positivity
  induction n with
  | zero =>
    obtain ⟨β, hβ0, hβ⟩ := step_exists hK hlip hcont hC a x₀
    refine ⟨β, hβ0, ?_⟩
    simpa using hβ
  | succ n ih =>
    obtain ⟨α, hα0, hα⟩ := ih
    have hac : a ≤ a + ((n:ℝ) + 1) * (1 / (3 * (K:ℝ))) := by
      have : (0:ℝ) ≤ ((n:ℝ) + 1) * (1 / (3 * (K:ℝ))) := by positivity
      linarith
    set c := a + ((n:ℝ) + 1) * (1 / (3 * (K:ℝ))) with hc
    obtain ⟨β, hβ0, hβ⟩ := step_exists hK hlip hcont hC c (α c)
    refine ⟨fun s => if s ≤ c then α s else β s, ?_, ?_⟩
    · simp [hac, hα0]
    · have hcd : c ≤ c + 1 / (3 * (K:ℝ)) := by linarith
      have hend : a + (((n + 1 : ℕ) : ℝ) + 1) * (1 / (3 * (K:ℝ))) = c + 1 / (3 * (K:ℝ)) := by
        rw [hc]; push_cast; ring
      rw [hend]
      exact glue_solutions hac hcd hα hβ hβ0.symm

/-- Global existence on any compact interval `[a, b]` for a globally Lipschitz field. -/
theorem exists_solution_Icc {f : ℝ → E → E} {K : ℝ≥0} {C : ℝ} (hK : 0 < K)
    (hlip : ∀ t, LipschitzWith K (f t)) (hcont : ∀ x, Continuous fun t => f t x)
    (hC : ∀ t, ‖f t 0‖ ≤ C) (a b : ℝ) (x₀ : E) :
    ∃ α : ℝ → E, α a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t := by
  have hh : (0:ℝ) < 1 / (3 * (K:ℝ)) := by have : (0:ℝ) < K := hK; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (1 / (3 * (K:ℝ))))
  obtain ⟨α, hα0, hα⟩ := exists_solution_steps hK hlip hcont hC a n x₀
  have hsub : Icc a b ⊆ Icc a (a + ((n:ℝ) + 1) * (1 / (3 * (K:ℝ)))) := by
    apply Icc_subset_Icc le_rfl
    have := (div_lt_iff₀ hh).1 hn
    nlinarith
  exact ⟨α, hα0, fun t ht => (hα t (hsub ht)).mono hsub⟩

omit [CompleteSpace E] in
/-- Uniqueness on `[a, b]` (mathlib's Gronwall uniqueness theorem). -/
theorem solution_unique {f : ℝ → E → E} {K : ℝ≥0} (hlip : ∀ t, LipschitzWith K (f t))
    {α β : ℝ → E} {a b : ℝ}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f t (β t)) (Icc a b) t) (h0 : α a = β a) :
    EqOn α β (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := K)
    (fun t _ => (hlip t).lipschitzOnWith)
    (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _) h0

end General

lemma hasDerivWithinAt_fst' {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ → F × G} {v : F × G} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt α v s t) : HasDerivWithinAt (fun r => (α r).1) v.1 s t := by
  have := (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivWithinAt t h
  exact this

lemma hasDerivWithinAt_snd' {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ → F × G} {v : F × G} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt α v s t) : HasDerivWithinAt (fun r => (α r).2) v.2 s t := by
  have := (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivWithinAt t h
  exact this

/-! ## G.STROKE (G396-400) -/

/-- The stroke field `(z, p) ↦ (p, −(5/4 + s/2) z)`, with the coefficient held at its end values
outside `[0, 1]`; only `[0, 1]` is used. -/
noncomputable def strokeField (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, -(5 / 4 + max 0 (min s 1) / 2) * x.1)

lemma strokeField_lipschitz (s : ℝ) : LipschitzWith 2 (strokeField s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hm0 : 0 ≤ max 0 (min s 1) := le_max_left _ _
  have hm1 : max 0 (min s 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have hz : |x.1 - y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hp : |x.2 - y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
  have hc : |-(5 / 4 + max 0 (min s 1) / 2)| ≤ 2 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  set D := dist x y with hD
  have hD0 : 0 ≤ D := dist_nonneg
  simp only [Prod.dist_eq, Real.dist_eq, strokeField]
  push_cast
  refine max_le (by linarith) ?_
  rw [show -(5 / 4 + max 0 (min s 1) / 2) * x.1 - -(5 / 4 + max 0 (min s 1) / 2) * y.1 =
      -(5 / 4 + max 0 (min s 1) / 2) * (x.1 - y.1) by ring, abs_mul]
  exact mul_le_mul hc hz (abs_nonneg _) (by norm_num)

lemma strokeField_cont (x : ℝ × ℝ) : Continuous fun s => strokeField s x := by
  unfold strokeField
  fun_prop

lemma strokeField_zero (s : ℝ) : ‖strokeField s 0‖ ≤ 0 := by
  simp [strokeField]

lemma clamp_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : max 0 (min s 1) = s := by
  rw [min_eq_left hs.2, max_eq_right hs.1]

/-- A solution of the stroke IVP `z″ + (5/4 + s/2) z = 0`, `z(0) = 1`, `z′(0) = 0` on `[0, 1]`. -/
structure StrokeSolution where
  z : ℝ → ℝ
  p : ℝ → ℝ
  z0 : z 0 = 1
  p0 : p 0 = 0
  dz : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (p s) (Icc 0 1) s
  dp : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt p (-(5 / 4 + s / 2) * z s) (Icc 0 1) s

/-- D2 `gc_stroke_exists`: the stroke IVP has a solution on `[0, 1]`. -/
theorem gc_stroke_exists : Nonempty StrokeSolution := by
  obtain ⟨α, hα0, hα⟩ := exists_solution_Icc (f := strokeField) (K := 2) (C := 0) (by norm_num)
    strokeField_lipschitz strokeField_cont strokeField_zero 0 1 (1, 0)
  refine ⟨⟨fun s => (α s).1, fun s => (α s).2, by simp [hα0], by simp [hα0],
    fun s hs => ?_, fun s hs => ?_⟩⟩
  · exact hasDerivWithinAt_fst' (hα s hs)
  · have h := hasDerivWithinAt_snd' (hα s hs)
    simp only [strokeField, clamp_eq hs] at h
    exact h

/-- Uniqueness: any two solutions of the stroke IVP agree on `[0, 1]`. -/
theorem gc_stroke_unique (u v : StrokeSolution) :
    ∀ s ∈ Icc (0:ℝ) 1, u.z s = v.z s ∧ u.p s = v.p s := by
  have key : ∀ w : StrokeSolution, ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun r => (w.z r, w.p r))
      (strokeField s (w.z s, w.p s)) (Icc 0 1) s := by
    intro w s hs
    have := (w.dz s hs).prodMk (w.dp s hs)
    simp only [strokeField, clamp_eq hs]
    exact this
  have h := solution_unique strokeField_lipschitz (key u) (key v)
    (by simp [u.z0, u.p0, v.z0, v.p0])
  intro s hs
  have := h hs
  simp only [Prod.mk.injEq] at this
  exact this

/-- The stroke wave energy `E(s) = (p² + (5/4 + s/2) z²)/2`. -/
noncomputable def StrokeSolution.energy (u : StrokeSolution) (s : ℝ) : ℝ :=
  (u.p s ^ 2 + (5 / 4 + s / 2) * u.z s ^ 2) / 2

/-- G396-400: along every solution, `E′(s) = z²/4` on `[0, 1]` (the actuator work through the
frozen tide), and `E(0) = 5/8`. -/
theorem stroke_energy (u : StrokeSolution) :
    (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt u.energy (u.z s ^ 2 / 4) (Icc 0 1) s) ∧
      u.energy 0 = 5 / 8 := by
  refine ⟨fun s hs => ?_, ?_⟩
  · have h1 := (u.dp s hs).pow 2
    have h2 := (((hasDerivWithinAt_id s (Icc (0:ℝ) 1)).div_const 2).const_add (5 / 4)).mul
      ((u.dz s hs).pow 2)
    have := (h1.add h2).div_const 2
    unfold StrokeSolution.energy
    convert this using 1
    close_convert
  · norm_num [StrokeSolution.energy, u.z0, u.p0]

/-! ## E.PULSE (E535-682) -/

/-- The EQP6 pulse field, state `(z, (p, W))`. -/
noncomputable def pulseField (B t : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.2.1, -x.1 - B * Real.sin t ^ 2 * Real.cos x.1, B * Real.sin (2 * t) * Real.sin x.1)

lemma pulseField_lipschitz {B : ℝ} (hB : |B| ≤ 1) (t : ℝ) : LipschitzWith 2 (pulseField B t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hz : |x.1 - y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hp : |x.2.1 - y.2.1| ≤ dist x y := by
    rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hs2 : |Real.sin t ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
  have hs : |Real.sin (2 * t)| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos x.1 - Real.cos y.1| ≤ dist x y := (Real.abs_cos_sub_cos_le _ _).trans hz
  have hsn : |Real.sin x.1 - Real.sin y.1| ≤ dist x y := (Real.abs_sin_sub_sin_le _ _).trans hz
  have hB2 : |B| * |Real.sin t ^ 2| ≤ 1 :=
    (mul_le_mul hB hs2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hB3 : |B| * |Real.sin (2 * t)| ≤ 1 :=
    (mul_le_mul hB hs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  set D := dist x y with hD
  have hD0 : 0 ≤ D := dist_nonneg
  simp only [Prod.dist_eq, Real.dist_eq, pulseField]
  push_cast
  refine max_le (by linarith) (max_le ?_ ?_)
  · rw [show -x.1 - B * Real.sin t ^ 2 * Real.cos x.1 - (-y.1 - B * Real.sin t ^ 2 * Real.cos y.1) =
        -(x.1 - y.1) + -(B * Real.sin t ^ 2 * (Real.cos x.1 - Real.cos y.1)) by ring]
    calc _ ≤ |-(x.1 - y.1)| + |-(B * Real.sin t ^ 2 * (Real.cos x.1 - Real.cos y.1))| :=
          abs_add_le _ _
      _ = |x.1 - y.1| + |B| * |Real.sin t ^ 2| * |Real.cos x.1 - Real.cos y.1| := by
          rw [abs_neg, abs_neg, abs_mul, abs_mul]
      _ ≤ D + 1 * D := add_le_add hz (mul_le_mul hB2 hc (abs_nonneg _) zero_le_one)
      _ = 2 * D := by ring
  · rw [show B * Real.sin (2 * t) * Real.sin x.1 - B * Real.sin (2 * t) * Real.sin y.1 =
        B * Real.sin (2 * t) * (Real.sin x.1 - Real.sin y.1) by ring, abs_mul, abs_mul]
    calc |B| * |Real.sin (2 * t)| * |Real.sin x.1 - Real.sin y.1| ≤ 1 * D :=
          mul_le_mul hB3 hsn (abs_nonneg _) zero_le_one
      _ ≤ 2 * D := by linarith

lemma pulseField_cont (B : ℝ) (x : ℝ × ℝ × ℝ) : Continuous fun t => pulseField B t x := by
  unfold pulseField
  fun_prop

lemma pulseField_zero {B : ℝ} (hB : |B| ≤ 1) (t : ℝ) : ‖pulseField B t 0‖ ≤ 1 := by
  have hb : |B * Real.sin t ^ 2| ≤ 1 := by
    have hs2 : |Real.sin t ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
    rw [abs_mul]
    exact (mul_le_mul hB hs2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have e : pulseField B t 0 = (0, (-(B * Real.sin t ^ 2), 0)) := by
    ext <;> simp [pulseField]
  rw [e, Prod.norm_mk, Prod.norm_mk, norm_zero, norm_neg, Real.norm_eq_abs]
  exact max_le zero_le_one (max_le hb zero_le_one)

/-- The EQP6 settings `g = 1/4`, `C_o = √3/2`; `B = g C_o`. -/
noncomputable def pulseB : ℝ := 1 / 4 * (Real.sqrt 3 / 2)

lemma pulseB_abs : |pulseB| ≤ 1 := by
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [pulseB, abs_of_nonneg (by positivity)]
  linarith

/-- A solution of the EQP6 pulse IVP on `[0, π]`: `z′ = p`, `p′ = −z − B sin²t cos z`,
`W′ = B sin 2t sin z` (`W` the controller work), all starting at zero. -/
structure PulseSolution where
  z : ℝ → ℝ
  p : ℝ → ℝ
  W : ℝ → ℝ
  z0 : z 0 = 0
  p0 : p 0 = 0
  W0 : W 0 = 0
  dz : ∀ t ∈ Icc 0 π, HasDerivWithinAt z (p t) (Icc 0 π) t
  dp : ∀ t ∈ Icc 0 π,
    HasDerivWithinAt p (-z t - pulseB * Real.sin t ^ 2 * Real.cos (z t)) (Icc 0 π) t
  dW : ∀ t ∈ Icc 0 π, HasDerivWithinAt W (pulseB * Real.sin (2 * t) * Real.sin (z t)) (Icc 0 π) t

/-- D2 `ec_pulse_exists`: the EQP6 pulse IVP has a solution on `[0, π]`. -/
theorem ec_pulse_exists : Nonempty PulseSolution := by
  obtain ⟨α, hα0, hα⟩ := exists_solution_Icc (f := pulseField pulseB) (K := 2) (C := 1)
    (by norm_num) (pulseField_lipschitz pulseB_abs) (pulseField_cont pulseB)
    (pulseField_zero pulseB_abs) 0 π 0
  refine ⟨⟨fun t => (α t).1, fun t => (α t).2.1, fun t => (α t).2.2, by simp [hα0],
    by simp [hα0], by simp [hα0], fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · exact hasDerivWithinAt_fst' (hα t ht)
  · exact hasDerivWithinAt_fst' (hasDerivWithinAt_snd' (hα t ht))
  · exact hasDerivWithinAt_snd' (hasDerivWithinAt_snd' (hα t ht))

/-- Uniqueness: any two solutions of the pulse IVP agree on `[0, π]`. -/
theorem ec_pulse_unique (u v : PulseSolution) :
    ∀ t ∈ Icc 0 π, u.z t = v.z t ∧ u.p t = v.p t ∧ u.W t = v.W t := by
  have key : ∀ w : PulseSolution, ∀ t ∈ Icc 0 π, HasDerivWithinAt (fun r => (w.z r, w.p r, w.W r))
      (pulseField pulseB t (w.z t, w.p t, w.W t)) (Icc 0 π) t :=
    fun w t ht => (w.dz t ht).prodMk ((w.dp t ht).prodMk (w.dW t ht))
  have h := solution_unique (pulseField_lipschitz pulseB_abs) (key u) (key v)
    (by simp [u.z0, u.p0, u.W0, v.z0, v.p0, v.W0])
  intro t ht
  have := h ht
  simp only [Prod.mk.injEq] at this
  exact this

/-- E533, E637-663; the work part of D2 `ec_pulse_endpoint`: for every solution, the receiver
energy gained over the pulse equals the controller work exactly, `H_E(π) − H_E(0) = W(π)`. -/
theorem ec_pulse_work (u : PulseSolution) :
    (u.p π ^ 2 + u.z π ^ 2) / 2 - (u.p 0 ^ 2 + u.z 0 ^ 2) / 2 = u.W π := by
  have hd : ∀ t ∈ Icc 0 π, HasDerivWithinAt (fun t => (u.p t ^ 2 + u.z t ^ 2) / 2 +
      pulseB * Real.sin t ^ 2 * Real.sin (u.z t) - u.W t) 0 (Icc 0 π) t := by
    intro t ht
    have h1 := (((u.dp t ht).pow 2).add ((u.dz t ht).pow 2)).div_const 2
    have h2 := (((Real.hasDerivAt_sin t).hasDerivWithinAt.pow 2).const_mul pulseB).mul
      ((u.dz t ht).sin)
    have := (h1.add h2).sub (u.dW t ht)
    rw [Real.sin_two_mul] at this
    convert this using 1
    close_convert
  have hconst : (fun t => (u.p t ^ 2 + u.z t ^ 2) / 2 +
      pulseB * Real.sin t ^ 2 * Real.sin (u.z t) - u.W t) π =
      (fun t => (u.p t ^ 2 + u.z t ^ 2) / 2 +
      pulseB * Real.sin t ^ 2 * Real.sin (u.z t) - u.W t) 0 :=
    constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) π ⟨Real.pi_pos.le, le_rfl⟩
  simp only [Real.sin_pi, Real.sin_zero, u.W0] at hconst
  linarith

end Patterns.Analysis.IVP

#print axioms Patterns.Analysis.IVP.step_exists
#print axioms Patterns.Analysis.IVP.glue_solutions
#print axioms Patterns.Analysis.IVP.exists_solution_steps
#print axioms Patterns.Analysis.IVP.exists_solution_Icc
#print axioms Patterns.Analysis.IVP.solution_unique
#print axioms Patterns.Analysis.IVP.gc_stroke_exists
#print axioms Patterns.Analysis.IVP.gc_stroke_unique
#print axioms Patterns.Analysis.IVP.stroke_energy
#print axioms Patterns.Analysis.IVP.ec_pulse_exists
#print axioms Patterns.Analysis.IVP.ec_pulse_unique
#print axioms Patterns.Analysis.IVP.ec_pulse_work
