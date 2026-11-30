import Pilot.R.Leaves

/-!
# Pilot.R.Charge: the whole electric wave beside the receiver (track R, decomposition pilot, 29 November 2026)

Faithful statements and closures for `E.VAR.phase` (E328), `E.VAR.power` (E328-334) and `T.EXTRA.284-287`
(T284-287). The audit found these proved for one electric mode and one receiver mode. Here the electric wave has
**every** mode `n ∈ ℕ` (canonical `(X_n, P_n) ∈ ℝ²×ℝ²`, frequency `ω_{Q,n}`) and the receiver field has every
harmonic `j ∈ ℕ` (canonical `(x_j, p_j)`), the driven one `j₀` being the projected coordinate `z = x_{j₀}` on `h_r`.
The evolution is the physical canonical evolution of `H = H_Q + H_E + U` (**IMPORT**, E763), `U = Ω(t, z)J_Q` with
EQP4's `Ω = gκ_Qq_sλ(t)C sin(ηz)` (**UNTRACED**), `J_Q = Σ_nJ_n`: its Hamilton equations are written out in the leaf
`H_canonical_EQP4`. The charge is P5's `q = κ_QJ_Q` (**UNTRACED**).
-/

open Real

namespace Pilot.R.Chg

/-- `J_n = det(X_n, P_n)`. -/
def Jn (X₁ X₂ P₁ P₂ : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := X₁ n t * P₂ n t - X₂ n t * P₁ n t

/-- `J_Q = Σ_n J_n` (over all modes). -/
noncomputable def JQ (X₁ X₂ P₁ P₂ : ℕ → ℝ → ℝ) (t : ℝ) : ℝ := ∑' n, Jn X₁ X₂ P₁ P₂ n t

/-- EQP4's phase rate `Ω = gκ_Qq_sλC sin(ηz)`. -/
noncomputable def Om (g κQ qs C η : ℝ) (lam z : ℝ → ℝ) (t : ℝ) : ℝ := g * κQ * qs * lam t * C * Real.sin (η * z t)

/-- `H_{Q,n} = |P_n|²/(2μ) + μω_n²|X_n|²/2`. -/
noncomputable def HQn (μ : ℝ) (ωQ : ℕ → ℝ) (X₁ X₂ P₁ P₂ : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (P₁ n t ^ 2 + P₂ n t ^ 2) / (2 * μ) + μ * ωQ n ^ 2 * (X₁ n t ^ 2 + X₂ n t ^ 2) / 2

/-- `H_{E,j} = p_j²/(2κ) + κω_j²x_j²/2`. -/
noncomputable def HEj (κ : ℝ) (ωE : ℕ → ℝ) (x p : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  p j t ^ 2 / (2 * κ) + κ * ωE j ^ 2 * x j t ^ 2 / 2

end Pilot.R.Chg

open Pilot.R.Chg

/-- **H · the physical canonical evolution with EQP4** (register B2, row `E0, Ecan, Edrive`: "Physical canonical
evolution L3-USED IMPORT"; "EQP4 specifies `U`", UNTRACED; E318-334, E763). Labels **IMPORT** (the evolution) and
**UNTRACED** (EQP4). Hamilton's equations of `H = Σ_nH_{Q,n} + Σ_jH_{E,j} + Ω(t, x_{j₀})J_Q`, with
`∂J_Q/∂P_{n,1} = −X_{n,2}`, `∂J_Q/∂P_{n,2} = X_{n,1}`, `∂J_Q/∂X_{n,1} = P_{n,2}`, `∂J_Q/∂X_{n,2} = −P_{n,1}` and
`∂U/∂z = gκ_Qq_sλCη cos(ηz) J_Q`, written out. -/
def Pilot.Leaf.H_canonical_EQP4 (μ κ g κQ qs C η : ℝ) (ωQ ωE : ℕ → ℝ) (j₀ : ℕ) (lam : ℝ → ℝ)
    (X₁ X₂ P₁ P₂ x p : ℕ → ℝ → ℝ) : Prop :=
  ∀ t,
    (∀ n, HasDerivAt (X₁ n) (P₁ n t / μ - Om g κQ qs C η lam (x j₀) t * X₂ n t) t ∧
      HasDerivAt (X₂ n) (P₂ n t / μ + Om g κQ qs C η lam (x j₀) t * X₁ n t) t ∧
      HasDerivAt (P₁ n) (-μ * ωQ n ^ 2 * X₁ n t - Om g κQ qs C η lam (x j₀) t * P₂ n t) t ∧
      HasDerivAt (P₂ n) (-μ * ωQ n ^ 2 * X₂ n t + Om g κQ qs C η lam (x j₀) t * P₁ n t) t) ∧
    (∀ j, HasDerivAt (x j) (p j t / κ) t ∧
      HasDerivAt (p j) (-κ * ωE j ^ 2 * x j t -
        (if j = j₀ then g * κQ * qs * lam t * C * η * Real.cos (η * x j₀ t) * JQ X₁ X₂ P₁ P₂ t else 0)) t)

namespace Pilot.R.Chg

lemma Jn_deriv {μ κ g κQ qs C η : ℝ} {ωQ ωE : ℕ → ℝ} {j₀ : ℕ} {lam : ℝ → ℝ} {X₁ X₂ P₁ P₂ x p : ℕ → ℝ → ℝ}
    (h : Pilot.Leaf.H_canonical_EQP4 μ κ g κQ qs C η ωQ ωE j₀ lam X₁ X₂ P₁ P₂ x p) (hμ : μ ≠ 0) (n : ℕ)
    (t : ℝ) : HasDerivAt (Jn X₁ X₂ P₁ P₂ n) 0 t := by
  obtain ⟨a, b, c, d⟩ := (h t).1 n
  have := (a.mul d).sub (b.mul c)
  unfold Jn
  convert this using 1
  ring

lemma Jn_const {μ κ g κQ qs C η : ℝ} {ωQ ωE : ℕ → ℝ} {j₀ : ℕ} {lam : ℝ → ℝ} {X₁ X₂ P₁ P₂ x p : ℕ → ℝ → ℝ}
    (h : Pilot.Leaf.H_canonical_EQP4 μ κ g κQ qs C η ωQ ωE j₀ lam X₁ X₂ P₁ P₂ x p) (hμ : μ ≠ 0) (n : ℕ)
    (t : ℝ) : Jn X₁ X₂ P₁ P₂ n t = Jn X₁ X₂ P₁ P₂ n 0 :=
  is_const_of_deriv_eq_zero (fun s => (Jn_deriv h hμ n s).differentiableAt)
    (fun s => (Jn_deriv h hμ n s).deriv) t 0

lemma HQn_deriv {μ κ g κQ qs C η : ℝ} {ωQ ωE : ℕ → ℝ} {j₀ : ℕ} {lam : ℝ → ℝ} {X₁ X₂ P₁ P₂ x p : ℕ → ℝ → ℝ}
    (h : Pilot.Leaf.H_canonical_EQP4 μ κ g κQ qs C η ωQ ωE j₀ lam X₁ X₂ P₁ P₂ x p) (hμ : μ ≠ 0) (n : ℕ)
    (t : ℝ) : HasDerivAt (HQn μ ωQ X₁ X₂ P₁ P₂ n) 0 t := by
  obtain ⟨a, b, c, d⟩ := (h t).1 n
  have := ((((c.pow 2).add (d.pow 2)).div_const (2 * μ)).add
    ((((a.pow 2).add (b.pow 2)).const_mul (μ * ωQ n ^ 2)).div_const 2))
  unfold HQn
  convert this using 1
  field_simp; ring

lemma HEj_free {μ κ g κQ qs C η : ℝ} {ωQ ωE : ℕ → ℝ} {j₀ : ℕ} {lam : ℝ → ℝ} {X₁ X₂ P₁ P₂ x p : ℕ → ℝ → ℝ}
    (h : Pilot.Leaf.H_canonical_EQP4 μ κ g κQ qs C η ωQ ωE j₀ lam X₁ X₂ P₁ P₂ x p) (hκ : κ ≠ 0) (j : ℕ)
    (t : ℝ) : HasDerivAt (HEj κ ωE x p j) ((-(if j = j₀ then g * κQ * qs * lam t * C * η *
        Real.cos (η * x j₀ t) * JQ X₁ X₂ P₁ P₂ t else 0)) * (p j t / κ)) t := by
  obtain ⟨a, b⟩ := (h t).2 j
  have := ((b.pow 2).div_const (2 * κ)).add (((a.pow 2).const_mul (κ * ωE j ^ 2)).div_const 2)
  unfold HEj
  convert this using 1
  field_simp; ring

end Pilot.R.Chg

/-- **Faithful statement of `E.VAR.phase`** (E328; alias E475). Source: "The orthogonal harmonics remain free.
Rotation of the electric wave by the extra phase `Φ` has `Φ̇ = ∂_{J_Q}U = Ω`. The rotation preserves `J_Q`." For the
whole electric wave beside the driven receiver, under the canonical evolution with EQP4 (`H_canonical_EQP4`):
`∂_{J_Q}U = Ω`; **every** modal determinant `J_n` is constant, hence `J_Q`; the receiver harmonics other than `j₀`
are free; every free electric motion rotated by a phase `Φ` with `Φ̇ = Ω` solves the coupled equations of the
modes; and a planar rotation preserves each `J_n`. Audit (LEAN-3, M): "One electric mode with dJ/dt = 0;
Phi' = dU/dJ_Q = Omega is not stated; every modal determinant under the coupling is not proved
(free_evolution_conserves is the free flow)." -/
def Pilot.Faithful.E_VAR_phase : Prop :=
  ∀ (μ κ g κQ qs C η : ℝ) (ωQ ωE : ℕ → ℝ) (j₀ : ℕ) (lam : ℝ → ℝ) (X₁ X₂ P₁ P₂ x p : ℕ → ℝ → ℝ),
    μ ≠ 0 → κ ≠ 0 → Pilot.Leaf.H_canonical_EQP4 μ κ g κQ qs C η ωQ ωE j₀ lam X₁ X₂ P₁ P₂ x p →
    (∀ t J, HasDerivAt (fun J => Om g κQ qs C η lam (x j₀) t * J) (Om g κQ qs C η lam (x j₀) t) J) ∧
    (∀ n t, HasDerivAt (Jn X₁ X₂ P₁ P₂ n) 0 t ∧ Jn X₁ X₂ P₁ P₂ n t = Jn X₁ X₂ P₁ P₂ n 0) ∧
    (∀ t, JQ X₁ X₂ P₁ P₂ t = JQ X₁ X₂ P₁ P₂ 0) ∧
    (∀ j t, j ≠ j₀ → HasDerivAt (p j) (-κ * ωE j ^ 2 * x j t) t) ∧
    -- rotation of a free electric motion by `Φ` with `Φ̇ = Ω`
    (∀ (Y₁ Y₂ Q₁ Q₂ : ℕ → ℝ → ℝ) (Φ : ℝ → ℝ),
      (∀ n t, HasDerivAt (Y₁ n) (Q₁ n t / μ) t ∧ HasDerivAt (Y₂ n) (Q₂ n t / μ) t ∧
        HasDerivAt (Q₁ n) (-μ * ωQ n ^ 2 * Y₁ n t) t ∧ HasDerivAt (Q₂ n) (-μ * ωQ n ^ 2 * Y₂ n t) t) →
      (∀ t, HasDerivAt Φ (Om g κQ qs C η lam (x j₀) t) t) →
      ∀ n t,
        HasDerivAt (fun s => Real.cos (Φ s) * Y₁ n s - Real.sin (Φ s) * Y₂ n s)
          ((Real.cos (Φ t) * Q₁ n t - Real.sin (Φ t) * Q₂ n t) / μ -
            Om g κQ qs C η lam (x j₀) t * (Real.sin (Φ t) * Y₁ n t + Real.cos (Φ t) * Y₂ n t)) t ∧
        HasDerivAt (fun s => Real.sin (Φ s) * Y₁ n s + Real.cos (Φ s) * Y₂ n s)
          ((Real.sin (Φ t) * Q₁ n t + Real.cos (Φ t) * Q₂ n t) / μ +
            Om g κQ qs C η lam (x j₀) t * (Real.cos (Φ t) * Y₁ n t - Real.sin (Φ t) * Y₂ n t)) t ∧
        HasDerivAt (fun s => Real.cos (Φ s) * Q₁ n s - Real.sin (Φ s) * Q₂ n s)
          (-μ * ωQ n ^ 2 * (Real.cos (Φ t) * Y₁ n t - Real.sin (Φ t) * Y₂ n t) -
            Om g κQ qs C η lam (x j₀) t * (Real.sin (Φ t) * Q₁ n t + Real.cos (Φ t) * Q₂ n t)) t ∧
        HasDerivAt (fun s => Real.sin (Φ s) * Q₁ n s + Real.cos (Φ s) * Q₂ n s)
          (-μ * ωQ n ^ 2 * (Real.sin (Φ t) * Y₁ n t + Real.cos (Φ t) * Y₂ n t) +
            Om g κQ qs C η lam (x j₀) t * (Real.cos (Φ t) * Q₁ n t - Real.sin (Φ t) * Q₂ n t)) t) ∧
    (∀ φ a₁ a₂ b₁ b₂ : ℝ, (Real.cos φ * a₁ - Real.sin φ * a₂) * (Real.sin φ * b₁ + Real.cos φ * b₂) -
      (Real.sin φ * a₁ + Real.cos φ * a₂) * (Real.cos φ * b₁ - Real.sin φ * b₂) = a₁ * b₂ - a₂ * b₁)

theorem Pilot.Closed.E_VAR_phase : Pilot.Faithful.E_VAR_phase := by
  intro μ κ g κQ qs C η ωQ ωE j₀ lam X₁ X₂ P₁ P₂ x p hμ hκ h
  refine ⟨fun t J => ?_, fun n t => ⟨Jn_deriv h hμ n t, Jn_const h hμ n t⟩, fun t => ?_,
    fun j t hj => ?_, fun Y₁ Y₂ Q₁ Q₂ Φ hY hΦ n t => ?_, fun φ a₁ a₂ b₁ b₂ => ?_⟩
  · simpa using (hasDerivAt_id' J).const_mul (Om g κQ qs C η lam (x j₀) t)
  · unfold JQ; exact tsum_congr fun n => Jn_const h hμ n t
  · have := ((h t).2 j).2
    rwa [if_neg hj, sub_zero] at this
  · obtain ⟨a, b, c, d⟩ := hY n t
    have hc := (hΦ t).cos
    have hs := (hΦ t).sin
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert (hc.mul a).sub (hs.mul b) using 1; ring
    · convert (hs.mul a).add (hc.mul b) using 1; ring
    · convert (hc.mul c).sub (hs.mul d) using 1; ring
    · convert (hs.mul c).add (hc.mul d) using 1; ring
  · have := Real.sin_sq_add_cos_sq φ
    linear_combination (a₁ * b₂ - a₂ * b₁) * this

/-- **Faithful statement of `E.VAR.power`** (E328-334; alias E475). Source: "At fixed `q_s, C`, the explicitly
time-dependent Hamiltonian therefore obeys `d/dt(H_Q + H_E + U) = gqq_sC sin(ηz)λ̇`, `Ḣ_E = F_zż`. The right side of
the first equation is controller power. The interaction is counted once." For the whole electric wave (all modes,
`H_Q = Σ_nH_{Q,n}` constant) and the whole receiver field (all harmonics, `H_E = Σ_jH_{E,j}` with finite energy),
under the canonical evolution with EQP4 and P5 (`q = κ_QJ_Q`): `Ḣ_E = F_zż` with `F_z = −∂_zU`, and
`d/dt(H_Q + H_E + U) = gqq_sC sin(ηz)λ̇`, the interaction `U = ΩJ_Q` entering once. Audit (LEAN-3, M): "Both power
identities are proved for one receiver mode plus one electric mode; the source states them for the field H_E and
the full electric wave; no theorem or goal composes them." -/
def Pilot.Faithful.E_VAR_power : Prop :=
  ∀ (μ κ g κQ qs C η : ℝ) (ωQ ωE : ℕ → ℝ) (j₀ : ℕ) (lam lam' : ℝ → ℝ) (X₁ X₂ P₁ P₂ x p : ℕ → ℝ → ℝ) (q : ℝ),
    μ ≠ 0 → κ ≠ 0 → Pilot.Leaf.H_canonical_EQP4 μ κ g κQ qs C η ωQ ωE j₀ lam X₁ X₂ P₁ P₂ x p →
    (∀ t, HasDerivAt lam (lam' t) t) → (∀ t, Summable fun j => HEj κ ωE x p j t) →
    Pilot.Leaf.H_P5 q κQ (JQ X₁ X₂ P₁ P₂ 0) →
    (∀ t, ∑' n, HQn μ ωQ X₁ X₂ P₁ P₂ n t = ∑' n, HQn μ ωQ X₁ X₂ P₁ P₂ n 0) ∧
    (∀ t, HasDerivAt (fun s => ∑' j, HEj κ ωE x p j s)
      ((-(g * κQ * qs * lam t * C * η * Real.cos (η * x j₀ t) * JQ X₁ X₂ P₁ P₂ t)) * (p j₀ t / κ)) t) ∧
    (∀ t, HasDerivAt (fun s => ∑' n, HQn μ ωQ X₁ X₂ P₁ P₂ n s + ∑' j, HEj κ ωE x p j s +
        Om g κQ qs C η lam (x j₀) s * JQ X₁ X₂ P₁ P₂ s)
      (g * q * qs * C * Real.sin (η * x j₀ t) * lam' t) t)

theorem Pilot.Closed.E_VAR_power : Pilot.Faithful.E_VAR_power := by
  intro μ κ g κQ qs C η ωQ ωE j₀ lam lam' X₁ X₂ P₁ P₂ x p q hμ hκ h hlam hsum hq
  -- each electric energy and each free receiver energy is constant
  have hQc : ∀ n t, HQn μ ωQ X₁ X₂ P₁ P₂ n t = HQn μ ωQ X₁ X₂ P₁ P₂ n 0 := fun n t =>
    is_const_of_deriv_eq_zero (fun s => (HQn_deriv h hμ n s).differentiableAt)
      (fun s => (HQn_deriv h hμ n s).deriv) t 0
  have hEc : ∀ j, j ≠ j₀ → ∀ t, HEj κ ωE x p j t = HEj κ ωE x p j 0 := by
    intro j hj t
    have hd : ∀ s, HasDerivAt (HEj κ ωE x p j) 0 s := fun s => by
      have := HEj_free h hκ j s; rwa [if_neg hj, neg_zero, zero_mul] at this
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hJc : ∀ t, JQ X₁ X₂ P₁ P₂ t = JQ X₁ X₂ P₁ P₂ 0 := fun t => tsum_congr fun n => Jn_const h hμ n t
  -- the receiver energy is the driven harmonic plus a constant
  have hsplit : ∀ s, ∑' j, HEj κ ωE x p j s =
      HEj κ ωE x p j₀ s + ∑' j, (if j = j₀ then 0 else HEj κ ωE x p j 0) := by
    intro s
    rw [(hsum s).tsum_eq_add_tsum_ite j₀]
    congr 1
    refine tsum_congr fun j => ?_
    split_ifs with hj
    · rfl
    · exact hEc j hj s
  have hHE : ∀ t, HasDerivAt (fun s => ∑' j, HEj κ ωE x p j s)
      ((-(g * κQ * qs * lam t * C * η * Real.cos (η * x j₀ t) * JQ X₁ X₂ P₁ P₂ t)) * (p j₀ t / κ)) t := by
    intro t
    have := (HEj_free h hκ j₀ t).add_const (∑' j, (if j = j₀ then 0 else HEj κ ωE x p j 0))
    rw [if_pos rfl] at this
    convert this using 1
    funext s; exact hsplit s
  refine ⟨fun t => tsum_congr fun n => hQc n t, hHE, fun t => ?_⟩
  have hU : HasDerivAt (fun s => Om g κQ qs C η lam (x j₀) s * JQ X₁ X₂ P₁ P₂ s)
      ((g * κQ * qs * lam' t * C * Real.sin (η * x j₀ t) +
        g * κQ * qs * lam t * C * (Real.cos (η * x j₀ t) * (η * (p j₀ t / κ)))) * JQ X₁ X₂ P₁ P₂ 0) t := by
    have hz := ((h t).2 j₀).1
    have hΩ := (((hlam t).const_mul (g * κQ * qs)).mul_const C).mul ((hz.const_mul η).sin)
    have := hΩ.mul_const (JQ X₁ X₂ P₁ P₂ 0)
    convert this using 1
    funext s; unfold Om; rw [hJc s]; simp only [Pi.mul_apply]
  have hQ : HasDerivAt (fun s => ∑' n, HQn μ ωQ X₁ X₂ P₁ P₂ n s) 0 t := by
    have : (fun s => ∑' n, HQn μ ωQ X₁ X₂ P₁ P₂ n s) = fun _ => ∑' n, HQn μ ωQ X₁ X₂ P₁ P₂ n 0 :=
      funext fun s => tsum_congr fun n => hQc n s
    rw [this]; exact hasDerivAt_const _ _
  have := (hQ.add (hHE t)).add hU
  convert this using 1
  unfold Pilot.Leaf.H_P5 at hq
  rw [hq, hJc t]
  ring

/-- **Faithful statement of `T.EXTRA.284-287`** (T284-T287). Source: "`U = KJ_Q sin(ηz)`, `F_z = −KJ_Qη cos(ηz)`,
`Φ̇ = ∂_{J_Q}U = K sin(ηz)`. A simultaneous planar rotation of the canonical displacement and momentum preserves
their determinant, so each `J̇_n = 0`. The wave acquires the phase `∫Φ̇dt`. The work on the receiver is
`Ḣ_E = F_zż`. Differentiation gives `d/dt(H_E + H_Q + U) = gqq_sC_oλ̇ sin(ηz)`." With `K = gκ_Qq_sλC_o`: the
conjunction of the two faithful statements above, which carry every electric mode and every receiver harmonic.
Audit (LEAN-3, M): "T284 claims each J_n conserved and the power identity for the electric wave; Lean proves them for
one electric mode only; no goal records the multi-mode case." -/
def Pilot.Faithful.T_EXTRA_284_287 : Prop := Pilot.Faithful.E_VAR_phase ∧ Pilot.Faithful.E_VAR_power

theorem Pilot.Closed.T_EXTRA_284_287 : Pilot.Faithful.T_EXTRA_284_287 :=
  ⟨Pilot.Closed.E_VAR_phase, Pilot.Closed.E_VAR_power⟩
