import Patterns.Analysis.Variation
import Patterns.Analysis.Spectra
import Pilot.R.Leaves

/-!
# Pilot.R.ModeEq: the receiver's coupled variation and its projection (track R, 29 November 2026)

Faithful statement and closure of `E.VAR.modeeq` (E323-327; alias E474). Source: "At fixed controls and canonical
electric data, the variation `δz = ⟨h_r, δw⟩` gives the force density along `h_r`. Projection onto its normalized
profile gives `F_z = −∂_zU = −Bη cos(ηz)`, `κ_E(z̈ + ω_n²z) = F_z`. The orthogonal harmonics remain free." The audit
found the mode equation taken as a hypothesis of `receiver_power` and the receiver Euler equation proved uncoupled.

Here the receiver wave is a `2π`-periodic field (agent B's `Field`, exact on the loop), the action is the receiver
Form of E274-280 (E0, EQP1, **UNTRACED**) less the interaction `∫U(z)dt` at fixed controls, with EQP4's
`U = B sin(ηz)`, `B = gqq_sλC` (**UNTRACED**) and `z = ⟨h_r, w⟩`. From stationarity along smooth products the
coupled field equation `κ_E(w_tt − (c_E/R_E)²w_θθ) = F_z h_r` follows on the loop, then the projected mode equation
and the free orthogonal harmonics.
-/

open Real Set intervalIntegral Filter Topology Patterns.Analysis.Variation
open scoped ContDiff

namespace Pilot.R.ME

/-- A loop harmonic `√2 cos m(θ − b)` (E314). -/
noncomputable def hp (m : ℕ) (b θ : ℝ) : ℝ := Real.sqrt 2 * Real.cos (m * (θ - b))
/-- Its derivative. -/
noncomputable def hp' (m : ℕ) (b θ : ℝ) : ℝ := -(Real.sqrt 2 * m) * Real.sin (m * (θ - b))

lemma hp_d (m : ℕ) (b θ : ℝ) : HasDerivAt (hp m b) (hp' m b θ) θ := by
  have := (((hasDerivAt_id' θ).sub_const b).const_mul (m : ℝ)).cos.const_mul (Real.sqrt 2)
  unfold hp hp'; convert this using 1; ring

lemma hp'_d (m : ℕ) (b θ : ℝ) : HasDerivAt (hp' m b) (-(m : ℝ) ^ 2 * hp m b θ) θ := by
  have := (((hasDerivAt_id' θ).sub_const b).const_mul (m : ℝ)).sin.const_mul (-(Real.sqrt 2 * m))
  unfold hp hp'; convert this using 1; ring

lemma hp_cont (m : ℕ) (b : ℝ) : Continuous (hp m b) := by unfold hp; fun_prop
lemma hp'_cont (m : ℕ) (b : ℝ) : Continuous (hp' m b) := by unfold hp'; fun_prop

lemma hp_per (m : ℕ) (b : ℝ) : hp m b (2 * π) = hp m b 0 := by
  unfold hp
  rw [show (m : ℝ) * (2 * π - b) = (m : ℝ) * (0 - b) + (m : ℕ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi]
lemma hp'_per (m : ℕ) (b : ℝ) : hp' m b (2 * π) = hp' m b 0 := by
  unfold hp'
  rw [show (m : ℝ) * (2 * π - b) = (m : ℝ) * (0 - b) + (m : ℕ) * (2 * π) by ring, Real.sin_add_nat_mul_two_pi]

/-- The projection `⟨h, f(t, ·)⟩ = (1/2π)∫₀^{2π} h f dθ`. -/
noncomputable def proj (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), h θ * f t θ

/-- The coupled receiver action at fixed controls: `S_E[w] − ∫₀ᵀ U(⟨h_r, w⟩) dt`. -/
noncomputable def coupledAction (κ c R T : ℝ) (U : ℝ → ℝ) (n : ℕ) (a : ℝ) (w : Trial) : ℝ :=
  ecReceiverAction κ c R T w - ∫ t in (0:ℝ)..T, U (proj (hp n a) w.val t)

/-- Stationarity along every smooth product variation `φ(t)ψ(θ)`, `φ` vanishing at the clock ends, `ψ` periodic. -/
def StationaryC (κ c R T : ℝ) (U : ℝ → ℝ) (n : ℕ) (a : ℝ) (w : Field) : Prop :=
  ∀ (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ), φ 0 = 0 → φ T = 0 →
    (∀ x, ψ (x + 2 * π) = ψ x) →
    HasDerivAt (fun ε => coupledAction κ c R T U n a
      (w.toTrial.addSmul (prodTrial φ ψ (hφ.of_le (by exact_mod_cast le_top))
        (hψ.of_le (by exact_mod_cast le_top))) ε)) 0 0

lemma proj_cont (h : ℝ → ℝ) (hh : Continuous h) {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (proj h f) := by
  unfold proj
  refine continuous_const.mul (cont_inner (f := fun t θ => h θ * f t θ) ?_ 0 (2 * π))
  show Continuous (fun z : ℝ × ℝ => h z.2 * f z.1 z.2)
  exact (hh.comp continuous_snd).mul hf

lemma proj_deriv (h : ℝ → ℝ) (hh : Continuous h) {f f' : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hf' : Continuous (Function.uncurry f')) (hd : ∀ τ θ, HasDerivAt (fun t => f t θ) (f' τ θ) τ) (τ : ℝ) :
    HasDerivAt (proj h f) (proj h f' τ) τ := by
  have := hasDerivAt_integral_of_continuous (F := fun t θ => h θ * f t θ) (F' := fun t θ => h θ * f' t θ)
    (a := 0) (b := 2 * π) (by show Continuous (fun z : ℝ × ℝ => h z.2 * f z.1 z.2); exact (hh.comp continuous_snd).mul hf)
    (by show Continuous (fun z : ℝ × ℝ => h z.2 * f' z.1 z.2); exact (hh.comp continuous_snd).mul hf')
    (fun τ θ => (hd τ θ).const_mul (h θ)) τ
  exact this.const_mul (1 / (2 * π))

/-- Projection of the second derivative on a harmonic, for a periodic field: `⟨h, w_θθ⟩ = −m²⟨h, w⟩`. -/
lemma proj_dxx (w : Field) (hw : ∀ τ θ, w.val τ (θ + 2 * π) = w.val τ θ) (m : ℕ) (b τ : ℝ) :
    proj (hp m b) w.dxx τ = -(m : ℝ) ^ 2 * proj (hp m b) w.val τ := by
  have hdxper : w.dx τ (2 * π) = w.dx τ 0 := by
    have := dx_periodic w.toTrial (2 * π) hw τ 0; simpa using this
  have hvper : w.val τ (2 * π) = w.val τ 0 := by have := hw τ 0; simpa using this
  have i1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (u := hp m b) (v := fun x => w.dx τ x) (u' := hp' m b) (v' := fun x => w.dxx τ x)
    (fun x _ => hp_d m b x) (fun x _ => w.has_dxx τ x) ((hp'_cont m b).intervalIntegrable _ _)
    ((cont_slice_right w.cont_dxx τ).intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (u := hp' m b) (v := fun x => w.val τ x) (u' := fun x => -(m : ℝ) ^ 2 * hp m b x) (v' := fun x => w.dx τ x)
    (fun x _ => hp'_d m b x) (fun x _ => w.has_dx τ x)
    ((continuous_const.mul (hp_cont m b)).intervalIntegrable _ _)
    ((cont_slice_right w.cont_dx τ).intervalIntegrable _ _)
  rw [hp_per, hdxper] at i1
  rw [hp'_per, hvper] at i2
  unfold proj
  rw [i1, show (∫ x in (0:ℝ)..(2 * π), hp' m b x * w.dx τ x) =
    hp' m b 0 * w.val τ 0 - hp' m b 0 * w.val τ 0 -
      ∫ x in (0:ℝ)..(2 * π), -(m : ℝ) ^ 2 * hp m b x * w.val τ x from i2]
  have : ∫ x in (0:ℝ)..(2 * π), -(m : ℝ) ^ 2 * hp m b x * w.val τ x =
      -(m : ℝ) ^ 2 * ∫ x in (0:ℝ)..(2 * π), hp m b x * w.val τ x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
  rw [this]; ring

lemma cbump_smooth (c ρ : ℝ) : ContDiff ℝ ∞ (cbump c ρ) := by
  show ContDiff ℝ ∞ (fun θ => expNegInvGlue (Real.cos (θ - c) - Real.cos ρ))
  exact expNegInvGlue.contDiff.comp (by fun_prop)

lemma bump_smooth' (p q : ℝ) : ContDiff ℝ ∞ (bump p q) := by
  show ContDiff ℝ ∞ (fun t => expNegInvGlue ((t - p) * (q - t)))
  exact expNegInvGlue.contDiff.comp (by fun_prop)

end Pilot.R.ME

open Pilot.R.ME

/-- **Faithful statement of `E.VAR.modeeq`** (E323-327; alias E474); see the module header for the source. For a
`2π`-periodic receiver field, with EQP4 (`H_EQP4`): (i) the first variation of the coupled action along every
periodic variation vanishing at the clock ends is the free interior variation plus `−∫U′(z)⟨h_r, δw⟩dt`; and, when
the action is stationary along smooth products, (ii) the field equation with the force density along `h_r`,
`κ_E(w_tt − (c_E/R_E)²w_θθ) = F_zh_r`, `F_z = −Bη cos(ηz)`, holds on the whole loop at every interior clock reading;
(iii) the projected coordinate obeys `κ_E(z̈ + ω_n²z) = F_z`, `ω_n = nc_E/R_E`; (iv) every harmonic orthogonal to
`h_r` obeys the free equation. Audit (LEAN-3, M): "kappa_E(z''+omega_n^2 z) = F_z is a hypothesis of receiver_power,
not derived from the projected coupled field variation; the coupled spectator equations are absent
(ec_receiver_euler is uncoupled)." -/
def Pilot.Faithful.E_VAR_modeeq : Prop :=
  ∀ (κ c R T g q qs lam C η a : ℝ) (n : ℕ) (U : ℝ → ℝ) (w : Field),
    κ ≠ 0 → 0 < T → 0 < n → (∀ τ θ, w.val τ (θ + 2 * π) = w.val τ θ) →
    Pilot.Leaf.H_EQP4 U g q qs lam C η →
    (∀ δ : Trial, (∀ τ θ, δ.val τ (θ + 2 * π) = δ.val τ θ) → (∀ θ, δ.val 0 θ = 0) → (∀ θ, δ.val T θ = 0) →
      HasDerivAt (fun ε => coupledAction κ c R T U n a (w.toTrial.addSmul δ ε))
        (-(κ / (2 * π)) * (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * π),
            (w.dtt τ θ - (c / R) ^ 2 * w.dxx τ θ) * δ.val τ θ) -
          ∫ t in (0:ℝ)..T, (g * q * qs * lam * C * η * Real.cos (η * proj (hp n a) w.val t)) *
            proj (hp n a) δ.val t) 0) ∧
    (StationaryC κ c R T U n a w →
      (∀ τ ∈ Ioo 0 T, ∀ θ ∈ Icc 0 (2 * π), κ * (w.dtt τ θ - (c / R) ^ 2 * w.dxx τ θ) =
        -(g * q * qs * lam * C * η * Real.cos (η * proj (hp n a) w.val τ)) * hp n a θ) ∧
      (∀ τ ∈ Ioo 0 T, HasDerivAt (proj (hp n a) w.val) (proj (hp n a) w.dt τ) τ ∧
        HasDerivAt (proj (hp n a) w.dt) (proj (hp n a) w.dtt τ) τ ∧
        κ * (proj (hp n a) w.dtt τ + (n * c / R) ^ 2 * proj (hp n a) w.val τ) =
          -(g * q * qs * lam * C * η * Real.cos (η * proj (hp n a) w.val τ))) ∧
      (∀ (m : ℕ) (b : ℝ), 0 < m → proj (hp m b) (fun _ θ => hp n a θ) 0 = 0 → ∀ τ ∈ Ioo 0 T,
        HasDerivAt (proj (hp m b) w.val) (proj (hp m b) w.dt τ) τ ∧
        HasDerivAt (proj (hp m b) w.dt) (proj (hp m b) w.dtt τ) τ ∧
        κ * (proj (hp m b) w.dtt τ + (m * c / R) ^ 2 * proj (hp m b) w.val τ) = 0))

theorem Pilot.Closed.E_VAR_modeeq : Pilot.Faithful.E_VAR_modeeq := by
  intro κ c R T g q qs lam C η a n U w hκ hT hn hw hU
  set B := g * q * qs * lam * C with hB
  have hUf : U = fun z => B * Real.sin (η * z) := funext hU
  have hU' : ∀ z, HasDerivAt U (B * η * Real.cos (η * z)) z := by
    intro z; rw [hUf]
    have := (((hasDerivAt_id' z).const_mul η).sin).const_mul B
    convert this using 1; ring
  set z := proj (hp n a) w.val with hz
  have hzc : Continuous z := proj_cont _ (hp_cont n a) w.cont_val
  -- (i) the first variation
  have hvar : ∀ δ : Trial, (∀ τ θ, δ.val τ (θ + 2 * π) = δ.val τ θ) → (∀ θ, δ.val 0 θ = 0) →
      (∀ θ, δ.val T θ = 0) →
      HasDerivAt (fun ε => coupledAction κ c R T U n a (w.toTrial.addSmul δ ε))
        (-(κ / (2 * π)) * (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * π),
            (w.dtt τ θ - (c / R) ^ 2 * w.dxx τ θ) * δ.val τ θ) -
          ∫ t in (0:ℝ)..T, (B * η * Real.cos (η * z t)) * proj (hp n a) δ.val t) 0 := by
    intro δ hδ h0 hTT
    have hA := firstVariation (κ / (2 * π)) (c₂ := fun _ => (c / R) ^ 2) continuous_const T 0 (2 * π) w δ
      h0 hTT (fun τ => boundary_periodic w δ (2 * π) hw hδ τ)
    set ζ := proj (hp n a) δ.val with hζ
    have hζc : Continuous ζ := proj_cont _ (hp_cont n a) δ.cont_val
    have hlin : ∀ ε t, proj (hp n a) (w.toTrial.addSmul δ ε).val t = z t + ε * ζ t := by
      intro ε t
      simp only [hz, hζ, proj, Trial.addSmul]
      rw [show (fun θ => hp n a θ * (w.val t θ + ε * δ.val t θ)) =
        fun θ => hp n a θ * w.val t θ + ε * (hp n a θ * δ.val t θ) by funext θ; ring]
      have k1 : Continuous fun θ => hp n a θ * w.val t θ := (hp_cont n a).mul (cont_slice_right w.cont_val t)
      have k2 : Continuous fun θ => ε * (hp n a θ * δ.val t θ) :=
        continuous_const.mul ((hp_cont n a).mul (cont_slice_right δ.cont_val t))
      rw [intervalIntegral.integral_add (k1.intervalIntegrable _ _) (k2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      ring
    have hI := hasDerivAt_integral_of_continuous (F := fun ε t => U (z t + ε * ζ t))
      (F' := fun ε t => B * η * Real.cos (η * (z t + ε * ζ t)) * ζ t) (a := 0) (b := T)
      (by
        show Continuous (fun p : ℝ × ℝ => U (z p.2 + p.1 * ζ p.2))
        rw [hUf]; fun_prop)
      (by
        show Continuous (fun p : ℝ × ℝ => B * η * Real.cos (η * (z p.2 + p.1 * ζ p.2)) * ζ p.2)
        fun_prop)
      (fun ε t => by
        have hin : HasDerivAt (fun x => z t + x * ζ t) (ζ t) ε := by
          simpa using ((hasDerivAt_id' ε).mul_const (ζ t)).const_add (z t)
        exact (hU' (z t + ε * ζ t)).comp ε hin) 0
    simp only [zero_mul, add_zero] at hI
    have hfun : (fun ε => coupledAction κ c R T U n a (w.toTrial.addSmul δ ε)) =
        fun ε => action (κ / (2 * π)) (fun _ => (c / R) ^ 2) T 0 (2 * π) (w.toTrial.addSmul δ ε) -
          ∫ t in (0:ℝ)..T, U (z t + ε * ζ t) := by
      funext ε
      simp only [coupledAction, ecReceiverAction]
      congr 1
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      show U (proj (hp n a) (w.toTrial.addSmul δ ε).val t) = U (z t + ε * ζ t)
      rw [hlin]
    rw [hfun]
    exact hA.sub hI
  refine ⟨fun δ hδ h0 hTT => hvar δ hδ h0 hTT, fun hstat => ?_⟩
  -- (ii) the coupled field equation, from the pairings
  set G : ℝ → ℝ → ℝ := fun t θ => κ / (2 * π) * (w.dtt t θ - (c / R) ^ 2 * w.dxx t θ) +
    1 / (2 * π) * (B * η * Real.cos (η * z t)) * hp n a θ with hG
  have hGc : Continuous (Function.uncurry G) := by
    show Continuous (fun p : ℝ × ℝ => κ / (2 * π) * (w.dtt p.1 p.2 - (c / R) ^ 2 * w.dxx p.1 p.2) +
      1 / (2 * π) * (B * η * Real.cos (η * z p.1)) * hp n a p.2)
    exact (continuous_const.mul (w.cont_dtt.sub (continuous_const.mul w.cont_dxx))).add
      ((continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp
        ((hzc.comp continuous_fst).const_mul η)))).mul ((hp_cont n a).comp continuous_snd))
  have hpair : ∀ p q' ψ, 0 < p → p < q' → q' < T → ContDiff ℝ 1 ψ →
      (ContDiff ℝ ∞ ψ ∧ ∀ x, ψ (x + 2 * π) = ψ x) →
      ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * π), G τ θ * (bump p q' τ * ψ θ) = 0 := by
    intro p q' ψ hp0 hpq hqT _ hadm
    have hφ0 : bump p q' 0 = 0 := bump_eq_zero hpq.le (fun h' => absurd h'.1 (not_lt.2 hp0.le))
    have hφT : bump p q' T = 0 := bump_eq_zero hpq.le (fun h' => absurd h'.2 (not_lt.2 hqT.le))
    set δ := prodTrial (bump p q') ψ ((bump_smooth' p q').of_le (by exact_mod_cast le_top))
      (hadm.1.of_le (by exact_mod_cast le_top)) with hδdef
    have hv := hvar δ (fun τ θ => by show bump p q' τ * ψ (θ + 2 * π) = bump p q' τ * ψ θ; rw [hadm.2 θ])
      (fun θ => by show bump p q' 0 * ψ θ = 0; rw [hφ0]; ring)
      (fun θ => by show bump p q' T * ψ θ = 0; rw [hφT]; ring)
    have h0 := (hstat (bump p q') ψ (bump_smooth' p q') hadm.1 hφ0 hφT hadm.2).unique hv
    -- rewrite the interaction term as a double integral
    have hint : ∫ t in (0:ℝ)..T, (B * η * Real.cos (η * z t)) * proj (hp n a) δ.val t =
        ∫ t in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * π),
          1 / (2 * π) * (B * η * Real.cos (η * z t)) * hp n a θ * δ.val t θ := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [proj]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1; funext θ; ring
    have c1 : Continuous (Function.uncurry fun τ θ =>
        κ / (2 * π) * ((w.dtt τ θ - (c / R) ^ 2 * w.dxx τ θ) * δ.val τ θ)) := by
      show Continuous (fun p : ℝ × ℝ => κ / (2 * π) * ((w.dtt p.1 p.2 - (c / R) ^ 2 * w.dxx p.1 p.2) *
        δ.val p.1 p.2))
      exact continuous_const.mul ((w.cont_dtt.sub (continuous_const.mul w.cont_dxx)).mul δ.cont_val)
    have c2 : Continuous (Function.uncurry fun τ θ =>
        1 / (2 * π) * (B * η * Real.cos (η * z τ)) * hp n a θ * δ.val τ θ) := by
      show Continuous (fun p : ℝ × ℝ => 1 / (2 * π) * (B * η * Real.cos (η * z p.1)) * hp n a p.2 *
        δ.val p.1 p.2)
      exact ((continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp
        ((hzc.comp continuous_fst).const_mul η)))).mul ((hp_cont n a).comp continuous_snd)).mul δ.cont_val
    have hsum : ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * π), G τ θ * (bump p q' τ * ψ θ) =
        (κ / (2 * π)) * (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * π),
          (w.dtt τ θ - (c / R) ^ 2 * w.dxx τ θ) * δ.val τ θ) +
        ∫ t in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * π),
          1 / (2 * π) * (B * η * Real.cos (η * z t)) * hp n a θ * δ.val t θ := by
      rw [← iint_const_mul, ← iint_add c1 c2]
      congr 1; funext τ; congr 1; funext θ
      simp only [hG, hδdef, prodTrial]; ring
    rw [hsum, ← hint]
    linarith
  have key := eq_zero_of_pairings hGc (T := T) (a := 0) (b := 2 * π)
    (fun ψ => ContDiff ℝ ∞ ψ ∧ ∀ x, ψ (x + 2 * π) = ψ x) Real.pi_pos
    (fun ξ₀ ρ h0 hR h3 h4 => ⟨cbump ξ₀ ρ, cbump_contDiff _ _, ⟨cbump_smooth _ _, cbump_periodic _ _⟩,
      cbump_localized h0 hR h3 h4⟩) hpair
  -- extend to the closed loop by continuity in θ
  have hfield : ∀ τ ∈ Ioo 0 T, ∀ θ ∈ Icc 0 (2 * π), G τ θ = 0 := by
    intro τ hτ
    have hcl : Icc (0:ℝ) (2 * π) ⊆ closure (Ioo 0 (2 * π)) := by
      rw [closure_Ioo (by positivity : (0:ℝ) ≠ 2 * π)]
    have := EqOn.of_subset_closure (f := fun θ => G τ θ) (g := fun _ => (0:ℝ))
      (fun θ hθ => key τ hτ θ hθ) (cont_slice_right hGc τ).continuousOn continuousOn_const
      Ioo_subset_Icc_self hcl
    exact fun θ hθ => this hθ
  have hpi : 0 < 2 * π := by positivity
  have heq : ∀ τ ∈ Ioo 0 T, ∀ θ ∈ Icc 0 (2 * π), κ * (w.dtt τ θ - (c / R) ^ 2 * w.dxx τ θ) =
      -(B * η * Real.cos (η * z τ)) * hp n a θ := by
    intro τ hτ θ hθ
    have h0 := hfield τ hτ θ hθ
    have h2 : 2 * π * G τ θ = κ * (w.dtt τ θ - (c / R) ^ 2 * w.dxx τ θ) +
        (B * η * Real.cos (η * z τ)) * hp n a θ := by
      simp only [hG]; field_simp
    rw [h0, mul_zero] at h2
    linarith
  -- (iii) and (iv): projections
  have hproj : ∀ (m : ℕ) (b : ℝ), ∀ τ ∈ Ioo 0 T,
      κ * proj (hp m b) w.dtt τ = -κ * (c / R) ^ 2 * (m : ℝ) ^ 2 * proj (hp m b) w.val τ +
        -(B * η * Real.cos (η * z τ)) * proj (hp m b) (fun _ θ => hp n a θ) 0 := by
    intro m b τ hτ
    have e : ∫ θ in (0:ℝ)..(2 * π), hp m b θ * (κ * w.dtt τ θ) =
        ∫ θ in (0:ℝ)..(2 * π), (κ * (c / R) ^ 2 * (hp m b θ * w.dxx τ θ) +
          -(B * η * Real.cos (η * z τ)) * (hp m b θ * hp n a θ)) := by
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [uIcc_of_le hpi.le] at hθ
      have := heq τ hτ θ hθ
      linear_combination hp m b θ * this
    have hdxx := proj_dxx w hw m b τ
    have k1 : Continuous fun θ => κ * (c / R) ^ 2 * (hp m b θ * w.dxx τ θ) :=
      continuous_const.mul ((hp_cont m b).mul (cont_slice_right w.cont_dxx τ))
    have k2 : Continuous fun θ => -(B * η * Real.cos (η * z τ)) * (hp m b θ * hp n a θ) :=
      continuous_const.mul ((hp_cont m b).mul (hp_cont n a))
    have hL : κ * proj (hp m b) w.dtt τ =
        1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), hp m b θ * (κ * w.dtt τ θ) := by
      unfold proj
      have : (fun θ => hp m b θ * (κ * w.dtt τ θ)) = fun θ => κ * (hp m b θ * w.dtt τ θ) := by
        funext θ; ring
      rw [this, intervalIntegral.integral_const_mul]; ring
    have hR : 1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (κ * (c / R) ^ 2 * (hp m b θ * w.dxx τ θ) +
          -(B * η * Real.cos (η * z τ)) * (hp m b θ * hp n a θ)) =
        κ * (c / R) ^ 2 * proj (hp m b) w.dxx τ +
          -(B * η * Real.cos (η * z τ)) * proj (hp m b) (fun _ θ => hp n a θ) 0 := by
      unfold proj
      rw [intervalIntegral.integral_add (k1.intervalIntegrable _ _) (k2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hL, e, hR, hdxx]
    ring
  have hnorm : proj (hp n a) (fun _ θ => hp n a θ) 0 = 1 := by
    have h1 := (Patterns.Analysis.Spectra.profile_normalization hn a).1
    have e : (fun θ => hp n a θ * (fun (_ : ℝ) θ => hp n a θ) 0 θ) =
        fun θ => (Real.sqrt 2 * Real.cos (n * (θ - a))) ^ 2 := by
      funext θ; simp only [hp]; ring
    unfold proj; rw [e]; exact h1
  have hderiv : ∀ (m : ℕ) (b τ : ℝ), HasDerivAt (proj (hp m b) w.val) (proj (hp m b) w.dt τ) τ ∧
      HasDerivAt (proj (hp m b) w.dt) (proj (hp m b) w.dtt τ) τ := fun m b τ =>
    ⟨proj_deriv _ (hp_cont m b) w.cont_val w.cont_dt w.has_dt τ,
      proj_deriv _ (hp_cont m b) w.cont_dt w.cont_dtt w.has_dtt τ⟩
  refine ⟨heq, fun τ hτ => ⟨(hderiv n a τ).1, (hderiv n a τ).2, ?_⟩,
    fun m b hm horth τ hτ => ⟨(hderiv m b τ).1, (hderiv m b τ).2, ?_⟩⟩
  · rw [mul_add, hproj n a τ hτ, hnorm]; ring
  · rw [mul_add, hproj m b τ hτ, horth]; ring
