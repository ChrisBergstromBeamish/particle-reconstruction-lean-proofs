import Mathlib

/-!
# Patterns.Analysis.Receivers (agent B, LEAN-2B)

The gravitational-coupling receiver (G), the charge-coupling receiver (E), the dynamic examples'
exact identities, and the closing document's analytic connections (T).

Contract claims (LEAN-1, B5): `G.CENTRE` (G283-310), `G.WORK` (G363-385, G439-441),
`G.STROKE` exact energy identity (G396-400), `E.VAR`/`E.EXT`/`E.MIN` (E316-372, E393-398),
`E.PULSE` exact work equality (E533, E637-663), `T.CONNECT` (T274-297), `T.REACH` (T347-352).
D2 signatures `monopole_release`, `tidal_differential`, `receiver_force_image`,
`stationary_receiver`, `receiver_power`, `receiver_centre_fixed_controls`, `empty_signal`,
`no_uniform_exposure`.

Physical premises (labels of contract B2).  G: spin G1 (moving-clock comparison
`q = √(f² − V²/c²)`, IMPORT) and spin G2 (the store's proper-time action varies with its centre,
UNTRACED), entered as the explicit centre Lagrangian `−E q` and its Euler–Lagrange equation as a
hypothesis; GP2/GP3 (UNTRACED) as the receiver energy.  E: EQP1-EQP6 (UNTRACED) as the explicit
interaction `U = g q q_s λ C sin(ηz)` and the stated settings; the physical canonical evolution
(IMPORT) as the Hamilton equations taken as hypotheses of the power identities.  T: the HD
analyser, the MG/IP3/G1/G2 branches and the search models (UNTRACED or IMPORT at their sources)
enter only as the explicit expressions named in each statement.
-/

namespace Patterns.Analysis.Receivers

open Real Set Filter Topology MeasureTheory

/-- Closes the goals left by `convert … using 1` on derivative statements. -/
macro "close_convert" : tactic => `(tactic| (all_goals (try (funext _)); all_goals (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Pi.div_apply, Function.comp, id]); all_goals (try field_simp); all_goals (try ring_nf)))

/-! ## G · the monopole release (G283-310) -/

/-- G285: for a proper-time action `q L₀(y, ẏ/q)` (one coordinate), `∂_q (q L₀) = L₀ − ∂_w L₀ · w`
with `w = ẏ/q`, i.e. `−H₀`. -/
theorem proper_time_derivative {L₀ : ℝ → ℝ} {L₀' : ℝ → ℝ} (ydot q : ℝ) (hq : q ≠ 0)
    (hL : HasDerivAt L₀ (L₀' (ydot / q)) (ydot / q)) :
    HasDerivAt (fun q => q * L₀ (ydot / q)) (L₀ (ydot / q) - L₀' (ydot / q) * (ydot / q)) q := by
  have hw : HasDerivAt (fun q => ydot / q) (-(ydot / q ^ 2)) q := by
    have := (hasDerivAt_inv hq).const_mul ydot
    convert this using 1
    close_convert
  have := (hasDerivAt_id q).mul (hL.comp q hw)
  convert this using 1
  close_convert

/-- G289-291: at fixed phase action `J > 0`, `B(A) = J²/(2IA²) + Iω₀²A²/2` has derivative
`−J²/(IA³) + Iω₀²A`; at `A > 0` the derivative vanishes exactly where `I²ω₀²A⁴ = J²`, and there
`B = J ω₀`. -/
theorem fixed_action_elimination {J I ω A : ℝ} (hJ : 0 < J) (hI : 0 < I) (hω : 0 < ω)
    (hA : 0 < A) :
    HasDerivAt (fun A => J ^ 2 / (2 * I * A ^ 2) + I * ω ^ 2 * A ^ 2 / 2)
      (-(J ^ 2 / (I * A ^ 3)) + I * ω ^ 2 * A) A ∧
      (-(J ^ 2 / (I * A ^ 3)) + I * ω ^ 2 * A = 0 ↔ I ^ 2 * ω ^ 2 * A ^ 4 = J ^ 2) ∧
      (I ^ 2 * ω ^ 2 * A ^ 4 = J ^ 2 →
        J ^ 2 / (2 * I * A ^ 2) + I * ω ^ 2 * A ^ 2 / 2 = J * ω) := by
  have hIA : I * A ^ 3 ≠ 0 := by positivity
  have hval : I ^ 2 * ω ^ 2 * A ^ 4 = J ^ 2 → I * ω * A ^ 2 = J := by
    intro hstat
    have h1 : (I * ω * A ^ 2) ^ 2 = J ^ 2 := by rw [← hstat]; ring
    have h2 : 0 < I * ω * A ^ 2 := by positivity
    nlinarith [sq_nonneg (I * ω * A ^ 2 - J), sq_nonneg (I * ω * A ^ 2 + J)]
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have h1 := ((hasDerivAt_pow 2 A).const_mul (2 * I)).inv (by positivity) |>.const_mul (J ^ 2)
    have h2 := ((hasDerivAt_pow 2 A).const_mul (I * ω ^ 2)).div_const 2
    convert h1.add h2 using 1
    close_convert
  · have h' : J ^ 2 / (I * A ^ 3) = I * ω ^ 2 * A := by linarith
    rw [div_eq_iff hIA] at h'
    linear_combination -h'
  · rw [show J = I * ω * A ^ 2 from (hval h).symm]; field_simp; ring
  · rw [show J = I * ω * A ^ 2 from (hval h).symm]; field_simp; ring

/-- G295-298: for the centre Lagrangian `L = −E q(X, V)`, `q = √(f(X)² − V²/c²)`, the centre
momentum is `p = ∂_V L = E V/(c² q)` and the force is `∂_X L = −E f f′/q`. -/
theorem centre_momentum_force {c E : ℝ} (hc : 0 < c) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) {x V : ℝ} (hq : 0 < f x ^ 2 - V ^ 2 / c ^ 2) :
    HasDerivAt (fun V => -E * Real.sqrt (f x ^ 2 - V ^ 2 / c ^ 2))
      (E * V / (c ^ 2 * Real.sqrt (f x ^ 2 - V ^ 2 / c ^ 2))) V ∧
    HasDerivAt (fun x => -E * Real.sqrt (f x ^ 2 - V ^ 2 / c ^ 2))
      (-E * f x * f' x / Real.sqrt (f x ^ 2 - V ^ 2 / c ^ 2)) x := by
  have hs : Real.sqrt (f x ^ 2 - V ^ 2 / c ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hc2 : c ≠ 0 := hc.ne'
  constructor
  · have h := (((hasDerivAt_pow 2 V).div_const (c ^ 2)).const_sub (f x ^ 2)).sqrt hq.ne'
    have := h.const_mul (-E)
    convert this using 1
    close_convert
  · have h := (((hf x).pow 2).sub_const (V ^ 2 / c ^ 2)).sqrt hq.ne'
    have := h.const_mul (-E)
    convert this using 1
    close_convert

/-- `G.CENTRE`, G293-308; D2 `monopole_release` (one ruler direction).  The centre Lagrangian of
a fixed carried store on the clock is `L_i = −E_i q(X, V)`, `q = √(f(X)² − V²/c²)` (G1, IMPORT;
G2, UNTRACED).  If the centre history obeys the Euler–Lagrange equation
`d/dt (E V/(c² q)) = −E f f′/q` at a release instant with `V = 0`, then
`d²X/dt² = −c² f f′`, i.e. `d²X/ds² = f^{−2} d²X/dt² = −c² (ln f)′`, for every `E ≠ 0`; the
support force `F_hold = (E/c²) g_hold` with `g_hold = −d²X/ds²` is `E (ln f)′`. -/
theorem monopole_release {c E : ℝ} (hc : 0 < c) (hE : E ≠ 0) {f f' X V A : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hfpos : ∀ x, 0 < f x)
    (hX : ∀ t, HasDerivAt X (V t) t) (hV : HasDerivAt V (A t₀) t₀) (hrel : V t₀ = 0)
    (hEL : HasDerivAt (fun t => E * V t / (c ^ 2 * Real.sqrt (f (X t) ^ 2 - V t ^ 2 / c ^ 2)))
      (-E * f (X t₀) * f' (X t₀) / Real.sqrt (f (X t₀) ^ 2 - V t₀ ^ 2 / c ^ 2)) t₀) :
    A t₀ = -c ^ 2 * f (X t₀) * f' (X t₀) ∧
      A t₀ / f (X t₀) ^ 2 = -c ^ 2 * (f' (X t₀) / f (X t₀)) ∧
      E / c ^ 2 * (-(A t₀ / f (X t₀) ^ 2)) = E * (f' (X t₀) / f (X t₀)) := by
  have hf0 := hfpos (X t₀)
  have hin : 0 < f (X t₀) ^ 2 - V t₀ ^ 2 / c ^ 2 := by rw [hrel]; simp; positivity
  have hsq0 : Real.sqrt (f (X t₀) ^ 2 - V t₀ ^ 2 / c ^ 2) = f (X t₀) := by
    rw [hrel]; simp [Real.sqrt_sq hf0.le]
  -- the coefficient `g = E/(c² q)` is differentiable along the history at `t₀`
  have hfx : HasDerivAt (fun t => f (X t)) (f' (X t₀) * V t₀) t₀ := (hf (X t₀)).comp t₀ (hX t₀)
  have hinner : DifferentiableAt ℝ (fun t => f (X t) ^ 2 - V t ^ 2 / c ^ 2) t₀ :=
    ((hfx.differentiableAt.pow 2).sub ((hV.differentiableAt.pow 2).div_const (c ^ 2)))
  have hqd : DifferentiableAt ℝ (fun t => c ^ 2 * Real.sqrt (f (X t) ^ 2 - V t ^ 2 / c ^ 2)) t₀ :=
    (hinner.sqrt hin.ne').const_mul _
  have hqne : c ^ 2 * Real.sqrt (f (X t₀) ^ 2 - V t₀ ^ 2 / c ^ 2) ≠ 0 :=
    (mul_pos (by positivity) (Real.sqrt_pos.2 hin)).ne'
  have hg : DifferentiableAt ℝ (fun t => E / (c ^ 2 * Real.sqrt (f (X t) ^ 2 - V t ^ 2 / c ^ 2))) t₀ :=
    (differentiableAt_const E).div hqd hqne
  -- product rule with `V(t₀) = 0`
  have hprod := hV.mul hg.hasDerivAt
  have hEL' : HasDerivAt (fun t => V t * (E / (c ^ 2 * Real.sqrt (f (X t) ^ 2 - V t ^ 2 / c ^ 2))))
      (-E * f (X t₀) * f' (X t₀) / Real.sqrt (f (X t₀) ^ 2 - V t₀ ^ 2 / c ^ 2)) t₀ := by
    refine hEL.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show V t * (E / (c ^ 2 * Real.sqrt (f (X t) ^ 2 - V t ^ 2 / c ^ 2))) =
      E * V t / (c ^ 2 * Real.sqrt (f (X t) ^ 2 - V t ^ 2 / c ^ 2))
    ring
  have huniq := hprod.unique hEL'
  rw [hsq0, hrel, zero_mul, add_zero] at huniq
  have hfne : f (X t₀) ≠ 0 := hf0.ne'
  have hcne : c ≠ 0 := hc.ne'
  have key : A t₀ = -c ^ 2 * f (X t₀) * f' (X t₀) := by
    have e1 : A t₀ = A t₀ * (E / (c ^ 2 * f (X t₀))) * (c ^ 2 * f (X t₀) / E) := by
      field_simp
    rw [e1, huniq]
    field_simp
  have key2 : A t₀ / f (X t₀) ^ 2 = -c ^ 2 * (f' (X t₀) / f (X t₀)) := by
    rw [key]; field_simp
  refine ⟨key, key2, ?_⟩
  rw [key2]
  field_simp

/-! ## G · the receiver energy, its tidal derivative and the cycle mean (G363-385, G439-441) -/

/-- `e^T T e = Σ_{ij} e_i T_ij e_j`. -/
def axisQuadratic (T : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, e i * T i j * e j

/-- `E_G = K + (κν²/2)(1 + λ e^T T e) D` at fixed canonical data (`K` the kinetic part). -/
noncomputable def receiverEnergyAt (K κ ν lam D : ℝ) (e : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    ℝ := K + κ * ν ^ 2 / 2 * (1 + lam * axisQuadratic T e) * D

/-- `G.WORK`, G364-365; D2 `tidal_differential`: at fixed canonical data the directional
derivative of `E_G` in the tide along `H` is `(κν²λ D/2) e^T H e`. -/
theorem tidal_differential (K κ ν lam D : ℝ) (e : Fin 3 → ℝ) (T H : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => receiverEnergyAt K κ ν lam D e (T + t • H))
      (κ * ν ^ 2 * lam * D / 2 * axisQuadratic H e) (0:ℝ) := by
  have hq : ∀ t : ℝ, axisQuadratic (T + t • H) e = axisQuadratic T e + t * axisQuadratic H e := by
    intro t; unfold axisQuadratic
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; congr 1; funext i
    rw [← Finset.sum_add_distrib]; congr 1; funext j; ring
  simp_rw [receiverEnergyAt, hq]
  have := ((hasDerivAt_id (0:ℝ)).mul_const (axisQuadratic H e)).const_add (axisQuadratic T e)
    |>.const_mul lam |>.const_add 1 |>.const_mul (κ * ν ^ 2 / 2) |>.mul_const D |>.const_add K
  convert this using 1
  close_convert

/-- G381-385: `q_tid = (λE_n/F) cos²(ω_n s + δ)` for the mode of energy `E_n = κω_n²A²/2`,
`ω_n = nν√F`; its cycle mean is `λE_n/(2F) = J_n ∂_h ω_n` (`F = 1 + λh`, `J_n = E_n/ω_n`). -/
theorem cycle_mean (κ ν lam A h δ : ℝ) (n : ℕ) (hn : 0 < n) (hν : 0 < ν) (hF : 0 < 1 + lam * h) :
    let F := 1 + lam * h
    let ω := n * ν * Real.sqrt F
    let En := κ * ω ^ 2 * A ^ 2 / 2
    (∀ s, κ * ν ^ 2 * lam / 2 * (n ^ 2 * A ^ 2 * Real.cos (ω * s + δ) ^ 2) =
      lam * En / F * Real.cos (ω * s + δ) ^ 2) ∧
    (ω / (2 * π) * ∫ s in (0:ℝ)..(2 * π / ω), lam * En / F * Real.cos (ω * s + δ) ^ 2) =
      lam * En / (2 * F) ∧
    HasDerivAt (fun h => n * ν * Real.sqrt (1 + lam * h)) (ω * lam / (2 * F)) h ∧
      En / ω * (ω * lam / (2 * F)) = lam * En / (2 * F) := by
  intro F ω En
  have hs : 0 < Real.sqrt F := Real.sqrt_pos.2 hF
  have hsq : Real.sqrt F ^ 2 = F := Real.sq_sqrt hF.le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hω : 0 < ω := by positivity
  have hF' : F ≠ 0 := hF.ne'
  have hsF : Real.sqrt F ≠ 0 := hs.ne'
  refine ⟨fun s => ?_, ?_, ?_, ?_⟩
  · simp only [En, ω]; rw [mul_pow, mul_pow, hsq]; field_simp
  · have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * π / ω)
      (fun x => lam * En / F * Real.cos (x + δ) ^ 2) hω.ne'
    rw [hsub, smul_eq_mul, mul_zero, show ω * (2 * π / ω) = 2 * π by field_simp,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x => Real.cos x ^ 2), integral_cos_sq]
    rw [show 2 * π + δ = δ + 2 * π by ring, Real.cos_add_two_pi, Real.sin_add_two_pi, zero_add]
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  · have h1 := (((hasDerivAt_id' h).const_mul lam).const_add 1).sqrt hF.ne'
    have h2 := h1.const_mul ((n:ℝ) * ν)
    have hval : ω * lam / (2 * F) = (n:ℝ) * ν * (lam * 1 / (2 * Real.sqrt (1 + lam * h))) := by
      have e1 : ω * lam / (2 * F) = ω * lam / (2 * (Real.sqrt F * Real.sqrt F)) := by
        rw [Real.mul_self_sqrt hF.le]
      rw [e1]
      show (n:ℝ) * ν * Real.sqrt F * lam / (2 * (Real.sqrt F * Real.sqrt F)) =
        (n:ℝ) * ν * (lam * 1 / (2 * Real.sqrt F))
      field_simp
    exact h2.congr_deriv hval.symm
  · field_simp

/-- G439-441: the carried tidal residual.  With `Q^{jk} = (κν²λ D/2) e^j e^k`, the force
`−Q^{jk} ∂T_jk` divided by `E/c²` is `−c² λ s^{grad} ∂T_ee`, `s^{grad} = κν² D/(2E)`. -/
theorem carried_residual (κ ν lam D E c dTee : ℝ) (hE : E ≠ 0) :
    -(κ * ν ^ 2 * lam / 2 * D * dTee) / (E / c ^ 2) = -c ^ 2 * lam * (κ * ν ^ 2 * D / (2 * E)) * dTee := by
  field_simp

/-! ## G.STROKE and E.PULSE · the exact energy identities along any solution -/

/-- `G.STROKE`, G396-400: along any solution of `z″ + (5/4 + s/2) z = 0`, the wave energy
`E(s) = (z′² + (5/4 + s/2) z²)/2` has `E′(s) = z²/4`, the work of the actuator through the frozen
tide (`(κν²/2)F′D` with `F′ = 1/2`, `D = z²`); `E(0) = 5/8` for `z(0) = 1, z′(0) = 0`. -/
theorem stroke_energy_identity {z p : ℝ → ℝ} (hz : ∀ s, HasDerivAt z (p s) s)
    (hp : ∀ s, HasDerivAt p (-(5 / 4 + s / 2) * z s) s) (s : ℝ) :
    HasDerivAt (fun s => (p s ^ 2 + (5 / 4 + s / 2) * z s ^ 2) / 2) (z s ^ 2 / 4) s ∧
      (z 0 = 1 → p 0 = 0 → (p 0 ^ 2 + (5 / 4 + 0 / 2) * z 0 ^ 2) / 2 = 5 / 8) := by
  constructor
  · have h1 := (hp s).pow 2
    have h2 := (((hasDerivAt_id s).div_const 2).const_add (5 / 4)).mul ((hz s).pow 2)
    have := (h1.add h2).div_const 2
    convert this using 1
    close_convert
  · intro h0 h1; rw [h0, h1]; norm_num

/-- `E.PULSE`, E533 and E637-663: along any solution of the EQP6 controller experiment
(`z′ = p`, `p′ = −z − B sin²t cos z`, `W′ = B sin 2t sin z`, `B = √3/8`) with `z(0) = p(0) = W(0) = 0`,
the receiver energy at the end of the pulse equals the controller work exactly:
`H_E(π) − H_E(0) = W(π)`, `H_E = (p² + z²)/2`. -/
theorem ec_pulse_work_identity {z p W : ℝ → ℝ} (B : ℝ) (hz : ∀ t, HasDerivAt z (p t) t)
    (hp : ∀ t, HasDerivAt p (-z t - B * Real.sin t ^ 2 * Real.cos (z t)) t)
    (hW : ∀ t, HasDerivAt W (B * Real.sin (2 * t) * Real.sin (z t)) t)
    (h0 : z 0 = 0) (hp0 : p 0 = 0) (hW0 : W 0 = 0) :
    (p π ^ 2 + z π ^ 2) / 2 - (p 0 ^ 2 + z 0 ^ 2) / 2 = W π := by
  -- `H_E + U − W` is constant, with `U = B sin²t sin z`
  have hd : ∀ t, HasDerivAt (fun t => (p t ^ 2 + z t ^ 2) / 2 +
      B * Real.sin t ^ 2 * Real.sin (z t) - W t) 0 t := by
    intro t
    have h1 := (((hp t).pow 2).add ((hz t).pow 2)).div_const 2
    have h2 := (((Real.hasDerivAt_sin t).pow 2).const_mul B).mul ((hz t).sin)
    have := (h1.add h2).sub (hW t)
    rw [Real.sin_two_mul] at this
    convert this using 1
    close_convert
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) π 0
  simp only [h0, hp0, hW0, Real.sin_zero, Real.sin_pi, Real.sin_zero] at this
  simp only [h0, hp0]
  nlinarith [this]

/-! ## E · the receiver force, its power and the centre (E316-372, E393-398) -/

/-- `E.EXT`, E336-344; D2 `receiver_force_image`: `{−Bη cos(ηz)}` over all `z` is exactly
`[−|B|η, |B|η]`, every value attained at an explicit inverse-cosine witness. -/
theorem receiver_force_image (B η : ℝ) (hη : 0 < η) :
    Set.range (fun z : ℝ => -B * η * Real.cos (η * z)) = Set.Icc (-|B| * η) (|B| * η) := by
  ext f
  constructor
  · rintro ⟨z, rfl⟩
    have h1 := Real.neg_one_le_cos (η * z)
    have h2 := Real.cos_le_one (η * z)
    constructor
    · rcases le_total 0 B with hB | hB
      · rw [abs_of_nonneg hB]; nlinarith [mul_nonneg hB hη.le]
      · rw [abs_of_nonpos hB]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hB hη.le]
    · rcases le_total 0 B with hB | hB
      · rw [abs_of_nonneg hB]; nlinarith [mul_nonneg hB hη.le]
      · rw [abs_of_nonpos hB]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hB hη.le]
  · rintro ⟨h1, h2⟩
    by_cases hB : B = 0
    · subst hB; simp at h1 h2; exact ⟨0, by simp; linarith⟩
    · have hK : 0 < |B| * η := mul_pos (abs_pos.2 hB) hη
      have hr : -1 ≤ -f / (B * η) ∧ -f / (B * η) ≤ 1 := by
        rcases lt_or_gt_of_ne hB with hn | hp
        · have hBη : B * η < 0 := mul_neg_of_neg_of_pos hn hη
          rw [abs_of_neg hn] at h1 h2
          constructor
          · rw [le_div_iff_of_neg hBη]; nlinarith
          · rw [div_le_iff_of_neg hBη]; nlinarith
        · have hBη : 0 < B * η := mul_pos hp hη
          rw [abs_of_pos hp] at h1 h2
          constructor
          · rw [le_div_iff₀ hBη]; nlinarith
          · rw [div_le_iff₀ hBη]; nlinarith
      refine ⟨Real.arccos (-f / (B * η)) / η, ?_⟩
      simp only
      rw [show η * (Real.arccos (-f / (B * η)) / η) = Real.arccos (-f / (B * η)) by field_simp,
        Real.cos_arccos hr.1 hr.2]
      field_simp

/-- `E.VAR`, E319-333; D2 `receiver_power`.  The Hamiltonian of the driven mode and one electric
mode is `H = H_Q + H_E + U`, `H_E = p²/(2κ) + κω²z²/2`, `H_Q = |P|²/(2μ) + μω_Q²|X|²/2`,
`U = Ω(t, z) J_Q` with `J_Q = det(X, P)` and `Ω = g κ_Q q_s λ(t) C sin(ηz)` (EQP4).  Along any
solution of Hamilton's equations (the physical canonical evolution, IMPORT), `J̇_Q = 0`,
`Ḣ_Q = 0`, `Ḣ_E = F_z ż` with `F_z = −∂_z U`, and `d/dt (H_Q + H_E + U) = (∂_λ U) λ̇`. -/
theorem receiver_power {κ ω μ ωQ g κQ qs C η : ℝ} (hκ : κ ≠ 0) (hμ : μ ≠ 0)
    {z p lam X₁ X₂ P₁ P₂ lam' : ℝ → ℝ}
    (hlam : ∀ t, HasDerivAt lam (lam' t) t)
    (hz : ∀ t, HasDerivAt z (p t / κ) t)
    (hp : ∀ t, HasDerivAt p (-κ * ω ^ 2 * z t -
      g * κQ * qs * lam t * C * η * Real.cos (η * z t) * (X₁ t * P₂ t - X₂ t * P₁ t)) t)
    (hX₁ : ∀ t, HasDerivAt X₁ (P₁ t / μ - g * κQ * qs * lam t * C * Real.sin (η * z t) * X₂ t) t)
    (hX₂ : ∀ t, HasDerivAt X₂ (P₂ t / μ + g * κQ * qs * lam t * C * Real.sin (η * z t) * X₁ t) t)
    (hP₁ : ∀ t, HasDerivAt P₁ (-μ * ωQ ^ 2 * X₁ t - g * κQ * qs * lam t * C * Real.sin (η * z t) * P₂ t) t)
    (hP₂ : ∀ t, HasDerivAt P₂ (-μ * ωQ ^ 2 * X₂ t + g * κQ * qs * lam t * C * Real.sin (η * z t) * P₁ t) t)
    (t : ℝ) :
    HasDerivAt (fun t => X₁ t * P₂ t - X₂ t * P₁ t) 0 t ∧
    HasDerivAt (fun t => (P₁ t ^ 2 + P₂ t ^ 2) / (2 * μ) + μ * ωQ ^ 2 * (X₁ t ^ 2 + X₂ t ^ 2) / 2) 0 t ∧
    HasDerivAt (fun t => p t ^ 2 / (2 * κ) + κ * ω ^ 2 * z t ^ 2 / 2)
      ((-(g * κQ * qs * lam t * C * (X₁ t * P₂ t - X₂ t * P₁ t)) * η * Real.cos (η * z t)) *
        (p t / κ)) t ∧
    HasDerivAt (fun t => (P₁ t ^ 2 + P₂ t ^ 2) / (2 * μ) + μ * ωQ ^ 2 * (X₁ t ^ 2 + X₂ t ^ 2) / 2 +
      (p t ^ 2 / (2 * κ) + κ * ω ^ 2 * z t ^ 2 / 2) +
      g * κQ * qs * lam t * C * Real.sin (η * z t) * (X₁ t * P₂ t - X₂ t * P₁ t))
      (g * κQ * qs * C * lam' t * Real.sin (η * z t) * (X₁ t * P₂ t - X₂ t * P₁ t)) t := by
  have hJ : HasDerivAt (fun t => X₁ t * P₂ t - X₂ t * P₁ t) 0 t := by
    have := ((hX₁ t).mul (hP₂ t)).sub ((hX₂ t).mul (hP₁ t))
    convert this using 1
    close_convert
  have hHQ : HasDerivAt (fun t => (P₁ t ^ 2 + P₂ t ^ 2) / (2 * μ) +
      μ * ωQ ^ 2 * (X₁ t ^ 2 + X₂ t ^ 2) / 2) 0 t := by
    have := ((((hP₁ t).pow 2).add ((hP₂ t).pow 2)).div_const (2 * μ)).add
      ((((hX₁ t).pow 2).add ((hX₂ t).pow 2)).const_mul (μ * ωQ ^ 2) |>.div_const 2)
    convert this using 1
    close_convert
  have hHE : HasDerivAt (fun t => p t ^ 2 / (2 * κ) + κ * ω ^ 2 * z t ^ 2 / 2)
      ((-(g * κQ * qs * lam t * C * (X₁ t * P₂ t - X₂ t * P₁ t)) * η * Real.cos (η * z t)) *
        (p t / κ)) t := by
    have := (((hp t).pow 2).div_const (2 * κ)).add (((hz t).pow 2).const_mul (κ * ω ^ 2) |>.div_const 2)
    convert this using 1
    close_convert
  refine ⟨hJ, hHQ, hHE, ?_⟩
  have hU := ((((hlam t).const_mul (g * κQ * qs)).mul_const C).mul
    (((hz t).const_mul η).sin)).mul hJ
  have := (hHQ.add hHE).add hU
  convert this using 1
  close_convert

/-- `E.EXT`, E393; D2 `receiver_centre_fixed_controls`: at fixed internal data and controls the
EQP4 interaction does not depend on the external centre, so its centre derivative is zero. -/
theorem receiver_centre_fixed_controls {Xs : Type*} [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
    (U : ℝ) (X : Xs) : HasFDerivAt (fun _ : Xs => U) (0 : Xs →L[ℝ] ℝ) X :=
  hasFDerivAt_const U X

/-- `E.MIN`, E362-370; D2 `stationary_receiver`.  `V(z, λ) = κω²z²/2 + B₁λ sin(ηz)`.  For a local
stationary branch `z_*` through `0` (`z_*(0) = 0`, `V_z(z_*(λ), λ) = 0` near `0`, `z_*` differentiable
near `0`): `z_*′(0) = −B₁η/(κω²)` and `d²/dλ² V(z_*(λ), λ)|₀ = −(B₁η)²/(κω²)`. -/
theorem stationary_receiver {κ ω B₁ η : ℝ} (hκω : κ * ω ^ 2 ≠ 0) {zs zs' : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hd : ∀ l ∈ Metric.ball (0:ℝ) ε, HasDerivAt zs (zs' l) l) (h0 : zs 0 = 0)
    (hbranch : ∀ l ∈ Metric.ball (0:ℝ) ε, κ * ω ^ 2 * zs l + B₁ * l * η * Real.cos (η * zs l) = 0) :
    zs' 0 = -B₁ * η / (κ * ω ^ 2) ∧
      HasDerivAt (fun l => B₁ * Real.sin (η * zs l)) (-(B₁ * η) ^ 2 / (κ * ω ^ 2)) 0 ∧
      (∀ l ∈ Metric.ball (0:ℝ) ε, HasDerivAt (fun l => κ * ω ^ 2 * zs l ^ 2 / 2 +
        B₁ * l * Real.sin (η * zs l)) (B₁ * Real.sin (η * zs l)) l) ∧
      deriv (deriv (fun l => κ * ω ^ 2 * zs l ^ 2 / 2 + B₁ * l * Real.sin (η * zs l))) 0 =
        -(B₁ * η) ^ 2 / (κ * ω ^ 2) := by
  have h0mem : (0:ℝ) ∈ Metric.ball (0:ℝ) ε := Metric.mem_ball_self hε
  -- differentiate the branch identity at 0
  have hF : HasDerivAt (fun l => κ * ω ^ 2 * zs l + B₁ * l * η * Real.cos (η * zs l))
      (κ * ω ^ 2 * zs' 0 + (B₁ * η * Real.cos (η * zs 0) +
        B₁ * 0 * η * (-Real.sin (η * zs 0) * (η * zs' 0)))) 0 := by
    have h1 := (hd 0 h0mem).const_mul (κ * ω ^ 2)
    have h2 := (((hasDerivAt_id (0:ℝ)).const_mul B₁).mul_const η).mul (((hd 0 h0mem).const_mul η).cos)
    convert h1.add h2 using 1
    close_convert
  have hzero : HasDerivAt (fun l => κ * ω ^ 2 * zs l + B₁ * l * η * Real.cos (η * zs l)) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with l hl using hbranch l hl
  have hval := hF.unique hzero
  simp only [h0, mul_zero, Real.cos_zero, mul_one, zero_mul, add_zero] at hval
  have hz0 : zs' 0 = -B₁ * η / (κ * ω ^ 2) := by
    rw [eq_div_iff hκω]; linear_combination hval
  have hA : HasDerivAt (fun l => B₁ * Real.sin (η * zs l)) (-(B₁ * η) ^ 2 / (κ * ω ^ 2)) 0 := by
    have := ((hd 0 h0mem).const_mul η).sin.const_mul B₁
    convert this using 1
    simp only [h0, mul_zero, Real.cos_zero, one_mul]
    rw [hz0]; field_simp
  have hB : ∀ l ∈ Metric.ball (0:ℝ) ε, HasDerivAt (fun l => κ * ω ^ 2 * zs l ^ 2 / 2 +
      B₁ * l * Real.sin (η * zs l)) (B₁ * Real.sin (η * zs l)) l := by
    intro l hl
    have h1 := (((hd l hl).pow 2).const_mul (κ * ω ^ 2)).div_const 2
    have h2 := ((hasDerivAt_id l).const_mul B₁).mul (((hd l hl).const_mul η).sin)
    have := h1.add h2
    convert this using 1
    · funext x; simp
    · have hb := hbranch l hl
      simp
      linear_combination (-(zs' l)) * hb
  refine ⟨hz0, hA, hB, ?_⟩
  have hev : deriv (fun l => κ * ω ^ 2 * zs l ^ 2 / 2 + B₁ * l * Real.sin (η * zs l)) =ᶠ[𝓝 0]
      fun l => B₁ * Real.sin (η * zs l) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with l hl using (hB l hl).deriv
  rw [hev.deriv_eq]
  exact hA.deriv

/-- E372: at `q = 0`, `V(z, λ) = κω²z²/2 + g q q_s C λ sin(ηz)` does not depend on the controller:
its derivative in `λ` vanishes for every receiver wave. -/
theorem neutral_controller_zero (κ ω g qs C η z l : ℝ) :
    HasDerivAt (fun l => κ * ω ^ 2 * z ^ 2 / 2 + g * 0 * qs * C * l * Real.sin (η * z)) 0 l := by
  simp only [mul_zero, zero_mul, add_zero]
  exact hasDerivAt_const l _

/-- E398: with `U = q_A q_B K_e(R)` and nonzero charge product, the radial force `−∂_R U` is
`k_e q_A q_B/R²` exactly when `K_e′(R) = −k_e/R²`. -/
theorem radial_comparison {qA qB ke R Kd : ℝ} (hq : qA * qB ≠ 0) :
    -(qA * qB * Kd) = ke * qA * qB / R ^ 2 ↔ Kd = -ke / R ^ 2 := by
  constructor
  · intro h
    have e : ke * qA * qB / R ^ 2 = qA * qB * (ke / R ^ 2) := by ring
    have h2 : qA * qB * Kd = qA * qB * (-ke / R ^ 2) := by
      rw [e] at h; rw [neg_div, mul_neg]; linarith
    exact mul_left_cancel₀ hq h2
  · intro h; rw [h]; ring

/-! ## T · connections (T274-297) and search reach (T347-352) -/

/-- T294-295: with `Π_± = (1 ± N)/2` and a unit vector `u` (`u†u = 1`), `u†Π_± u = (1 ± h)/2`
with `h = u†Nu`.  This step uses only linearity and `u†u = 1`; that `N` is Hermitian with
`N² = 1` (so that `Π_±` are complementary projectors) is not needed for it. -/
theorem projector_expectation {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ)
    (hu : star u ⬝ᵥ u = 1) :
    star u ⬝ᵥ (((1:ℂ) / 2) • (1 + N)).mulVec u = (1 + star u ⬝ᵥ N.mulVec u) / 2 ∧
      star u ⬝ᵥ (((1:ℂ) / 2) • (1 - N)).mulVec u = (1 - star u ⬝ᵥ N.mulVec u) / 2 := by
  constructor
  · rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_add, hu, smul_eq_mul]
    ring
  · rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_sub, hu, smul_eq_mul]
    ring

/-- T294-295: given the two expectations `u†Π_± u = (1 ± h)/2` (real `h`, as for Hermitian `N`),
the complete-analyser weight `|F|²(|a₊|² u†Π₊u + |a₋|² u†Π₋u)` is
`|F|²[|a₊|²(1+h) + |a₋|²(1−h)]/2`. -/
theorem hd_weight (F aplus aminus h : ℝ) :
    F ^ 2 * (aplus ^ 2 * ((1 + h) / 2) + aminus ^ 2 * ((1 - h) / 2)) =
      F ^ 2 * (aplus ^ 2 * (1 + h) + aminus ^ 2 * (1 - h)) / 2 := by ring

/-- T274: "At fixed external histories the free actions depend on their own `x_s`, and
`∂_{x_t} R_s = 0` for `t ≠ s`": a reading that factors through the `s`-th coordinate has zero
derivative in the direction of any other coordinate. -/
theorem zero_mixed_derivative {ι : Type*} [DecidableEq ι] (R : ℝ → ℝ) (s t : ι)
    (hst : t ≠ s) (x : ι → ℝ) :
    HasDerivAt (fun r => R (Function.update x t r s)) 0 (x t) := by
  simp only [Function.update_of_ne hst.symm]
  exact hasDerivAt_const _ _

/-- `T.REACH`, T352; D2 `empty_signal`: empty true support (production rate zero everywhere) gives
exactly zero expected signal at every exposure. -/
theorem empty_signal {Z : Type*} [MeasurableSpace Z] (μZ : Measure Z) (rprod B Psurv acc eff Ri : Z → ℝ)
    (h : ∀ ζ, rprod ζ = 0) (X : ℝ) :
    X * ∫ ζ, rprod ζ * B ζ * Psurv ζ * acc ζ * eff ζ * Ri ζ ∂μZ = 0 := by
  simp [h]

/-- `T.REACH`, T352; D2 `no_uniform_exposure`: if attainable detectable rates come arbitrarily
close to zero, no finite exposure guarantees an expected signal `s > 0`. -/
theorem no_uniform_exposure (rates : Set ℝ) (s : ℝ) (hs : 0 < s)
    (h : ∀ ε > 0, ∃ r ∈ rates, 0 ≤ r ∧ r < ε) : ∀ X : ℝ, 0 ≤ X → ∃ r ∈ rates, X * r < s := by
  intro X hX
  obtain ⟨r, hr, hr0, hrε⟩ := h (s / (X + 1)) (by positivity)
  refine ⟨r, hr, ?_⟩
  have : X * r ≤ (X + 1) * r := by nlinarith
  calc X * r ≤ (X + 1) * r := this
    _ < (X + 1) * (s / (X + 1)) := by apply mul_lt_mul_of_pos_left hrε; linarith
    _ = s := by field_simp

/-- `T.REACH`, T352: for a zero-count, zero-background Poisson model with detectable rate
`r > 0`, the probability of no count at exposure `X` is `e^{−rX}`, and it is at most `0.1`
exactly when `X ≥ −ln(0.1)/r`. -/
theorem poisson_x90 {r : ℝ} (hr : 0 < r) (X : ℝ) :
    Real.exp (-(r * X)) ≤ 1 / 10 ↔ -Real.log (1 / 10) / r ≤ X := by
  rw [div_le_iff₀ hr, ← Real.log_le_log_iff (Real.exp_pos _) (by norm_num), Real.log_exp]
  constructor <;> intro h <;> linarith

end Patterns.Analysis.Receivers

/-! ## Axiom audit -/

#print axioms Patterns.Analysis.Receivers.proper_time_derivative
#print axioms Patterns.Analysis.Receivers.fixed_action_elimination
#print axioms Patterns.Analysis.Receivers.centre_momentum_force
#print axioms Patterns.Analysis.Receivers.monopole_release
#print axioms Patterns.Analysis.Receivers.tidal_differential
#print axioms Patterns.Analysis.Receivers.cycle_mean
#print axioms Patterns.Analysis.Receivers.carried_residual
#print axioms Patterns.Analysis.Receivers.stroke_energy_identity
#print axioms Patterns.Analysis.Receivers.ec_pulse_work_identity
#print axioms Patterns.Analysis.Receivers.receiver_force_image
#print axioms Patterns.Analysis.Receivers.receiver_power
#print axioms Patterns.Analysis.Receivers.receiver_centre_fixed_controls
#print axioms Patterns.Analysis.Receivers.stationary_receiver
#print axioms Patterns.Analysis.Receivers.neutral_controller_zero
#print axioms Patterns.Analysis.Receivers.radial_comparison
#print axioms Patterns.Analysis.Receivers.projector_expectation
#print axioms Patterns.Analysis.Receivers.hd_weight
#print axioms Patterns.Analysis.Receivers.zero_mixed_derivative
#print axioms Patterns.Analysis.Receivers.empty_signal
#print axioms Patterns.Analysis.Receivers.no_uniform_exposure
#print axioms Patterns.Analysis.Receivers.poisson_x90
