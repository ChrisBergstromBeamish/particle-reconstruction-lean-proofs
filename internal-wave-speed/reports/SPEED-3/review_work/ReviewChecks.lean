import InternalWaveSpeed.SpeedFix

/-!
# SPEED-3 independent review checks (Claude reviewer, Iron Man protocol, 30 November 2026)

Mathematics only. Each check re-derives or probes a SPEED-3 statement by a separate route.
R1. Joint dilation of speed and size preserves every Form's frequency relation.
R2. Hence any premise that reads only own-clock frequencies holds at doubled speeds.
R3. The PDE conjunct of `WholeWaveEquation` alone is idle: the zero wave satisfies it
    at electric coefficient 2C, where `OneSpeedProduct` fails.
R4. The external block of PRODUCT (coefficient C²) gives the IP3 clock relation and the
    centre equations of inertia §M (2) for a product mode, at any internal coefficient.
R5. A ceiling v_s ≤ C (one reading of msg_872, HINT) excludes 2C but does not force C:
    the frozen ledger admits every speed C/2 at the same C.
-/

namespace SpeedThreeReview

open Real InternalWaveSpeed InternalWaveSpeed.SpeedFix Quarks.Core.Evidence

/-- R1. Joint dilation of speed and size, for every Form. -/
theorem dispersion_dilate (i : Mode) (v r ω : ℝ) {d : ℝ} (hd : 0 < d) :
    Dispersion i (d * v) (d * r) ω ↔ Dispersion i v r ω := by
  unfold Dispersion
  apply and_congr_right
  intro _
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
  rw [mul_pow, mul_pow, mul_assoc, mul_div_mul_left _ _ hd2]

/-- R2. A premise P on the indexed frequencies alone, with the Forms, holds again at
twice every speed and twice every size. -/
theorem frequency_premise_not_forcing (P : (Mode → ℝ) → Prop) (ω : Mode → ℝ) (hP : P ω)
    (v r : Store → ℝ)
    (hForm : ∀ i : Mode, i.domain → Dispersion i (v (space i)) (r (space i)) (ω i)) :
    P ω ∧ ∀ i : Mode, i.domain →
      Dispersion i (2 * v (space i)) (2 * r (space i)) (ω i) :=
  ⟨hP, fun i hi => (dispersion_dilate i _ _ _ (by norm_num)).2 (hForm i hi)⟩

/-- R3. The PDE conjunct of `WholeWaveEquation`, for the zero wave, at electric coefficient
2C, with any `lap` sending zero to zero; and `OneSpeedProduct` fails there. -/
theorem pde_conjunct_idle {K : Store → Type*} {C : ℝ} (hC : 0 < C)
    (lap : (s : Store) → (K s → ℝ) → K s → ℝ) (hlin : ∀ s z, lap s (fun _ => 0) z = 0) :
    (∀ (t : ℝ) (x : Fin 3 → ℝ) (u : (s : Store) → K s),
      iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) t =
        C ^ 2 * (∑ j : Fin 3, iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) (x j)) +
        ∑ s, electricDouble C s ^ 2 * lap s (fun _ => (0 : ℝ)) (u s)) ∧
    ¬ OneSpeedProduct C (electricDouble C) := by
  refine ⟨fun t x u => ?_, (separate_forms_not_forced hC).2.2⟩
  simp [hlin]

/-- R4. Product mode exp(i(kx − Ωt))·φ with Ω² = C²k² + w², w > 0 its own-clock rate.
Group velocity V = C²k/Ω, clock q = w/Ω. -/
theorem external_block_gives_clock {C k Ω w s : ℝ} (hC : 0 < C) (hΩ : 0 < Ω) (hw : 0 < w)
    (hdisp : Ω ^ 2 = C ^ 2 * k ^ 2 + w ^ 2) :
    (w / Ω) ^ 2 = 1 - (C ^ 2 * k / Ω) ^ 2 / C ^ 2 ∧
    Ω - k * (C ^ 2 * k / Ω) = (w / Ω) * w ∧
    (s * Ω) * (w / Ω) = s * w ∧
    s * k = (s * w) * (C ^ 2 * k / Ω) / (C ^ 2 * (w / Ω)) ∧
    s * Ω - (s * k) * (C ^ 2 * k / Ω) = s * ((w / Ω) * w) := by
  have hC0 : C ≠ 0 := hC.ne'
  have hΩ0 : Ω ≠ 0 := hΩ.ne'
  have hw0 : w ≠ 0 := hw.ne'
  have h1 : (w / Ω) ^ 2 = 1 - (C ^ 2 * k / Ω) ^ 2 / C ^ 2 := by
    field_simp
    linear_combination (-1 : ℝ) * hdisp
  have h2 : Ω - k * (C ^ 2 * k / Ω) = (w / Ω) * w := by
    field_simp
    linear_combination hdisp
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · rw [← h2]
    ring

/-- R5. The ceiling reading excludes 2C on every space, and the ledger meets it at C/2. -/
theorem ceiling_excludes_two_not_forces {C : ℝ} (hC : 0 < C) :
    (∀ p : Extension, (∀ s, p.speed s ≤ C) → ∀ s, p.speed s ≠ 2 * C) ∧
    ∃ p, OnFile C p ∧ ∀ s, p.speed s = C / 2 := by
  constructor
  · intro p hp s h
    have := hp s
    rw [h] at this
    linarith
  · obtain ⟨p, _, hp, _, _, hs⟩ := ledger_two_speeds hC
    refine ⟨p.dilate (1 / 2), dilate_onFile hp _, fun s => ?_⟩
    rw [((dilate_readings p (by norm_num : (0 : ℝ) < 1 / 2)).1 s).2, (hs s).1]
    ring

end SpeedThreeReview

#print axioms SpeedThreeReview.dispersion_dilate
#print axioms SpeedThreeReview.frequency_premise_not_forcing
#print axioms SpeedThreeReview.pde_conjunct_idle
#print axioms SpeedThreeReview.external_block_gives_clock
#print axioms SpeedThreeReview.ceiling_excludes_two_not_forces
#print axioms InternalWaveSpeed.SpeedFix.tagged_pair_iff
#print axioms InternalWaveSpeed.SpeedFix.line_and_circle_inverses
#print axioms InternalWaveSpeed.SpeedFix.pair_tests
#print axioms InternalWaveSpeed.SpeedFix.pair_bounds
#print axioms InternalWaveSpeed.SpeedFix.dilate_onFile
#print axioms InternalWaveSpeed.SpeedFix.dilate_readings
#print axioms InternalWaveSpeed.SpeedFix.onFile_any_tagged_size
#print axioms InternalWaveSpeed.SpeedFix.onFile_no_tagged_pair
#print axioms InternalWaveSpeed.SpeedFix.ledger_forms
#print axioms InternalWaveSpeed.SpeedFix.ledger_two_speeds
#print axioms InternalWaveSpeed.SpeedFix.one_speed_product_iff
#print axioms InternalWaveSpeed.SpeedFix.whole_equation_forces
#print axioms InternalWaveSpeed.SpeedFix.separate_forms_any_speed
#print axioms InternalWaveSpeed.SpeedFix.separate_forms_not_forced
#print axioms InternalWaveSpeed.SpeedFix.moving_consistency
#print axioms InternalWaveSpeed.SpeedFix.moving_family
#print axioms InternalWaveSpeed.SpeedFix.moving_two_speeds
#print axioms InternalWaveSpeed.SpeedFix.whole_centre_account
#print axioms InternalWaveSpeed.SpeedFix.coefficient_norm
#print axioms InternalWaveSpeed.SpeedFix.update_keeps_step
#print axioms InternalWaveSpeed.SpeedFix.same_frequency_any_speed
#print axioms InternalWaveSpeed.SpeedFix.all_times_countermodels
