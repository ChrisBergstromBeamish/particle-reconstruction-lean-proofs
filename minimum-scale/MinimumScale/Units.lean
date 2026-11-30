import Patterns.Finite.Historical
import InternalWaveSpeed.Dispersion

/-!
# The action, speed and vibration anchors

HINT, msg_864, 30 November 2026: "So, you're looking at the scale."
The 7 November ruling fixes the action scale by Planck calibration. All three
unit coordinates below are positive. The mode index and its clock are registered.
-/

namespace MinimumScale.Units

@[ext] structure Triple where
  length : ℝ
  time : ℝ
  energy : ℝ
  length_pos : 0 < length
  time_pos : 0 < time
  energy_pos : 0 < energy

/-- The two forward readings, in one fixed system of reference units. -/
def Triple.Agrees (u : Triple) (s C : ℝ) : Prop :=
  u.energy * u.time = s ∧ u.length / u.time = C

/-- Use a freely specified positive reference length. -/
noncomputable def atLength (s C L : ℝ) (hs : 0 < s) (hc : 0 < C) (hL : 0 < L) : Triple :=
  ⟨L, L / C, s * C / L, hL, div_pos hL hc, div_pos (mul_pos hs hc) hL⟩

theorem atLength_agrees {s C L : ℝ} (hs : 0 < s) (hc : 0 < C) (hL : 0 < L) :
    (atLength s C L hs hc hL).Agrees s C := by
  change s * C / L * (L / C) = s ∧ L / (L / C) = C
  constructor <;> field_simp

/-- Exact solution of both observations, in both directions. -/
theorem classify (u : Triple) {s C : ℝ} (hs : 0 < s) (hc : 0 < C) :
    u.Agrees s C ↔ u = atLength s C u.length hs hc u.length_pos := by
  constructor
  · rintro ⟨hET, hLT⟩
    have hL := (div_eq_iff u.time_pos.ne').mp hLT
    apply Triple.ext
    · rfl
    · change u.time = u.length / C
      apply (eq_div_iff hc.ne').mpr
      linarith
    · change u.energy = s * C / u.length
      apply (eq_div_iff u.length_pos.ne').mpr
      rw [hL, ← hET]
      ring
  · intro h
    have hh := atLength_agrees hs hc u.length_pos
    rwa [← h] at hh

/-- Every agreeing triple has a partner at *each* positive length multiplier. -/
theorem scale_orbit (u : Triple) {s C scale : ℝ} (h : u.Agrees s C) (hscale : 0 < scale) :
    ∃ v : Triple, v.Agrees s C ∧
      v.length = scale * u.length ∧ v.time = scale * u.time ∧ v.energy = u.energy / scale := by
  refine ⟨⟨scale * u.length, scale * u.time, u.energy / scale,
    mul_pos hscale u.length_pos, mul_pos hscale u.time_pos, div_pos u.energy_pos hscale⟩, ?_, rfl, rfl, rfl⟩
  obtain ⟨ha, hv⟩ := h
  change u.energy / scale * (scale * u.time) = s ∧ (scale * u.length) / (scale * u.time) = C
  rw [← ha, ← hv]
  constructor <;> field_simp

theorem unfixed_length (u : Triple) {s C : ℝ} (h : u.Agrees s C) :
    ∃ v : Triple, v.Agrees s C ∧ u.length < v.length := by
  obtain ⟨v, hv, hl, _, _⟩ := scale_orbit u h (by norm_num : (0 : ℝ) < 2)
  exact ⟨v, hv, by rw [hl]; linarith [u.length_pos]⟩

/-- A mode is identified by its known dimensionless reading in the selected units.
For a period the factor is 2π/f. For an elementary pure-mode energy it is f. -/
inductive Reading | length | time | energy

def Reading.value : Reading → Triple → ℝ
  | .length, u => u.length
  | .time, u => u.time
  | .energy, u => u.energy

noncomputable def Reading.size : Reading → ℝ → ℝ → ℝ → ℝ → ℝ
  | .length, _, _, factor, y => y / factor
  | .time, _, C, factor, y => C * y / factor
  | .energy, s, C, factor, y => factor * s * C / y

theorem reading_inverse (r : Reading) (u : Triple) {s C f y : ℝ}
    (h : u.Agrees s C) (hf : 0 < f) (hy : y = f * r.value u) :
    u.length = r.size s C f y := by
  obtain ⟨hET, hLT⟩ := h
  have hl := (div_eq_iff u.time_pos.ne').mp hLT
  cases r <;> simp only [Reading.size, Reading.value] at *
  · rw [hy]; field_simp
  · rw [hy, hl]; field_simp
  · rw [hy, hl, ← hET]
    have he := u.energy_pos.ne'
    field_simp

/-- Existence and uniqueness for every positive measured reading, in any of the three channels. -/
theorem three_anchors (r : Reading) {s C f y : ℝ}
    (hs : 0 < s) (hc : 0 < C) (hf : 0 < f) (hy : 0 < y) :
    ∃! u : Triple, u.Agrees s C ∧ y = f * r.value u := by
  have hL : 0 < r.size s C f y := by cases r <;> simp only [Reading.size] <;> positivity
  let u := atLength s C (r.size s C f y) hs hc hL
  refine ⟨u, ⟨atLength_agrees hs hc hL, ?_⟩, ?_⟩
  · cases r <;> dsimp [u, Reading.value, Reading.size, atLength] <;> field_simp
  · rintro v ⟨hv, hread⟩
    have hlen := reading_inverse r v hv hf hread
    exact ((classify v hs hc).mp hv).trans (by simp [u, hlen])

/-- The forward factors of an actual indexed vibration on the registered common speed.
The second reading is the energy of a pure mode with known action n s. -/
theorem indexed_vibration (u : Triple) (i : InternalWaveSpeed.Mode) (n : ℕ+)
    {s C v ω : ℝ} (h : u.Agrees s C) (hv : 0 < v) (hω : 0 < ω) (hi : 0 < i.factor)
    (hf : InternalWaveSpeed.Dispersion i v u.length ω) (hc : InternalWaveSpeed.SpeedC v C) :
    2 * Real.pi / ω = (2 * Real.pi / i.factor) * u.time ∧
    (n : ℝ) * s * ω = ((n : ℝ) * i.factor) * u.energy := by
  have hr := InternalWaveSpeed.frequency_speedC i hv u.length_pos hω.le hf hc
  have hl := (div_eq_iff u.time_pos.ne').mp h.2
  have hC : 0 < C := (show v = C from hc) ▸ hv
  have ht := u.time_pos.ne'
  have hw : ω = i.factor / u.time := by
    rw [hr, hl]
    field_simp
  rw [hw, ← h.1]
  constructor <;> field_simp

/-- Millikan inverse in the historical statC, volt, second and erg conventions.
The instrument reductions identify Δ = κ sQ and S = 600π/κ. -/
theorem millikan_inverse {κ sQ Δ S : ℝ} (hκ : 0 < κ)
    (hoil : Δ = κ * sQ) (hvoltage : S = 600 * Real.pi / κ) :
    sQ = (Δ * S / 300) / (2 * Real.pi) := by
  rw [hoil, hvoltage]
  field_simp [Real.pi_ne_zero]
  ring

/-- 57 training drops with the sodium slope. The independent residuals are in
Historical.oil_holdout and Historical.lithium_slopes. Units here are 10⁻²⁷ erg s. -/
theorem millikan_training :
    let Δ := Real.sqrt ((Patterns.Finite.Historical.u Patterns.Finite.Historical.A : ℝ)^3) / 100
    1.045878715 < 0.688 * Δ / Real.pi ∧ 0.688 * Δ / Real.pi < 1.045878725 :=
  Patterns.Finite.Historical.training_sQ.2.2

/-- The historical central reduction writes h in units of 10⁻²⁷ erg s. -/
theorem millikan_action :
    (4774 : ℚ) / 1000 * (4128 / 1000) / 3 = 6569024 / 10^6 ∧
    (1.0454925 : ℝ) < 6.569024 / (2 * Real.pi) ∧
    6.569024 / (2 * Real.pi) < 1.0454935 :=
  ⟨Patterns.Finite.Historical.published_h,
    Patterns.Finite.Historical.kappa_and_published_s.2.2⟩

end MinimumScale.Units
