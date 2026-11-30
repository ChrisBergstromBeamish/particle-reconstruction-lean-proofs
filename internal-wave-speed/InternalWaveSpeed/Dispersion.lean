import Patterns.Analysis.Electric
import Patterns.Analysis.Colour
import Patterns.Finite.Flavour

/-!
# SPEED-1. Angular frequencies on the seven spaces

HINT, 30 November 2026, msg_860 (passage locator, no ruling ID supplied):
"Yeah, what sets the length and frequency of an internal wave? My intuition is that the wave is vibrating at a speed of C, but this is just a guess."

Each calculation uses one registered internal ruler and clock. The separated wave equation
is a named hypothesis of the selected Form.
-/

namespace InternalWaveSpeed

open Real

/-- SPEED-C, HINT (msg_860), tested as a named hypothesis. -/
def SpeedC (v C : ℝ) : Prop := v = C

/-- One index on one space. For gravity, F is the frozen factor 1 + λh > 0. -/
inductive Mode
  | electric (n : ℕ+)
  | colour (k : ℤ)
  | flavour (n : ℕ+)
  | spin (degree : ℕ)
  | inertia (n : ℕ+)
  | gravity (n : ℕ+) (F : ℝ)
  | chargeCoupling (n : ℕ+)

/-- Dimensionless square root of the spatial eigenvalue. UNTRACED physical selections:
Q P1–P4, CC-P01/02, F P1–P3, round spin Form, IP1/2/4, GP2–4, EQP2. -/
noncomputable def Mode.factor : Mode → ℝ
  | .electric n | .flavour n => n * π
  | .colour k => |(k : ℝ) + 1 / 2|
  | .spin l => √((l : ℝ) * (l + 2))
  | .inertia n | .chargeCoupling n => n
  | .gravity n F => n * √F

/-- DERIVED on the spectrum of the selected Form. -/
theorem factor_nonneg (i : Mode) : 0 ≤ i.factor := by
  cases i <;> simp only [Mode.factor] <;> positivity

/-- Eigenvalue of the dimensionless spatial operator, before taking its square root. -/
noncomputable def Mode.eigenvalue : Mode → ℝ
  | .electric n | .flavour n => (n * π) ^ 2
  | .colour k => ((k : ℝ) + 1 / 2) ^ 2
  | .spin l => (l : ℝ) * (l + 2)
  | .inertia n | .chargeCoupling n => (n : ℝ) ^ 2
  | .gravity n F => (n : ℝ) ^ 2 * F

/-- GP2 restricts the frozen receiver to positive metric factor (UNTRACED).
The other mode types already carry their index domains. -/
def Mode.domain : Mode → Prop
  | .gravity _ F => 0 < F
  | _ => True

/-- DERIVED. Squaring the table recovers each spatial eigenvalue on its domain. -/
theorem factor_sq (i : Mode) (hd : i.domain) : i.factor ^ 2 = i.eigenvalue := by
  cases i with
  | spin l => exact Real.sq_sqrt (by positivity)
  | gravity n F =>
    change 0 < F at hd
    simp only [Mode.factor, Mode.eigenvalue, mul_pow, Real.sq_sqrt hd.le]
  | colour k => exact sq_abs _
  | _ => rfl

/-- The separated wave equation in physical length units. On spin the physical ruler
requires SIZE-S, Ω = v/a. The Form and the physical ruler are UNTRACED. -/
def Dispersion (i : Mode) (v r ω : ℝ) : Prop :=
  i.domain ∧ ω ^ 2 = v ^ 2 * i.eigenvalue / r ^ 2

/-- A. The nonnegative root for every index on all seven Forms (UNTRACED selections). -/
theorem frequency (i : Mode) {v r ω : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hω : 0 ≤ ω) (hForm : Dispersion i v r ω) :
    ω = i.factor * v / r := by
  have he : ω ^ 2 = (i.factor * v / r) ^ 2 := by
    rw [hForm.2, div_pow, mul_pow, factor_sq i hForm.1, mul_comm (v ^ 2)]
  have h := congrArg Real.sqrt he
  rwa [Real.sqrt_sq hω, Real.sqrt_sq (div_nonneg (mul_nonneg (factor_nonneg i) hv.le) hr.le)] at h

/-- SPEED-C (HINT), on the same Form and clock as frequency. -/
theorem frequency_speedC (i : Mode) {v C r ω : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hω : 0 ≤ ω) (hForm : Dispersion i v r ω) (hSpeed : SpeedC v C) :
    ω = i.factor * C / r := hSpeed ▸ frequency i hv hr hω hForm

/-- A,E. An indexed frequency fixes the size at known C and conversely.
SPEED-C: HINT. Form: UNTRACED. -/
theorem indexed_inverses (i : Mode) {v C r ω : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hω : 0 < ω) (hi : 0 < i.factor) (hForm : Dispersion i v r ω) (hSpeed : SpeedC v C) :
    r = i.factor * C / ω ∧ C = ω * r / i.factor := by
  have he := (eq_div_iff hr.ne').mp (frequency_speedC i hv hr hω.le hForm hSpeed)
  constructor
  · apply (eq_div_iff hω.ne').2
    simpa only [mul_comm r ω] using he
  · apply (eq_div_iff hi.ne').2
    simpa only [mul_comm C i.factor] using he.symm

/-- The published electric and colour frequencies agree with the spectral table.
DERIVED on the two Forms. -/
theorem published_rates (n : ℕ+) (k : ℤ) (v r : ℝ) :
    Patterns.Analysis.Electric.om v r n = (Mode.electric n).factor * v / r ∧
    Patterns.Analysis.Colour.om (v / r) k = (Mode.colour k).factor * v / r := by
  constructor
  · rfl
  · unfold Patterns.Analysis.Colour.om Mode.factor
    ring

/-- A. Colour uses ν = v/a. Spin specifies Ω on a unit sphere. Under SPEED-C (HINT) its
effective radius is C/Ω. A physical spin ruler requires SIZE-S (UNTRACED). -/
theorem rate_radius {rate v r C : ℝ} (hr : 0 < r) (hRate : 0 < rate)
    (hScale : rate = v / r) (hSpeed : SpeedC v C) : r = C / rate := by
  rw [show v = C from hSpeed] at hScale
  apply (eq_div_iff hRate.ne').2
  rw [mul_comm]
  exact (eq_div_iff hr.ne').mp hScale

/-- C. The four evaluated windows give an attained endpoint for flavour length. Here
cNs is C in length per ns. WINDOWS/MX-P05: IMPORT. MX-P06 and Form: UNTRACED. SPEED-C: HINT. -/
theorem flavour_window_size {cNs L : ℝ} (hc : 0 < cNs) (hL : 0 < L)
    (hWindows : Patterns.Finite.Flavour.passes (π * cNs / L)) :
    π * cNs / (5087 / 960) ≤ L ∧
    Patterns.Finite.Flavour.passes (π * cNs / (π * cNs / (5087 / 960))) := by
  have hm := Patterns.Finite.Flavour.exact_maximum
  constructor
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5087 / 960)).2
    simpa only [mul_comm L] using (div_le_iff₀ hL).mp (hm.2 _ hWindows)
  · convert hm.1 using 1
    field_simp

end InternalWaveSpeed
