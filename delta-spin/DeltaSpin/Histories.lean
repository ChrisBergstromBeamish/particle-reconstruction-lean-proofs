module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

/-!
# Direction of an outgoing centre and its angular share

HINT, 28 November 2026, msg_714: "Yes, and remember that our premise that it
collapses everywhere at once and separately in each internal dimension".
HINT, 30 November 2026, msg_871: "The collapse happens on either (a) every
space, or (b) every dimension." "When we collapse at t, we also collapse at
t+1, t-1, etc." The common event and the index of the component map are kept
separate from the history time T. I03-TIME and I03-SPACE are stated with their
domains in the public page. The following are mathematical histories and
angular densities for testing what those specifications determine.
-/

@[expose] public section

namespace DeltaSpin

noncomputable section

/-- Displacements per clock step on both sides of the encounter. -/
def centre {V : Type*} [AddCommGroup V] (origin incoming outgoing : V) (T : ℤ) : V :=
  origin + if T < 0 then T • incoming else T • outgoing

/-- Each sample has a complete time series and a displacement for the next frame. -/
theorem next_centre {V : Type*} [AddCommGroup V] (o a b : V) (T : ℤ) (hT : 0 ≤ T) :
    centre o a b (T+1) - centre o a b T = b := by
  simp [centre, not_lt.mpr hT, not_lt.mpr (show 0 ≤ T+1 by omega), add_zsmul]

theorem past_centre {V : Type*} [AddCommGroup V] (o a b : V) (T : ℤ) (hT : T < 0) :
    centre o a b (T+1) - centre o a b T = a := by
  rcases (show T+1 < 0 ∨ T+1 = 0 by omega) with h | h
  · simp [centre, h, hT, add_zsmul]
  · have he : T = -1 := by omega
    simp [centre, he]

/-- A single common-event label can select correlated actions on different
types at every history time. Instantiate ι by spaces or by (space, dimension).
The two readings may have different maps and different outcome types. -/
def atEvent {ι Ω : Type*} {S : ι → Type*}
    (update : (i : ι) → Ω → ℤ → S i → S i) (ω : Ω)
    (before : (i : ι) → ℤ → S i) (i : ι) (T : ℤ) : S i :=
  update i ω T (before i T)

/-- In a two-body centre-of-momentum account every direction balances
against the opposite momentum at fixed magnitude. -/
theorem opposite_momenta {V : Type*} [AddCommGroup V] (p : V) : p + (-p) = 0 := by simp

/-- The polar direction cosine of a centre step can be prescribed on the
whole sphere; its azimuth is free. The third coordinate is the beam axis. -/
def ray (x φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (1-x^2)*Real.cos φ, Real.sqrt (1-x^2)*Real.sin φ, x]

theorem ray_geometry {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1) (φ : ℝ) :
    ray x φ 0 ^ 2 + ray x φ 1 ^ 2 + ray x φ 2 ^ 2 = 1 ∧ ray x φ 2 = x := by
  have h : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1+x by linarith)]
  change (Real.sqrt (1-x^2)*Real.cos φ)^2 + (Real.sqrt (1-x^2)*Real.sin φ)^2 + x^2 = 1 ∧ x = x
  simp only [mul_pow, Real.sq_sqrt h, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  exact ⟨by ring, trivial⟩

/-- On either index choice, one label selects every typed component at every
time. Its outgoing unit-step centre has that very label's direction cosine. -/
theorem labelled_history {ι : Type*} {S : ι → Type*}
    (update : (i : ι) → (ℝ × ℝ) → ℤ → S i → S i) (before : (i : ι) → ℤ → S i)
    (origin incoming : Fin 3 → ℝ) (x φ : ℝ) (T : ℤ) (hT : 0 ≤ T) :
    (∀ i t, atEvent update (x,φ) before i t = update i (x,φ) t (before i t)) ∧
    (centre origin incoming (ray x φ) (T+1) - centre origin incoming (ray x φ) T) 2 = x := by
  exact ⟨fun _ _ => rfl, by rw [next_centre _ _ _ _ hT]; rfl⟩

/-- A density with respect to dx, where x is the pion direction cosine. -/
def flatDensity (_ : ℝ) : ℝ := 1/2

def curvedDensity (x : ℝ) : ℝ := (1+3*x^2)/4

theorem density_positive (x : ℝ) : 0 < flatDensity x ∧ 0 < curvedDensity x := by
  dsimp [flatDensity, curvedDensity]
  constructor <;> positivity

/-- Integrate either candidate over an arbitrary bin in the same direction coordinate. -/
theorem angular_bins (a b : ℝ) :
    (∫ x in a..b, flatDensity x) = (b-a)/2 ∧
    (∫ x in a..b, curvedDensity x) = ((b+b^3)-(a+a^3))/4 := by
  constructor
  · simp [flatDensity]
    ring
  · have h₁ : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
    have h₂ : Continuous (fun x : ℝ => 3*x^2) := by fun_prop
    simp only [curvedDensity, intervalIntegral.integral_div,
      intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    norm_num
    ring

/-- These two positive weights on the very same directions give different
bin shares even after fixing the total. Their use requires no change to the
component maps or to the successor displacement attached to each direction. -/
theorem distinct_bin_shares :
    (∫ x in (-1 : ℝ)..1, flatDensity x) = 1 ∧
    (∫ x in (-1 : ℝ)..1, curvedDensity x) = 1 ∧
    (∫ x in (-(1/2) : ℝ)..(1/2), flatDensity x) = 1/2 ∧
    (∫ x in (-(1/2) : ℝ)..(1/2), curvedDensity x) = 5/16 := by
  rw [(angular_bins _ _).1, (angular_bins _ _).2,
      (angular_bins _ _).1, (angular_bins _ _).2]
  norm_num

end

end DeltaSpin
