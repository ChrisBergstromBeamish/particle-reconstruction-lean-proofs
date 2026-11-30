import Pilot.R.Leaves
import Patterns.Analysis.Spectra

/-!
# Pilot.R.Receiver: the charge-coupling receiver images (track R, decomposition pilot, 29 November 2026)

Faithful statements and closures for `E.IMAGE.energies` (E348) and `E.EXT.witness` (E336-342). The interaction is
EQP4's (**UNTRACED**), the leaf `H_EQP4`; the receiver energy is the field energy
`H_E = ½∫[P_E²/κ_E + κ_E(c_E/R_E)²w_θ²]dμ` (E297-300, the E0 Form, **UNTRACED**) of the stated Cauchy data, computed
with agent B's certified profile normalization.
-/

open Real Set Patterns.Analysis.Spectra

namespace Pilot.R.Rec

/-- The receiver profile `h_r = √2 cos n(θ − a)` (E314). -/
noncomputable def hr (n : ℕ) (a θ : ℝ) : ℝ := Real.sqrt 2 * Real.cos (n * (θ - a))

/-- Its derivative `h_r′ = −√2 n sin n(θ − a)`. -/
noncomputable def hr' (n : ℕ) (a θ : ℝ) : ℝ := -(Real.sqrt 2 * n) * Real.sin (n * (θ - a))

lemma hr_hasDerivAt (n : ℕ) (a θ : ℝ) : HasDerivAt (hr n a) (hr' n a θ) θ := by
  have := (((hasDerivAt_id' θ).sub_const a).const_mul (n : ℝ)).cos.const_mul (Real.sqrt 2)
  unfold hr hr'
  convert this using 1
  ring

/-- E297-300: the field energy of the Cauchy data `w = z h_r`, `P_E = p h_r` (both along the receiver profile). -/
noncomputable def HE (κ c R : ℝ) (n : ℕ) (a z p : ℝ) : ℝ :=
  1 / 2 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π),
    ((p * hr n a θ) ^ 2 / κ + κ * (c / R) ^ 2 * (z * hr' n a θ) ^ 2))

lemma HE_eq (κ c R : ℝ) {n : ℕ} (hn : 0 < n) (a z p : ℝ) :
    HE κ c R n a z p = p ^ 2 / (2 * κ) + κ * (n * c / R) ^ 2 * z ^ 2 / 2 := by
  obtain ⟨h1, h2⟩ := profile_normalization hn a
  have c1 : Continuous fun θ => (p * hr n a θ) ^ 2 / κ := by unfold hr; fun_prop
  have c2 : Continuous fun θ => κ * (c / R) ^ 2 * (z * hr' n a θ) ^ 2 := by unfold hr'; fun_prop
  unfold HE
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have e1 : ∫ θ in (0:ℝ)..(2 * π), (p * hr n a θ) ^ 2 / κ =
      p ^ 2 / κ * ∫ θ in (0:ℝ)..(2 * π), (Real.sqrt 2 * Real.cos (n * (θ - a))) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; unfold hr; ring
  have e2 : ∫ θ in (0:ℝ)..(2 * π), κ * (c / R) ^ 2 * (z * hr' n a θ) ^ 2 =
      κ * (c / R) ^ 2 * z ^ 2 * ∫ θ in (0:ℝ)..(2 * π), (-(Real.sqrt 2 * n) * Real.sin (n * (θ - a))) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; unfold hr'; ring
  rw [e1, e2]
  have hpi : 0 < 2 * π := by positivity
  have h1' : ∫ θ in (0:ℝ)..(2 * π), (Real.sqrt 2 * Real.cos (n * (θ - a))) ^ 2 = 2 * π := by
    rw [one_div_mul_eq_div, div_eq_iff hpi.ne'] at h1; linarith
  have h2' : ∫ θ in (0:ℝ)..(2 * π), (-(Real.sqrt 2 * n) * Real.sin (n * (θ - a))) ^ 2 =
      2 * π * (n : ℝ) ^ 2 := by
    rw [one_div_mul_eq_div, div_eq_iff hpi.ne'] at h2; linarith
  rw [h1', h2']
  field_simp

end Pilot.R.Rec

open Pilot.R.Rec

/-- **Faithful statement of `E.EXT.witness`** (E336-342; aliases E5, E692, E820). Source: "For a fixed signed charge
`q` and nonzero `q_s`, put `f = F_z/q_s`, `K = gqλCη`. Then `f = −K cos(ηz)`. If `K ≠ 0`, every `|f| ≤ |K|` has the
explicit witnesses `z_{k,±} = (2πk ± arccos(−f/K))/η`, `w = h_r z_{k,±}`, `P_E = 0`,
`H_E = ½κ_Eω_n²z_{k,±}²`, `I_n = H_E/ω_n`. These are finite Cauchy data, prepared at a free-wave turning point and
read at application of the specified source. If `K = 0`, every such datum gives `f = 0`. With both energy and force
read in the same preparation, `B ≠ 0` gives the stronger joint relationship `(U/B)² + [F_z/(Bη)]² = 1`." With EQP4's
interaction (`H_EQP4`, **UNTRACED**), `F_z = −∂_zU` (derived), the field energy of the stated datum and
`I_n = ½κ_Eω_nz²` (E302 at the turning point), for every integer `k` and both signs. Audit (LEAN-3, M): "Lean proves
existence of one z per value; the family z_{k,+-}, the Cauchy data w = h_r z, P_E = 0 and H_E = kappa_E omega_n^2
z^2/2, I_n = H_E/omega_n are not stated." -/
def Pilot.Faithful.E_EXT_witness : Prop :=
  ∀ (g q qs lam C η κ c R a : ℝ) (n : ℕ) (U : ℝ → ℝ), 0 < η → qs ≠ 0 → 0 < n → κ ≠ 0 → 0 < c → 0 < R →
    Pilot.Leaf.H_EQP4 U g q qs lam C η →
    (∀ z, HasDerivAt U (g * q * qs * lam * C * η * Real.cos (η * z)) z) ∧
    (∀ z, -(g * q * qs * lam * C * η * Real.cos (η * z)) / qs = -(g * q * lam * C * η) * Real.cos (η * z)) ∧
    (g * q * lam * C * η ≠ 0 → ∀ f : ℝ, |f| ≤ |g * q * lam * C * η| → ∀ (k : ℤ) (s : ℝ), (s = 1 ∨ s = -1) →
      -(g * q * qs * lam * C * η *
          Real.cos (η * ((2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η))) / qs = f ∧
      (∀ θ, HasDerivAt (fun θ => (2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η * hr n a θ)
        ((2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η * hr' n a θ) θ) ∧
      HE κ c R n a ((2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η) 0 =
        κ * (n * c / R) ^ 2 * ((2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η) ^ 2 / 2 ∧
      κ * (n * c / R) * ((2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η) ^ 2 / 2 =
        HE κ c R n a ((2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η) 0 / (n * c / R)) ∧
    (g * q * lam * C * η = 0 → ∀ z, -(g * q * qs * lam * C * η * Real.cos (η * z)) / qs = 0) ∧
    (g * q * qs * lam * C ≠ 0 → ∀ z, (U z / (g * q * qs * lam * C)) ^ 2 +
      (-(g * q * qs * lam * C * η * Real.cos (η * z)) / (g * q * qs * lam * C * η)) ^ 2 = 1)

theorem Pilot.Closed.E_EXT_witness : Pilot.Faithful.E_EXT_witness := by
  intro g q qs lam C η κ c R a n U hη hqs hn hκ hc hR hU
  have hd : ∀ z, HasDerivAt U (g * q * qs * lam * C * η * Real.cos (η * z)) z := by
    intro z
    have := (((hasDerivAt_id' z).const_mul η).sin).const_mul (g * q * qs * lam * C)
    have hfun : U = fun z => g * q * qs * lam * C * Real.sin (η * z) := funext hU
    rw [hfun]
    convert this using 1; ring
  refine ⟨hd, fun z => by field_simp, fun hK f hf k s hs => ⟨?_, fun θ => (hr_hasDerivAt n a θ).const_mul _,
    by rw [HE_eq κ c R hn]; ring, ?_⟩, fun hK z => ?_, fun hB z => ?_⟩
  · have hfK : -1 ≤ -f / (g * q * lam * C * η) ∧ -f / (g * q * lam * C * η) ≤ 1 := by
      have hpos : 0 < |g * q * lam * C * η| := abs_pos.2 hK
      have : |(-f) / (g * q * lam * C * η)| ≤ 1 := by
        rw [abs_div, abs_neg, div_le_one hpos]; exact hf
      exact abs_le.1 this
    have hcos : Real.cos (η * ((2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η)) =
        -f / (g * q * lam * C * η) := by
      rw [show η * ((2 * π * k + s * Real.arccos (-f / (g * q * lam * C * η))) / η) =
        s * Real.arccos (-f / (g * q * lam * C * η)) + k * (2 * π) by field_simp; ring,
        Real.cos_add_int_mul_two_pi]
      rcases hs with rfl | rfl
      · rw [one_mul, Real.cos_arccos hfK.1 hfK.2]
      · rw [neg_one_mul, Real.cos_neg, Real.cos_arccos hfK.1 hfK.2]
    have hK' : g * q * lam * C ≠ 0 := fun h => hK (by rw [h, zero_mul])
    rw [hcos]
    have hηne : η ≠ 0 := hη.ne'
    rw [show -(g * q * qs * lam * C * η * (-f / (g * q * lam * C * η))) / qs =
      g * q * lam * C * f / (g * q * lam * C) by field_simp]
    exact mul_div_cancel_left₀ f hK'
  · rw [HE_eq κ c R hn]
    have : (0:ℝ) < n * c / R := by positivity
    field_simp; ring
  · rw [show g * q * qs * lam * C * η = qs * (g * q * lam * C * η) by ring, hK]; simp
  · have hηne : η ≠ 0 := hη.ne'
    have e1 : U z / (g * q * qs * lam * C) = Real.sin (η * z) := by
      rw [hU z]; exact mul_div_cancel_left₀ _ hB
    have e2 : -(g * q * qs * lam * C * η * Real.cos (η * z)) / (g * q * qs * lam * C * η) =
        -Real.cos (η * z) := by
      rw [neg_div, mul_div_cancel_left₀ _ (mul_ne_zero hB hηne)]
    rw [e1, e2, neg_sq]
    exact Real.sin_sq_add_cos_sq _

/-- **Faithful statement of `E.IMAGE.energies`** (E348). Source: "At fixed `q, q_s, λ, C ≠ 0`, the three angles
`0, π/2, π` give `F_z = −Bη, 0, +Bη`. Their turning-point receiver energies are `0, κ_Eω_n²π²/(8η²),
κ_Eω_n²π²/(2η²)`. Equal *free receiver energy* also permits different responses. Set `A = π/η` and vary the phase
of the same harmonic to obtain `z = 0, π/(2η), π/η`. The conjugate momenta then differ, and all three preparations
have `H_E = κ_Eω_n²A²/2`." With EQP4 (`H_EQP4`, **UNTRACED**), `F_z = −∂_zU`; the turning-point data
`w = h_r z, P_E = 0`; the free harmonic `w = Ah cos(ω_nt + φ)` read at `t = 0` (`z = A cos φ`,
`p = −κ_EAω_n sin φ`); and the field energy of each datum. Audit (LEAN-3, M): "Docstring says "at equal free energy";
the statement has no energy. Turning-point energies 0, k w^2 pi^2/(8 eta^2), k w^2 pi^2/(2 eta^2) and the A = pi/eta
equal-energy family are unproved." -/
def Pilot.Faithful.E_IMAGE_energies : Prop :=
  ∀ (g q qs lam C η κ c R a : ℝ) (n : ℕ) (U : ℝ → ℝ), 0 < η → 0 < n → κ ≠ 0 → 0 < c → 0 < R →
    g * q * qs * lam * C ≠ 0 → Pilot.Leaf.H_EQP4 U g q qs lam C η →
    (∀ z, HasDerivAt U (g * q * qs * lam * C * η * Real.cos (η * z)) z) ∧
    -(g * q * qs * lam * C * η * Real.cos (η * 0)) = -(g * q * qs * lam * C * η) ∧
    -(g * q * qs * lam * C * η * Real.cos (η * (π / (2 * η)))) = 0 ∧
    -(g * q * qs * lam * C * η * Real.cos (η * (π / η))) = g * q * qs * lam * C * η ∧
    HE κ c R n a 0 0 = 0 ∧
    HE κ c R n a (π / (2 * η)) 0 = κ * (n * c / R) ^ 2 * π ^ 2 / (8 * η ^ 2) ∧
    HE κ c R n a (π / η) 0 = κ * (n * c / R) ^ 2 * π ^ 2 / (2 * η ^ 2) ∧
    (∀ φ : ℝ, HE κ c R n a (π / η * Real.cos φ) (-κ * (π / η) * (n * c / R) * Real.sin φ) =
      κ * (n * c / R) ^ 2 * (π / η) ^ 2 / 2) ∧
    π / η * Real.cos (π / 2) = 0 ∧ π / η * Real.cos (π / 3) = π / (2 * η) ∧ π / η * Real.cos 0 = π / η ∧
    -κ * (π / η) * (n * c / R) * Real.sin (π / 2) ≠ -κ * (π / η) * (n * c / R) * Real.sin (π / 3) ∧
    -κ * (π / η) * (n * c / R) * Real.sin (π / 3) ≠ -κ * (π / η) * (n * c / R) * Real.sin 0 ∧
    -κ * (π / η) * (n * c / R) * Real.sin (π / 2) ≠ -κ * (π / η) * (n * c / R) * Real.sin 0 ∧
    -(g * q * qs * lam * C * η * Real.cos (η * 0)) ≠
      -(g * q * qs * lam * C * η * Real.cos (η * (π / (2 * η)))) ∧
    -(g * q * qs * lam * C * η * Real.cos (η * (π / (2 * η)))) ≠
      -(g * q * qs * lam * C * η * Real.cos (η * (π / η)))

theorem Pilot.Closed.E_IMAGE_energies : Pilot.Faithful.E_IMAGE_energies := by
  intro g q qs lam C η κ c R a n U hη hn hκ hc hR hB hU
  have hd : ∀ z, HasDerivAt U (g * q * qs * lam * C * η * Real.cos (η * z)) z := by
    intro z
    have := (((hasDerivAt_id' z).const_mul η).sin).const_mul (g * q * qs * lam * C)
    have hfun : U = fun z => g * q * qs * lam * C * Real.sin (η * z) := funext hU
    rw [hfun]
    convert this using 1; ring
  have hηne : η ≠ 0 := hη.ne'
  have hω : (0:ℝ) < n * c / R := by positivity
  have hpi := Real.pi_pos
  have hBη : g * q * qs * lam * C * η ≠ 0 := mul_ne_zero hB hηne
  have e2 : η * (π / (2 * η)) = π / 2 := by field_simp
  have e3 : η * (π / η) = π := by field_simp
  have s3 : Real.sin (π / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hs3 : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := by
      rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hs3p : 0 < Real.sqrt 3 / 2 := by positivity
  have hk : -κ * (π / η) * (n * c / R) ≠ 0 := by
    have : π / η ≠ 0 := div_ne_zero hpi.ne' hηne
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hκ) this) hω.ne'
  refine ⟨hd, by simp, by rw [e2, Real.cos_pi_div_two]; ring, by rw [e3, Real.cos_pi]; ring,
    by rw [HE_eq κ c R hn]; ring, by rw [HE_eq κ c R hn]; field_simp; ring,
    by rw [HE_eq κ c R hn]; field_simp; ring, fun φ => ?_, by rw [Real.cos_pi_div_two]; ring,
    by rw [Real.cos_pi_div_three]; field_simp, by rw [Real.cos_zero, mul_one], ?_, ?_, ?_, ?_, ?_⟩
  · rw [HE_eq κ c R hn]
    have h := Real.sin_sq_add_cos_sq φ
    have e : (-κ * (π / η) * (n * c / R) * Real.sin φ) ^ 2 / (2 * κ) =
        κ * (n * c / R) ^ 2 * (π / η) ^ 2 * Real.sin φ ^ 2 / 2 := by
      field_simp
    rw [e]
    linear_combination (κ * (n * c / R) ^ 2 * (π / η) ^ 2 / 2) * h
  · rw [Real.sin_pi_div_two, s3]
    intro h
    have := mul_left_cancel₀ hk h
    linarith
  · rw [s3, Real.sin_zero]
    intro h
    have := mul_left_cancel₀ hk h
    linarith
  · rw [Real.sin_pi_div_two, Real.sin_zero]
    intro h
    have := mul_left_cancel₀ hk h
    linarith
  · rw [mul_zero, Real.cos_zero, e2, Real.cos_pi_div_two]
    simpa using hBη
  · rw [e2, e3, Real.cos_pi_div_two, Real.cos_pi]
    simpa using hBη
