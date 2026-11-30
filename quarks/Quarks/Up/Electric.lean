import Mathlib
import Quarks.Core.Types
import Quarks.Core.Premises
import Quarks.Up.Targets.Electric
import Patterns.Analysis.Spectra
import Patterns.Analysis.Electric
import Pilot.MA.Assembled

set_option linter.style.longLine false

/-!
# Quarks.Up.Electric (QS-03): the up quark's electric wave

The electric step of the up construction. One whole (a tagged proton, and the other reference wholes of
`III-up.md` section III-09) is prepared on the fixed-end electric interval `K_Q = [0, L]` with values in the
oriented plane. The step recovers the up shares from the transform of the whole's wave, and tests the
complete electric admission, against the frozen targets `Quarks.Up.Targets.Electric`. Each closure
`Closed.*` concludes its frozen target by name.

**The author's setup (HINT, 16 November 2026, `msg_112`, OPL-0108; no ruling ID was supplied).** "Only
afterwards do we look at it and ask whether it looks like three smaller patterns inside" and "you might see
the patterns if you take the fourier transform (or the equivalent for the internal space)." The whole is what
is prepared and read; the transform is taken afterwards. On the electric interval the equivalent of the
transform is the sine transform of the wave, and its quadratic reading is the cosine transform of the
circulation density (`III-up.md` section III-09).

**What is proved here, and on what.** Every closure is mathematics on the electric Form of
`Quarks.Core.Types.Electric` (the interval, the orientation `ε`, the free modal solution, the readings). The
Form's physical selections, electric P1-P6 (OPL-0374, OPL-0375, OPL-0146-0149), are **UNTRACED**; they are
what makes this Form the physical electric wave of a whole, and a closure's physical reading is conditional on
them by name (claims.json, `h_heads`). A closure that needs no atom for its mathematics assumes none, which
gives the strongest statement. The one closure whose frozen statement assumes an atom is UP-T02, conditional on
CU-P11 (**UNTRACED**, OPL-0237/0239), the physical whole-turn closing of a complete electric product. No
calibration enters: every reading is in the model units of section III-18 (`L = π`, `v = μ = s_* = 1`,
`α = 2/π`, `ω_n = n`) or in the explicit constants `α, v, L`; the conversion to laboratory units
(CU-P02/CU-P13, the HIST reductions, **IMPORT**) is not used by any statement of this step. Every claim also
inherits the document-level conditions of claims.json (`conditions_all`: the cumulative Part II handover
SW-II-H, U-II, not yet agreed; the author's held premises OP-G1 to OP-G8) for its physical reading; the
mathematics of no closure here uses a Part II result. The probe's laboratory form is taken by `III-up.md` from
II-geometry and I-orth; its work rate on the wave is derived here (`Lemma.probe_work_rate`).

**The word "up".** "Up" names the label that the preparation of section III-09 gives a component carrying
`2/3 s_*` (UP-N1, **UNTRACED**, with the BN-E15 dictionary reading `Q = 2/3`, **IMPORT**, comparison only). No
statement of this step uses UP-N1 or BN-E15: every statement is about circulations, energies and spectra. The
identity of the components labelled up is exported unresolved (III-09 end state); it stops at the laboratory
registration below and at the joint preparation map I-orth (4) (`III-up.md` Appendix D, D3), which QS-11
carries.

**Reuse, at its audit status.** `Patterns.Analysis.Spectra` (the certified finite-superposition readout and
the mode integrals) and `Patterns.Analysis.Electric` (the one-mode bound and the signed return), both read by
the independent audit LEAN-3 (rows V). `Pilot.Closed.signed_cosine_readout_finite_energy_goal_closed` and
`Pilot.Closed.electric_modal_identification_goal_closed` close two goals of `Patterns.Analysis.Targets` whose
statements LEAN-3 read: row Q.MOM.FE rated B (L1: the goal, and the identification of `J[g_k]` with the modal
series), and the remark that `electric_modal_identification_goal` carries the energy on `C¹` data only. The
pilot's own closures, splits and leaf proofs (track MA) are kernel-checked with standard axioms only and unread
by an independent audit, **provisional** by `PILOT_BRIEF.md` ("until then every closure of the pilot is
provisional"). The definitions of `Quarks.Core.Types.Electric` repeat the upstream definitions body for body,
so each reused theorem states the frozen target up to unfolding of definitions.

**The stop.** The laboratory-to-mode registration of the modal probe (`III-up.md` section III-09, "The
resolving operation", and Appendix D, D2): the leaf `Leaf.lab_registration` (kind R) states the missing
relationship in the wave's variables, with the registration constants. The probe's work rate on the wave
(`Lemma.probe_work_rate`) and its two-axis, two-epoch inverse (`Closed.probe_inverse_closed`) are proved.

No step here constructs, tests or uses a Collapse. No general-relativity comparison is touched: no equation
here contains an external coordinate, a metric or a clock rate of a frame.
-/

namespace Quarks.Up.Electric

open Real Quarks.Core.Types.Electric

/-! ## Definitions: the slope and the energy of the wave on the interval -/

/-- One component of the slope `u′(τ, ξ) = Σ_{n∈S} (nπ/L) cos(nπξ/L) X_n(τ)` of a finite superposition. -/
noncomputable def waveSlope (S : Finset ℕ) (a d : ℕ → ℝ) (v L : ℝ) (τ ξ : ℝ) : ℝ :=
  ∑ n ∈ S, n * π / L * cos (n * π / L * ξ) * Xc a d v L n τ

/-- The energy of the plane-valued wave on the interval at the clock reading `τ`,
`E = (α/2) ∫₀ᴸ (|u̇|² + v²|u′|²) dξ`, the energy of the quadratic action Q-02 (electric P3) as the pilot's
`Patterns.Analysis.Targets.electric_modal_identification_goal` writes it, summed over the two value axes. -/
noncomputable def waveEnergy (S : Finset ℕ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (α v L τ : ℝ) : ℝ :=
  α / 2 * (∫ x in (0:ℝ)..L, (waveDot S a₁ d₁ v L τ x ^ 2 + v ^ 2 * waveSlope S a₁ d₁ v L τ x ^ 2)) +
    α / 2 * (∫ x in (0:ℝ)..L, (waveDot S a₂ d₂ v L τ x ^ 2 + v ^ 2 * waveSlope S a₂ d₂ v L τ x ^ 2))

/-- The least energy `m` of a share list `c` on the wave, in the model units of section III-18: every wave whose
modal circulations are the shares `c_i`, placed by an injective `f` in the modes `≥ 1`, has energy at least `m`
at every clock reading. -/
def waveLeast (c : List ℝ) (m : ℝ) : Prop :=
  ∀ f : Fin c.length → ℕ, Function.Injective f → (∀ i, 1 ≤ f i) →
    ∀ a₁ a₂ d₁ d₂ : ℕ → ℝ, (∀ i, modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π (f i) = c.get i) →
      ∀ τ : ℝ, m ≤ waveEnergy (Finset.univ.image f) a₁ a₂ d₁ d₂ (2 / π) 1 π τ

/-! ## Lemmas: mathematics on the electric Form (no premise) -/

namespace Lemma

/-- A circular component in mode `n ≥ 1` carrying circulation `J` reads `J_n = J` and `E_n = n|J|` in the model
units of `III-up.md` section III-18 (`μ = 1`, `ω_n = n`). DERIVED on the electric Form. -/
theorem circle_readings (n : ℕ) (hn : 0 < n) (J φ τ : ℝ) :
    modeJ 1 (circX n J φ τ) (circV n J φ τ) = J ∧
      modeE 1 n (circX n J φ τ) (circV n J φ τ) = n * |J| := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : √(|J| / n) ^ 2 = |J| / n := Real.sq_sqrt (div_nonneg (abs_nonneg J) hn'.le)
  have hs : sense J * |J| = J := by
    unfold sense; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hs2 : sense J ^ 2 = 1 := by unfold sense; split_ifs <;> norm_num
  have h := sin_sq_add_cos_sq ((n:ℝ) * τ + φ)
  constructor
  · simp only [modeJ, eps, circX, circV]
    have e : 1 * (√(|J| / ↑n) * cos (↑n * τ + φ) * (sense J * √(|J| / ↑n) * ↑n * cos (↑n * τ + φ)) -
        sense J * √(|J| / ↑n) * sin (↑n * τ + φ) * -(√(|J| / ↑n) * ↑n * sin (↑n * τ + φ))) =
        sense J * (√(|J| / ↑n) ^ 2) * n * (sin (↑n * τ + φ) ^ 2 + cos (↑n * τ + φ) ^ 2) := by ring
    rw [e, hr, h]
    have e2 : sense J * (|J| / ↑n) * ↑n * 1 = sense J * |J| := by field_simp
    rw [e2, hs]
  · simp only [modeE, nsq, circX, circV]
    have e : 1 / 2 * ((-(√(|J| / ↑n) * ↑n * sin (↑n * τ + φ))) ^ 2 +
        (sense J * √(|J| / ↑n) * ↑n * cos (↑n * τ + φ)) ^ 2 +
        (n:ℝ) ^ 2 * ((√(|J| / ↑n) * cos (↑n * τ + φ)) ^ 2 +
          (sense J * √(|J| / ↑n) * sin (↑n * τ + φ)) ^ 2)) =
        1 / 2 * (√(|J| / ↑n) ^ 2 * (n:ℝ) ^ 2 * ((sin (↑n * τ + φ) ^ 2 + cos (↑n * τ + φ) ^ 2) +
          sense J ^ 2 * (sin (↑n * τ + φ) ^ 2 + cos (↑n * τ + φ) ^ 2))) := by ring
    rw [e, hr, h, hs2]
    field_simp
    ring

/-- The sense of a nonzero circulation reverses with the circulation. -/
theorem sense_neg (J : ℝ) (hJ : J ≠ 0) : sense (-J) = -sense J := by
  unfold sense
  rcases lt_or_gt_of_ne hJ with h | h
  · simp [show (0:ℝ) ≤ -J by linarith, show ¬ (0:ℝ) ≤ J by linarith]
  · simp [show ¬ (0:ℝ) ≤ -J by linarith, show (0:ℝ) ≤ J by linarith]

/-- The return multiplier `e^{2πiJ/s}` in the form of `Patterns.Analysis.Electric.signed_return_iff`. -/
theorem return_multiplier_eq (J s : ℝ) :
    returnMultiplier J s = Complex.exp (((2 * π * J / s : ℝ) : ℂ) * Complex.I) := by
  unfold returnMultiplier
  congr 1
  push_cast
  ring

/-- `e^{2πiJ/s} = 1` exactly when `J ∈ sℤ` (`s > 0`), from the certified
`Patterns.Analysis.Electric.signed_return_iff`. -/
theorem return_one_iff (J s : ℝ) (hs : 0 < s) :
    returnMultiplier J s = 1 ↔ ∃ m : ℤ, J = (m:ℝ) * s := by
  rw [return_multiplier_eq]; exact Patterns.Analysis.Electric.signed_return_iff J s hs

/-- A returning circulation is an integer multiple of `s`: `J/s ∈ ℤ`. -/
theorem int_of_return (J s : ℝ) (hs : 0 < s) (h : returnMultiplier J s = 1) : ∃ m : ℤ, J / s = m := by
  obtain ⟨m, hm⟩ := (return_one_iff J s hs).1 h
  exact ⟨m, by rw [hm]; field_simp⟩

/-- Persistence of one mode's cross circulation `ε(X_n, Ẋ_n)` in free evolution: its value at every clock
reading is its value at `0`. DERIVED on the free modal solution. -/
theorem cross_persist (v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L n τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L n τ =
      Xc a₁ d₁ v L n 0 * Vc a₂ d₂ v L n 0 - Xc a₂ d₂ v L n 0 * Vc a₁ d₁ v L n 0 := by
  have h := sin_sq_add_cos_sq (om v L n * τ)
  simp only [Xc, Vc, mul_zero, cos_zero, sin_zero]
  linear_combination (om v L n * (a₁ n * d₂ n - a₂ n * d₁ n)) * h

/-- The certified `Patterns.Analysis.Spectra.periodAverage_cross` in the variables of
`Quarks.Core.Types.Electric`: distinct temporal frequencies average to zero over the fundamental period. -/
theorem periodAverage_cross {v L : ℝ} (hL : 0 < L) (hv : 0 < v) (a₁ a₂ d₁ d₂ : ℕ → ℝ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    periodAverage v L
        (fun τ => Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L m τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L m τ) =
      if n = m then om v L n * (a₁ n * d₂ n - a₂ n * d₁ n) else 0 :=
  Patterns.Analysis.Spectra.periodAverage_cross hL hv a₁ a₂ d₁ d₂ hn hm

/-- The certified `Patterns.Analysis.Spectra.circulation_expand`: the antisymmetric product of the two
components of a finite superposition is the double sum of mode-pair cross circulations. -/
theorem circulation_expand (S : Finset ℕ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L τ ξ : ℝ) :
    wave S a₁ d₁ v L τ ξ * waveDot S a₂ d₂ v L τ ξ - wave S a₂ d₂ v L τ ξ * waveDot S a₁ d₁ v L τ ξ =
      ∑ n ∈ S, ∑ m ∈ S, (sin (n * π / L * ξ) * sin (m * π / L * ξ)) *
        (Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L m τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L m τ) :=
  Patterns.Analysis.Spectra.circulation_expand S a₁ a₂ d₁ d₂ v L τ ξ

/-- The cross circulation of two modes is continuous in the clock reading (`Patterns.Analysis.Spectra.cont_cross`). -/
theorem cont_cross (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (n m : ℕ) :
    Continuous (fun τ => Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L m τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L m τ) :=
  Patterns.Analysis.Spectra.cont_cross a₁ a₂ d₁ d₂ v L n m

/-- The period average is linear over a finite double sum of continuous functions. -/
theorem periodAverage_sum {v L : ℝ} (S : Finset ℕ) (g : ℕ → ℕ → ℝ) (F : ℕ → ℕ → ℝ → ℝ)
    (hF : ∀ n m, Continuous (F n m)) (c : ℝ) :
    periodAverage v L (fun τ => c * ∑ n ∈ S, ∑ m ∈ S, g n m * F n m τ) =
      c * ∑ n ∈ S, ∑ m ∈ S, g n m * periodAverage v L (F n m) := by
  have hcc : ∀ n m, Continuous fun τ => g n m * F n m τ := fun n m => continuous_const.mul (hF n m)
  unfold periodAverage
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun n _ =>
    (continuous_finsetSum S fun m _ => hcc n m).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun m _ => (hcc _ m).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro m _
  ring

/-- The modal readout `−2⟨J[w_k]⟩` in the model units of section III-18 (`L = π`, `v = 1`, `α = 2/π`) returns the
modal circulation `J_k` of the mode `k` if it is occupied and `0` otherwise: the certified
`Patterns.Analysis.Spectra.signed_cosine_readout` applied to a modal datum `P`. -/
theorem readout_model (P : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n)
    (k : ℕ) (hk : 0 < k) :
    -2 * periodAverage 1 π (weightedCirculation S P.1 P.2.1 P.2.2.1 P.2.2.2 (2 / π) 1 π k) =
      if k ∈ S then modalJ P.1 P.2.1 P.2.2.1 P.2.2.2 (2 / π) 1 π k else 0 := by
  have h : periodAverage 1 π (weightedCirculation S P.1 P.2.1 P.2.2.1 P.2.2.2 (2 / π) 1 π k) =
      -(if k ∈ S then modalJ P.1 P.2.1 P.2.2.1 P.2.2.2 (2 / π) 1 π k else 0) / 2 :=
    Patterns.Analysis.Spectra.signed_cosine_readout pi_pos one_pos S hS _ _ _ _ hk
  rw [h]
  split_ifs <;> ring

/-- The modal circulation of a prepared circle: when the preparation list `P` holds exactly one circular
component `(k, J, φ)` in mode `k`, the modal circulation of mode `k` of `prepData P` is `J` (model units). -/
theorem prep_single (P : List (ℕ × ℝ × ℝ)) (k : ℕ) (hk : 0 < k) (J φ : ℝ)
    (hP : P.filter (fun c => c.1 = k) = [(k, J, φ)]) :
    modalJ (prepData P).1 (prepData P).2.1 (prepData P).2.2.1 (prepData P).2.2.2 (2 / π) 1 π k = J := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hr : √(|J| / k) ^ 2 = |J| / k := Real.sq_sqrt (div_nonneg (abs_nonneg J) hk'.le)
  have hs : sense J * |J| = J := by
    unfold sense; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have h := sin_sq_add_cos_sq φ
  unfold modalJ prepData
  simp only [hP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, circData,
    Xc, Vc, mul_zero, cos_zero, sin_zero, om]
  have h2 : 2 / π * π / 2 = (1:ℝ) := by field_simp
  have h3 : (k:ℝ) * π * 1 / π = k := by field_simp
  have hr' : √(|J| / k) ^ 2 * k = |J| := by rw [hr]; field_simp
  rw [h2, h3]
  linear_combination (sense J * (sin φ ^ 2 + cos φ ^ 2)) * hr' + (sense J * |J|) * h + hs

/-- A finset of `c` positive naturals sums to at least `1 + 2 + ⋯ + c`: `c(c + 1) ≤ 2 Σ A`. -/
theorem finset_sum_ge (A : Finset ℕ) (hA : ∀ x ∈ A, 0 < x) :
    A.card * (A.card + 1) ≤ 2 * ∑ x ∈ A, x := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hpos : ∀ x ∈ s, 0 < x := fun x hx => hA x (Finset.mem_insert_of_mem hx)
    have ih' := ih hpos
    have hsub : s ⊆ Finset.Ico 1 a := fun x hx => Finset.mem_Ico.2 ⟨hpos x hx, hlt x hx⟩
    have hcard : s.card ≤ a - 1 := by simpa using Finset.card_le_card hsub
    have ha1 : 0 < a := hA a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    have : s.card + 1 ≤ a := by omega
    nlinarith

/-- For an injective placement `f` of shares into the modes `≥ 1`, the modes of any `c` shares sum to at least
`1 + 2 + ⋯ + c` (the counting step of the rearrangement bound of section III-09, "Least energy of a share
list"). -/
theorem placement_sum_ge {k : ℕ} (f : Fin k → ℕ) (hf : Function.Injective f) (h1 : ∀ i, 1 ≤ f i)
    (T : Finset (Fin k)) : (T.card : ℝ) * (T.card + 1) ≤ 2 * ∑ i ∈ T, (f i : ℝ) := by
  have himg := finset_sum_ge (T.image f) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact h1 i)
  rw [Finset.card_image_of_injective _ hf, Finset.sum_image (fun x _ y _ h => hf h)] at himg
  exact_mod_cast himg

/-- The sine coefficient `(2/L) ∫₀ᴸ u sin(mπξ/L)` of a finite superposition `u = Σ_{n∈S} sin(nπξ/L) X_n` is `X_m`
if the mode `m ≥ 1` is occupied and `0` otherwise (certified `Patterns.Analysis.Spectra.sine_orthogonality`). -/
theorem sine_coeff {L : ℝ} (hL : 0 < L) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (X : ℕ → ℝ) (m : ℕ)
    (hm : 0 < m) :
    2 / L * ∫ x in (0:ℝ)..L, (∑ n ∈ S, sin (n * π / L * x) * X n) * sin (m * π / L * x) =
      if m ∈ S then X m else 0 := by
  have hct : ∀ n : ℕ, Continuous fun x : ℝ => sin (n * π / L * x) * X n * sin (m * π / L * x) :=
    fun n => by fun_prop
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hct n).intervalIntegrable _ _)]
  have he : ∀ n ∈ S, ∫ x in (0:ℝ)..L, sin (n * π / L * x) * X n * sin (m * π / L * x) =
      X n * (if n = m then L / 2 else 0) := by
    intro n hn
    rw [← Patterns.Analysis.Spectra.sine_orthogonality hL (hS n hn) hm,
      ← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  rw [Finset.sum_congr rfl he]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs
  · field_simp
  · ring

/-- **The energy of one value-axis component of a finite superposition is its modal sum**, at every clock
reading: `(α/2) ∫₀ᴸ (u̇² + v²u′²) = Σ_{n∈S} (αL/4)(Ẋ_n² + ω_n² X_n²)`. Obtained from the pilot's closure
`Pilot.Closed.electric_modal_identification_goal_closed` (the energy of `C¹` fixed-end data equals its
sine-mode sum; its target statement was read by LEAN-3, which notes that it carries the energy on `C¹` data
only; the pilot's proof is kernel-checked and provisional, unread by an independent audit), with the sine
coefficients of `Lemma.sine_coeff`. This is the second route to the modal energies, through the interval
integral of the wave. DERIVED on the electric Form. -/
theorem wave_energy_modal (α v L : ℝ) (hL : 0 < L) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n)
    (a d : ℕ → ℝ) (τ : ℝ) :
    α / 2 * ∫ x in (0:ℝ)..L, (waveDot S a d v L τ x ^ 2 + v ^ 2 * waveSlope S a d v L τ x ^ 2) =
      ∑ n ∈ S, α * L / 4 * (Vc a d v L n τ ^ 2 + om v L n ^ 2 * Xc a d v L n τ ^ 2) := by
  have hder : ∀ x, HasDerivAt (fun y => wave S a d v L τ y) (waveSlope S a d v L τ x) x := by
    intro x
    unfold wave waveSlope
    exact HasDerivAt.fun_sum fun n _ =>
      ((Patterns.Analysis.Spectra.sine_mode_props hL n x).2.2).mul_const _
  have hc' : Continuous fun x => waveSlope S a d v L τ x := by unfold waveSlope; fun_prop
  have hc1 : Continuous fun x => waveDot S a d v L τ x := by unfold waveDot; fun_prop
  have h0 : wave S a d v L τ 0 = 0 := by
    unfold wave; simp
  have hLz : wave S a d v L τ L = 0 := by
    unfold wave
    exact Finset.sum_eq_zero fun n _ => by
      rw [(Patterns.Analysis.Spectra.sine_mode_props hL n 0).2.1, zero_mul]
  -- The pilot's closure, at the type written here (its own numerals' auxiliary proofs stay upstream).
  have hP : HasSum (fun n : ℕ => α * L / 4 *
        (((2 / L) * ∫ x in (0:ℝ)..L, waveDot S a d v L τ x * Real.sin (((n:ℝ) + 1) * π * x / L)) ^ 2 +
         (((n:ℝ) + 1) * π * v / L) ^ 2 *
         ((2 / L) * ∫ x in (0:ℝ)..L, wave S a d v L τ x * Real.sin (((n:ℝ) + 1) * π * x / L)) ^ 2))
      (α / 2 * ∫ x in (0:ℝ)..L, (waveDot S a d v L τ x ^ 2 + v ^ 2 * waveSlope S a d v L τ x ^ 2)) :=
    Pilot.Closed.electric_modal_identification_goal_closed L α v hL
      (fun y => wave S a d v L τ y) (fun y => waveSlope S a d v L τ y) (fun y => waveDot S a d v L τ y)
      hder hc' hc1 h0 hLz
  have harg : ∀ (n : ℕ) (x : ℝ), ((n:ℝ) + 1) * π * x / L = ((n + 1 : ℕ) : ℝ) * π / L * x := by
    intro n x; push_cast; ring
  set g : ℕ → ℝ := fun m => if m ∈ S then
    α * L / 4 * (Vc a d v L m τ ^ 2 + om v L m ^ 2 * Xc a d v L m τ ^ 2) else 0 with hg
  have hf : (fun n : ℕ => α * L / 4 *
        (((2 / L) * ∫ x in (0:ℝ)..L, waveDot S a d v L τ x * Real.sin (((n:ℝ) + 1) * π * x / L)) ^ 2 +
         (((n:ℝ) + 1) * π * v / L) ^ 2 *
         ((2 / L) * ∫ x in (0:ℝ)..L, wave S a d v L τ x * Real.sin (((n:ℝ) + 1) * π * x / L)) ^ 2)) =
      fun n => g (n + 1) := by
    funext n
    simp_rw [harg]
    unfold wave waveDot
    rw [sine_coeff hL S hS _ (n + 1) n.succ_pos, sine_coeff hL S hS _ (n + 1) n.succ_pos]
    simp only [hg]
    have hom : om v L (n + 1) = ((n:ℝ) + 1) * π * v / L := by unfold om; push_cast; ring
    split_ifs
    · rw [hom]; push_cast; ring
    · ring
  rw [hf] at hP
  have hg0 : g 0 = 0 := by
    simp only [hg]; rw [ite_eq_right (fun h => lt_irrefl 0 (hS 0 h))]
  have hsum : HasSum g (∑ m ∈ S, g m) := hasSum_sum_of_ne_finset_zero fun m hm => by
    simp only [hg]; rw [ite_eq_right hm]
  have hshift : HasSum (fun n => g (n + 1)) (∑ m ∈ S, g m) := by
    have := (hasSum_nat_add_iff' 1).mpr hsum
    simpa [hg0] using this
  rw [hP.unique hshift]
  exact Finset.sum_congr rfl fun m hm => by simp only [hg]; rw [ite_eq_left hm]

/-- The energy of the plane-valued wave is the sum of its mode energies, `E = Σ_{n∈S} E_n` with
`E_n = (μ/2)(|Ẋ_n|² + ω_n²|X_n|²)`, `μ = αL/2`, at every clock reading. DERIVED on the electric Form. -/
theorem wave_energy_eq_modes (α v L : ℝ) (hL : 0 < L) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n)
    (a₁ a₂ d₁ d₂ : ℕ → ℝ) (τ : ℝ) :
    waveEnergy S a₁ a₂ d₁ d₂ α v L τ = ∑ n ∈ S, modeE (α * L / 2) (om v L n)
      (Xc a₁ d₁ v L n τ, Xc a₂ d₂ v L n τ) (Vc a₁ d₁ v L n τ, Vc a₂ d₂ v L n τ) := by
  unfold waveEnergy
  rw [wave_energy_modal α v L hL S hS a₁ d₁ τ, wave_energy_modal α v L hL S hS a₂ d₂ τ,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp only [modeE, nsq]; ring

/-- A prepared circle is the circular component of `circX`: when the list `P` holds exactly one component
`(k, J, φ)` in mode `k`, the modal coordinate and velocity of `prepData P` in mode `k` (model units) are
`circX k J φ τ` and `circV k J φ τ` at every clock reading. -/
theorem prep_components (P : List (ℕ × ℝ × ℝ)) (k : ℕ) (J φ : ℝ)
    (hP : P.filter (fun c => c.1 = k) = [(k, J, φ)]) (τ : ℝ) :
    (Xc (prepData P).1 (prepData P).2.2.1 1 π k τ, Xc (prepData P).2.1 (prepData P).2.2.2 1 π k τ) =
        circX k J φ τ ∧
      (Vc (prepData P).1 (prepData P).2.2.1 1 π k τ, Vc (prepData P).2.1 (prepData P).2.2.2 1 π k τ) =
        circV k J φ τ := by
  have h3 : om 1 π k = k := by unfold om; field_simp
  unfold prepData
  simp only [hP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, circData,
    Xc, Vc, h3, circX, circV, Real.cos_add, Real.sin_add]
  constructor <;> ext <;> simp only [] <;> ring

/-- The mode energy of a prepared circle in mode `k` is `k|J|` (model units, `μ = αL/2 = 1`, `ω_k = k`). -/
theorem prep_mode_energy (P : List (ℕ × ℝ × ℝ)) (k : ℕ) (hk : 0 < k) (J φ : ℝ)
    (hP : P.filter (fun c => c.1 = k) = [(k, J, φ)]) (τ : ℝ) :
    modeE (2 / π * π / 2) (om 1 π k)
      (Xc (prepData P).1 (prepData P).2.2.1 1 π k τ, Xc (prepData P).2.1 (prepData P).2.2.2 1 π k τ)
      (Vc (prepData P).1 (prepData P).2.2.1 1 π k τ, Vc (prepData P).2.1 (prepData P).2.2.2 1 π k τ) =
        k * |J| := by
  obtain ⟨hX, hV⟩ := prep_components P k J φ hP τ
  rw [hX, hV, show 2 / π * π / 2 = (1:ℝ) by field_simp, show om 1 π k = k by unfold om; field_simp]
  exact (circle_readings k hk J φ τ).2

/-- **The energies of the three proton preparations on the interval.** At every clock reading the energy
`(α/2)∫₀ᴸ(|u̇|² + v²|u′|²)` of the prepared wave (model units of section III-18) is `3` for the thirds, `3/2`
for the halves and `1` for the single circle, in units `ω₁ s_*`: each preparation's energy equals its least
placement energy (`Closed.least_energies_closed`), since every component is a circle. The thirds and the halves
lie above the single circle by `2` and `1/2`. `III-up.md` section III-09 ("Least energy of a share list");
section III-18 (the energies by the modal formulas and by quadrature). DERIVED on the electric Form; its
physical reading is conditional on electric P1-P6 (UNTRACED). -/
theorem proton_wave_energies (τ : ℝ) :
    waveEnergy {1, 2, 3} (prepData [(1, 2/3, 0), (2, 2/3, π/2), (3, -1/3, π)]).1
        (prepData [(1, 2/3, 0), (2, 2/3, π/2), (3, -1/3, π)]).2.1
        (prepData [(1, 2/3, 0), (2, 2/3, π/2), (3, -1/3, π)]).2.2.1
        (prepData [(1, 2/3, 0), (2, 2/3, π/2), (3, -1/3, π)]).2.2.2 (2 / π) 1 π τ = 3 ∧
    waveEnergy {1, 2} (prepData [(1, 1/2, 0), (2, 1/2, 0)]).1 (prepData [(1, 1/2, 0), (2, 1/2, 0)]).2.1
        (prepData [(1, 1/2, 0), (2, 1/2, 0)]).2.2.1 (prepData [(1, 1/2, 0), (2, 1/2, 0)]).2.2.2
        (2 / π) 1 π τ = 3 / 2 ∧
    waveEnergy {1} (prepData [(1, 1, 0)]).1 (prepData [(1, 1, 0)]).2.1 (prepData [(1, 1, 0)]).2.2.1
        (prepData [(1, 1, 0)]).2.2.2 (2 / π) 1 π τ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wave_energy_eq_modes _ _ _ pi_pos _ (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      prep_mode_energy _ 1 one_pos _ _ rfl τ, prep_mode_energy _ 2 two_pos _ _ rfl τ,
      prep_mode_energy _ 3 three_pos _ _ rfl τ]
    norm_num [abs_of_pos, abs_of_neg]
  · rw [wave_energy_eq_modes _ _ _ pi_pos _ (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, prep_mode_energy _ 1 one_pos _ _ rfl τ,
      prep_mode_energy _ 2 two_pos _ _ rfl τ]
    norm_num [abs_of_pos]
  · rw [wave_energy_eq_modes _ _ _ pi_pos _ (by decide), Finset.sum_singleton,
      prep_mode_energy _ 1 one_pos _ _ rfl τ]
    norm_num

/-- The circulation `μ ε(X_n(τ), Ẋ_n(τ))` read at any clock reading is the modal circulation `J_n` (read at `0`):
persistence (`Lemma.cross_persist`) in the form the wave's mode energies use. -/
theorem modeJ_eq_modalJ (α v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    modeJ (α * L / 2) (Xc a₁ d₁ v L n τ, Xc a₂ d₂ v L n τ) (Vc a₁ d₁ v L n τ, Vc a₂ d₂ v L n τ) =
      modalJ a₁ a₂ d₁ d₂ α v L n := by
  unfold modeJ eps modalJ
  simp only []
  rw [cross_persist v L a₁ a₂ d₁ d₂ n τ]

/-- **Q-09 summed over the modes of a wave: `E_Q ≥ Σ_n ω_n |J_n|`** at every clock reading, for every finite
superposition with `α ≥ 0`: the energy of the wave on the interval (`Lemma.wave_energy_eq_modes`) is the sum of
its mode energies, and each mode energy bounds `ω_n |J_n|` (certified `Patterns.Analysis.Electric.mode_bound`).
`III-up.md` section III-09, "Least energy of a share list" ("Q-09 mode by mode gives `E_Q ≥ ω₁ Σ_i n_i|c_i|`");
manuscript section 2.1, equation (1). DERIVED on the electric Form. -/
theorem mode_floor_le_energy (α v L : ℝ) (hα : 0 ≤ α) (hL : 0 < L) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (τ : ℝ) :
    ∑ n ∈ S, om v L n * |modalJ a₁ a₂ d₁ d₂ α v L n| ≤ waveEnergy S a₁ a₂ d₁ d₂ α v L τ := by
  rw [wave_energy_eq_modes α v L hL S hS]
  refine Finset.sum_le_sum fun n _ => ?_
  have hb : om v L n * |modeJ (α * L / 2) (Xc a₁ d₁ v L n τ, Xc a₂ d₂ v L n τ)
      (Vc a₁ d₁ v L n τ, Vc a₂ d₂ v L n τ)| ≤ modeE (α * L / 2) (om v L n)
      (Xc a₁ d₁ v L n τ, Xc a₂ d₂ v L n τ) (Vc a₁ d₁ v L n τ, Vc a₂ d₂ v L n τ) :=
    Patterns.Analysis.Electric.mode_bound (by positivity) _ _ _
  rwa [modeJ_eq_modalJ] at hb

/-- **The placement floor bounds the energy of the wave.** In the model units of section III-18, a wave whose
modal circulations are the shares `c_i` placed by an injective `f` into the modes `≥ 1` has energy at least
`Σ_i f(i)|c_i|` at every clock reading (`Lemma.mode_floor_le_energy` with `ω_n = n`). DERIVED on the electric
Form. -/
theorem placement_floor_le_energy (c : List ℝ) (f : Fin c.length → ℕ) (hf : Function.Injective f)
    (h1 : ∀ i, 1 ≤ f i) (a₁ a₂ d₁ d₂ : ℕ → ℝ)
    (hJ : ∀ i, modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π (f i) = c.get i) (τ : ℝ) :
    ∑ i, (f i : ℝ) * |c.get i| ≤ waveEnergy (Finset.univ.image f) a₁ a₂ d₁ d₂ (2 / π) 1 π τ := by
  have hS : ∀ n ∈ Finset.univ.image f, 0 < n := fun n hn => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn; exact h1 i
  have h := mode_floor_le_energy (2 / π) 1 π (by positivity) pi_pos _ hS a₁ a₂ d₁ d₂ τ
  rw [Finset.sum_image (fun x _ y _ hxy => hf hxy)] at h
  have e : ∀ i, om 1 π (f i) * |modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π (f i)| = (f i : ℝ) * |c.get i| := by
    intro i; rw [hJ i]; unfold om; field_simp
  simpa only [e] using h

/-- **The share range, both directions** (`I-q.md`, "Shares inside one whole": the equivalence, and manuscript
section 2.1, equation (3), "the exact range"): for `|J_Q| ≤ I`, a share `c` and the rest `J_Q − c` fit the
action budget, `|c| + |J_Q − c| ≤ I`, exactly when `(J_Q − I)/2 ≤ c ≤ (J_Q + I)/2`. The frozen
`share_range_goal` states the necessity half. DERIVED (algebra). -/
theorem share_range_iff (JQ I c : ℝ) (hI : |JQ| ≤ I) :
    |c| + |JQ - c| ≤ I ↔ ((JQ - I) / 2 ≤ c ∧ c ≤ (JQ + I) / 2) := by
  constructor
  · intro h
    constructor
    · cases abs_cases c <;> cases abs_cases (JQ - c) <;> linarith
    · cases abs_cases c <;> cases abs_cases (JQ - c) <;> linarith
  · rintro ⟨h1, h2⟩
    cases abs_cases c <;> cases abs_cases (JQ - c) <;> cases abs_cases JQ <;> linarith

/-- A linearly polarized component in mode `n ≥ 1` with ordinary action `I ≥ 0` reads `J_n = 0` and
`E_n = n I` (model units). DERIVED on the electric Form. -/
theorem line_readings (n : ℕ) (hn : 0 < n) (I φ ax τ : ℝ) (hI : 0 ≤ I) :
    modeJ 1 (lineX n I φ ax τ) (lineV n I φ ax τ) = 0 ∧
      modeE 1 n (lineX n I φ ax τ) (lineV n I φ ax τ) = n * I := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hA : √(2 * I / n) ^ 2 = 2 * I / n := Real.sq_sqrt (by positivity)
  have h1 := sin_sq_add_cos_sq ((n:ℝ) * τ + φ)
  have h3 := sin_sq_add_cos_sq ax
  constructor
  · simp only [modeJ, eps, lineX, lineV]; ring
  · simp only [modeE, nsq, lineX, lineV]
    have e : 1 / 2 * ((-(√(2 * I / ↑n) * ↑n * sin (↑n * τ + φ)) * cos ax) ^ 2 +
        (-(√(2 * I / ↑n) * ↑n * sin (↑n * τ + φ)) * sin ax) ^ 2 +
        (n:ℝ) ^ 2 * ((√(2 * I / ↑n) * cos (↑n * τ + φ) * cos ax) ^ 2 +
          (√(2 * I / ↑n) * cos (↑n * τ + φ) * sin ax) ^ 2)) =
        1 / 2 * (√(2 * I / ↑n) ^ 2 * (n:ℝ) ^ 2 * (sin (↑n * τ + φ) ^ 2 + cos (↑n * τ + φ) ^ 2) *
          (sin ax ^ 2 + cos ax ^ 2)) := by ring
    rw [e, hA, h1, h3]
    field_simp

/-- **The share range is realized by waves** (`I-q.md`: "Two orthogonal circular modes of the required senses
realize the minimum action cost. A third, linearly polarized mode carries any unused action. This proves
sufficiency"). For `|J_Q| ≤ I` and every `c` in the range, the circle `c` in mode 1, the circle `J_Q − c` in
mode 2 and a linear mode 3 carrying the unused action `I − |c| − |J_Q − c| ≥ 0` give, at every clock reading,
the share `c` in mode 1, the total `J_Q` and the ordinary action `Σ E_n/ω_n = I` (model units). DERIVED on the
electric Form. -/
theorem share_range_realized (JQ I c : ℝ) (hI : |JQ| ≤ I) (hc : (JQ - I) / 2 ≤ c ∧ c ≤ (JQ + I) / 2)
    (τ : ℝ) :
    modeJ 1 (circX 1 c 0 τ) (circV 1 c 0 τ) = c ∧
      modeJ 1 (circX 1 c 0 τ) (circV 1 c 0 τ) + modeJ 1 (circX 2 (JQ - c) 0 τ) (circV 2 (JQ - c) 0 τ) +
        modeJ 1 (lineX 3 (I - |c| - |JQ - c|) 0 0 τ) (lineV 3 (I - |c| - |JQ - c|) 0 0 τ) = JQ ∧
      modeE 1 1 (circX 1 c 0 τ) (circV 1 c 0 τ) / 1 +
        modeE 1 2 (circX 2 (JQ - c) 0 τ) (circV 2 (JQ - c) 0 τ) / 2 +
        modeE 1 3 (lineX 3 (I - |c| - |JQ - c|) 0 0 τ) (lineV 3 (I - |c| - |JQ - c|) 0 0 τ) / 3 = I := by
  have hbud := (share_range_iff JQ I c hI).2 hc
  obtain ⟨j1, e1⟩ := circle_readings 1 one_pos c 0 τ
  obtain ⟨j2, e2⟩ := circle_readings 2 two_pos (JQ - c) 0 τ
  obtain ⟨j3, e3⟩ := line_readings 3 three_pos (I - |c| - |JQ - c|) 0 0 τ (by linarith)
  simp only [Nat.cast_one, Nat.cast_ofNat] at e1 e2 e3
  refine ⟨j1, ?_, ?_⟩
  · rw [j1, j2, j3]; ring
  · rw [e1, e2, e3]; ring

/-- **The action budget of a share, on the wave** (`III-up.md` section III-14, the electric row; `I-q.md`, the
budget `|j| + |J_Q − j| ≤ Σ E_n/ω_n`): for `μ ≥ 0` and positive frequencies, the circulation of mode `k` and the
circulation of the other modes together cost at most the ordinary action `Σ_n E_n/ω_n` of the whole, mode by
mode from the certified `Patterns.Analysis.Electric.mode_bound`. DERIVED on the electric Form. -/
theorem share_budget (μ : ℝ) (hμ : 0 ≤ μ) (S : Finset ℕ) (ω : ℕ → ℝ) (hω : ∀ n ∈ S, 0 < ω n)
    (X V : ℕ → ℝ × ℝ) (k : ℕ) (hk : k ∈ S) :
    |modeJ μ (X k) (V k)| + |∑ n ∈ S, modeJ μ (X n) (V n) - modeJ μ (X k) (V k)| ≤
      ∑ n ∈ S, modeE μ (ω n) (X n) (V n) / ω n := by
  have hb : ∀ n ∈ S, |modeJ μ (X n) (V n)| ≤ modeE μ (ω n) (X n) (V n) / ω n := by
    intro n hn
    have h : ω n * |modeJ μ (X n) (V n)| ≤ modeE μ (ω n) (X n) (V n) :=
      Patterns.Analysis.Electric.mode_bound hμ _ _ _
    rw [le_div_iff₀ (hω n hn)]; linarith
  rw [← Finset.add_sum_erase S _ hk, ← Finset.add_sum_erase S (fun n => modeE μ (ω n) (X n) (V n) / ω n) hk,
    add_sub_cancel_left]
  have hr : |∑ n ∈ S.erase k, modeJ μ (X n) (V n)| ≤ ∑ n ∈ S.erase k, modeE μ (ω n) (X n) (V n) / ω n :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n hn => hb n (Finset.mem_of_mem_erase hn))
  linarith [hb k hk]

/-- **The share range on the wave.** For `μ ≥ 0` and positive frequencies, the circulation `J_k` of any mode of a
finite superposition lies in `(J_Q − I)/2 ≤ J_k ≤ (J_Q + I)/2`, `J_Q = Σ_n J_n`, `I = Σ_n E_n/ω_n`: the budget
(`Lemma.share_budget`) and the range (`share_range_iff`, necessity). `III-up.md` section III-14 ("the shares of
one returning whole obey `(J_Q − I)/2 ≤ c ≤ (J_Q + I)/2`"). DERIVED on the electric Form. -/
theorem share_range_wave (μ : ℝ) (hμ : 0 ≤ μ) (S : Finset ℕ) (ω : ℕ → ℝ) (hω : ∀ n ∈ S, 0 < ω n)
    (X V : ℕ → ℝ × ℝ) (k : ℕ) (hk : k ∈ S) :
    ((∑ n ∈ S, modeJ μ (X n) (V n)) - ∑ n ∈ S, modeE μ (ω n) (X n) (V n) / ω n) / 2 ≤
        modeJ μ (X k) (V k) ∧
      modeJ μ (X k) (V k) ≤
        ((∑ n ∈ S, modeJ μ (X n) (V n)) + ∑ n ∈ S, modeE μ (ω n) (X n) (V n) / ω n) / 2 := by
  have h := share_budget μ hμ S ω hω X V k hk
  constructor
  · cases abs_cases (modeJ μ (X k) (V k)) <;>
      cases abs_cases (∑ n ∈ S, modeJ μ (X n) (V n) - modeJ μ (X k) (V k)) <;> linarith
  · cases abs_cases (modeJ μ (X k) (V k)) <;>
      cases abs_cases (∑ n ∈ S, modeJ μ (X n) (V n) - modeJ μ (X k) (V k)) <;> linarith

/-- **The probe's work rate, from the wave.** The registered sine-profile probe `F = f₀ e_a sin(nπξ/L)` does work
on the value axis `a` of a finite superposition at the rate `f₀ ∫₀ᴸ sin(nπξ/L) u̇_a dξ = f₀ L Ẋ_{n,a}/2` for an
occupied mode `n` and `0` for an absent one (sine orthogonality, `Lemma.sine_coeff`): the identity that
`Quarks.Core.Types.Electric.probeRate` writes. `III-up.md` section III-09, "The resolving operation", which
takes it from II-geometry and I-orth. DERIVED on the electric Form. -/
theorem probe_work_rate {L : ℝ} (hL : 0 < L) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (a d : ℕ → ℝ)
    (v f₀ τ : ℝ) (n : ℕ) (hn : 0 < n) :
    f₀ * ∫ x in (0:ℝ)..L, waveDot S a d v L τ x * sin (n * π / L * x) =
      if n ∈ S then probeRate f₀ L (Vc a d v L n τ) else 0 := by
  have h := sine_coeff hL S hS (fun m => Vc a d v L m τ) n hn
  unfold waveDot
  set A := ∫ x in (0:ℝ)..L, (∑ m ∈ S, sin (m * π / L * x) * Vc a d v L m τ) * sin (n * π / L * x)
    with hAdef
  have hA : A = L / 2 * (if n ∈ S then Vc a d v L n τ else 0) := by
    rw [← h]; field_simp
  rw [hA]; unfold probeRate; split_ifs <;> ring

end Lemma

/-! ## Closures: each concludes its frozen target by name

Each closure below has no hypothesis unless its frozen statement carries one. Its physical reading, that the
Form is the electric wave of the prepared whole, is conditional on electric P1-P6 (**UNTRACED**), the claim's
`h_heads`; that condition belongs to the physical identification, and the mathematics holds without it. -/

namespace Closed

/-- **UP-E1 (claim UP-E1), finite superposition.** For every finite superposition of fixed-end modes the
full-period average of the cosine moment is `⟨J[w_k]⟩ = −J_k/2`. Concluded by name from the certified
`Patterns.Analysis.Spectra.signed_cosine_readout`, not proved again. `III-up.md` section III-09, equation
(UP-E1). DERIVED mathematics on the electric Form; physical reading conditional on electric P1-P6
(UNTRACED). -/
theorem signed_cosine_readout_closed : Quarks.Up.Targets.Electric.signed_cosine_readout_goal :=
  fun _α _v _L hL hv S hS a₁ a₂ d₁ d₂ _k hk =>
    Patterns.Analysis.Spectra.signed_cosine_readout hL hv S hS a₁ a₂ d₁ d₂ hk

/-- **UP-E1 on the finite-energy domain (claim UP-E1-FE).** The same identity for every finite-energy modal
datum, the moment written as the double series of mode pairs. Concluded by name from the pilot's closure
`Pilot.Closed.signed_cosine_readout_finite_energy_goal_closed` (track MA, provisional at its audit status), not
proved again. `III-up.md` section III-09 ("For a general finite-energy wave they follow by the energy-norm
convergence"). DERIVED mathematics; physical reading conditional on electric P1-P6, P6 being the finite-energy
domain itself (UNTRACED). -/
theorem signed_cosine_readout_finite_energy_closed :
    Quarks.Up.Targets.Electric.signed_cosine_readout_finite_energy_goal :=
  Pilot.Closed.signed_cosine_readout_finite_energy_goal_closed

/-- **UP-E1, its resummed form (claim UP-E1-RS).** The period average of the circulation density of a finite
superposition is `⟨ρ_J(ξ)⟩ = (1/L) Σ_n J_n (1 − cos(2nπξ/L))`: the cross terms average to zero and each
`sin²(nπξ/L)` is `(1 − cos(2nπξ/L))/2`. `III-up.md` section III-09, (UP-E1), second identity. DERIVED on the
electric Form; physical reading conditional on electric P1-P6 (UNTRACED). -/
theorem averaged_density_closed : Quarks.Up.Targets.Electric.averaged_density_goal := by
  intro α v L hL hv S hS a₁ a₂ d₁ d₂ ξ
  have hd : density S a₁ a₂ d₁ d₂ α v L ξ = fun τ => α * ∑ n ∈ S, ∑ m ∈ S,
      (sin (n * π / L * ξ) * sin (m * π / L * ξ)) *
        (Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L m τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L m τ) := by
    funext τ; unfold density; rw [Lemma.circulation_expand]
  rw [hd, Lemma.periodAverage_sum S _ _ (fun n m => Lemma.cont_cross a₁ a₂ d₁ d₂ v L n m),
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n hn
  rw [Finset.sum_eq_single n]
  · rw [Lemma.periodAverage_cross hL hv a₁ a₂ d₁ d₂ (hS n hn) (hS n hn), ite_eq_left rfl]
    have hs : sin (n * π / L * ξ) * sin (n * π / L * ξ) = (1 - cos (2 * n * π * ξ / L)) / 2 := by
      rw [← sq, Real.sin_sq, Real.cos_sq,
        show (2:ℝ) * (n * π / L * ξ) = 2 * n * π * ξ / L by ring]
      ring
    rw [hs]
    unfold modalJ
    simp only [Xc, Vc, mul_zero, cos_zero, sin_zero]
    field_simp
    ring
  · intro m hm hmn
    rw [Lemma.periodAverage_cross hL hv a₁ a₂ d₁ d₂ (hS n hn) (hS m hm), ite_eq_right (Ne.symm hmn)]
    ring
  · intro h; exact absurd hn h

/-- **UP-O1, persistence (claim UP-O1-PERSIST).** In free evolution each mode's circulation `ε(X_n, Ẋ_n)` and
energy `|Ẋ_n|² + ω_n²|X_n|²` are constant. `III-up.md` section III-09, "Persistence, perturbation and what the
closing protects" (`J̇_n = 0`, `Ė_n = 0`). DERIVED on the free modal solution; physical reading conditional on
electric P1-P6 (UNTRACED). -/
theorem modal_persistence_closed : Quarks.Up.Targets.Electric.modal_persistence_goal := by
  intro v L a₁ a₂ d₁ d₂ n τ
  refine ⟨Lemma.cross_persist v L a₁ a₂ d₁ d₂ n τ, ?_⟩
  have h := sin_sq_add_cos_sq (om v L n * τ)
  simp only [Xc, Vc, mul_zero, cos_zero, sin_zero]
  linear_combination (om v L n ^ 2 * (a₁ n ^ 2 + d₁ n ^ 2 + a₂ n ^ 2 + d₂ n ^ 2)) * h

/-- **UP-O1, circle readings (claim UP-O1-CIRCLE).** A circular component in mode `n ≥ 1` carrying
circulation `J` reads `J_n = J` and `E_n = n|J|` (model units) at every clock reading. `III-up.md` sections
III-09 and III-22. DERIVED on the electric Form; physical reading conditional on electric P1-P6
(UNTRACED). -/
theorem circle_readings_closed : Quarks.Up.Targets.Electric.circle_readings_goal :=
  fun n hn J φ τ => Lemma.circle_readings n hn J φ τ

/-- **UP-O1, additivity (claim UP-O1-ADD).** At every clock reading the circulation of a finite superposition
is the sum of its modal circulations, `α ∫₀ᴸ ε(u, u̇) dξ = Σ_n J_n`: by the sine orthogonality
`∫₀ᴸ f_n f_m = (L/2) δ_nm` (certified `Patterns.Analysis.Spectra.sine_orthogonality`) the cross terms vanish
at every clock reading, and each diagonal term persists. Shares in distinct modes add without cross terms.
`III-up.md` sections III-09, III-14, III-33. DERIVED on the electric Form; physical reading conditional on
electric P1-P6 (UNTRACED). -/
theorem modal_additivity_closed : Quarks.Up.Targets.Electric.modal_additivity_goal := by
  intro α v L hL S hS a₁ a₂ d₁ d₂ τ
  have hct : ∀ n m : ℕ, Continuous fun ξ : ℝ => (sin (n * π / L * ξ) * sin (m * π / L * ξ)) *
      (Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L m τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L m τ) :=
    fun n m => by fun_prop
  have hI : ∫ ξ in (0:ℝ)..L, (wave S a₁ d₁ v L τ ξ * waveDot S a₂ d₂ v L τ ξ -
        wave S a₂ d₂ v L τ ξ * waveDot S a₁ d₁ v L τ ξ) =
      ∑ n ∈ S, L / 2 *
        (Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L n τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L n τ) := by
    simp_rw [Lemma.circulation_expand]
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (continuous_finsetSum S fun m _ => hct n m).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl; intro n hn
    rw [intervalIntegral.integral_finsetSum (fun m _ => (hct n m).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_mul_const]
    rw [Finset.sum_eq_single n]
    · rw [Patterns.Analysis.Spectra.sine_orthogonality hL (hS n hn) (hS n hn), ite_eq_left rfl]
    · intro m hm hmn
      rw [Patterns.Analysis.Spectra.sine_orthogonality hL (hS n hn) (hS m hm),
        ite_eq_right (Ne.symm hmn)]
      ring
    · intro h; exact absurd hn h
  rw [hI, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [Lemma.cross_persist v L a₁ a₂ d₁ d₂ n τ]
  unfold modalJ; ring

/-- **The thirds proton (claim III-09-THIRDS).** Circular sine modes `n = 1, 2, 3`, circulations
`(2/3, 2/3, −1/3)`, phases `(0, π/2, π)`: at every clock reading `J_n = (2/3, 2/3, −1/3)`,
`E_n = (2/3, 4/3, 1)`, `J_Q = 1`, `I = Σ E_n/ω_n = 5/3` and `E_Q = 3` (units `s_*` and `ω₁ s_*`).
`III-up.md` section III-09, "The seven waves of the prepared proton". DERIVED on the electric Form; physical
reading conditional on electric P1-P6 (UNTRACED). -/
theorem thirds_proton_closed : Quarks.Up.Targets.Electric.thirds_proton_goal := by
  intro τ
  obtain ⟨j1, e1⟩ := Lemma.circle_readings 1 one_pos (2/3) 0 τ
  obtain ⟨j2, e2⟩ := Lemma.circle_readings 2 two_pos (2/3) (π/2) τ
  obtain ⟨j3, e3⟩ := Lemma.circle_readings 3 three_pos (-1/3) π τ
  simp only [Nat.cast_one, Nat.cast_ofNat] at e1 e2 e3
  simp only []
  rw [j1, j2, j3, e1, e2, e3]
  norm_num [abs_of_pos, abs_of_neg]

/-- **Q-09, the mode energy bound (claim Q-09).** `ω|J| ≤ E` on every mode, with `μ ≥ 0`. Concluded by name from
the certified `Patterns.Analysis.Electric.mode_bound`. Summed over the modes of a wave it gives
`E_Q ≥ Σ_n ω_n |J_n|` (`Lemma.mode_floor_le_energy`). `III-up.md` section III-09, "Least energy of a share
list"; manuscript section 2.1, equation (1). DERIVED on the electric Form; physical reading conditional on
electric P1-P6 (UNTRACED). -/
theorem mode_energy_bound_closed : Quarks.Up.Targets.Electric.mode_energy_bound_goal :=
  fun _μ ω X V hμ _ => Patterns.Analysis.Electric.mode_bound hμ ω X V

/-- **UP-O7, least energies (claim UP-O7-LEAST).** Over every injective placement of the shares into the
modes `≥ 1`, the mode-energy floor `Σ_i f(i)|c_i|` (units `ω₁ s_*`) has the least values: the thirds proton
`3`, the halves `3/2`, the single circle `1`, the thirds neutron `7/3`, the `π⁺` `4/3`, the `Δ⁺⁺` `4` and the
deuteron as six shares on one interval `9`, each attained by putting the largest `|c_i|` in the lowest
modes. The lower bound is the counting step `Lemma.placement_sum_ge` (any `c` distinct modes `≥ 1` sum to at
least `1 + ⋯ + c`), applied to the layers of equal `|c_i|`; it holds over all placements into the modes, not
only over permutations of `1, …, c`. On the energy of the wave the same least values hold for every wave
carrying these shares (`Lemma.least_energies_wave`), attained by the prepared circles for the three proton
lists (`Lemma.proton_wave_energies`). `III-up.md` sections III-09 and III-16a; the program, block 5.
DERIVED on the electric Form; physical reading conditional on electric P1-P6 (UNTRACED). -/
theorem least_energies_closed : Quarks.Up.Targets.Electric.least_energies_goal := by
  unfold Quarks.Up.Targets.Electric.least_energies_goal Quarks.Up.Targets.Electric.least_energy_goal
  refine ⟨⟨fun f hf h1 => ?_, ⟨![1, 2, 3], by decide, by decide, ?_⟩⟩,
    ⟨fun f hf h1 => ?_, ⟨![1, 2], by decide, by decide, ?_⟩⟩,
    ⟨fun f hf h1 => ?_, ⟨![1], by decide, by decide, ?_⟩⟩,
    ⟨fun f hf h1 => ?_, ⟨![1, 2, 3], by decide, by decide, ?_⟩⟩,
    ⟨fun f hf h1 => ?_, ⟨![1, 2], by decide, by decide, ?_⟩⟩,
    ⟨fun f hf h1 => ?_, ⟨![1, 2, 3], by decide, by decide, ?_⟩⟩,
    ⟨fun f hf h1 => ?_, ⟨![1, 2, 4, 3, 5, 6], by decide, by decide, ?_⟩⟩⟩
  -- the thirds proton (2/3, 2/3, -1/3): least 3
  · have hu := Lemma.placement_sum_ge f hf h1 Finset.univ
    have h01 := Lemma.placement_sum_ge f hf h1 {0, 1}
    simp [Fin.sum_univ_succ] at hu h01 ⊢
    norm_num [abs_of_pos, abs_of_neg] at hu h01 ⊢
    linarith
  · simp [Fin.sum_univ_succ]; norm_num
  -- the halves (1/2, 1/2): least 3/2
  · have hu := Lemma.placement_sum_ge f hf h1 Finset.univ
    simp [Fin.sum_univ_succ] at hu ⊢
    norm_num [abs_of_pos, abs_of_neg] at hu ⊢
    linarith
  · simp [Fin.sum_univ_succ]; norm_num
  -- the single circle (1): least 1
  · have hu := h1 0
    simp at hu ⊢
    exact_mod_cast hu
  · simp
  -- the thirds neutron (2/3, -1/3, -1/3): least 7/3
  · have hu := Lemma.placement_sum_ge f hf h1 Finset.univ
    have h0' : (1:ℝ) ≤ f 0 := by exact_mod_cast h1 0
    simp [Fin.sum_univ_succ] at hu ⊢
    norm_num [abs_of_pos, abs_of_neg] at hu ⊢
    linarith
  · simp [Fin.sum_univ_succ]; norm_num
  -- the pi+ (2/3, 1/3): least 4/3
  · have hu := Lemma.placement_sum_ge f hf h1 Finset.univ
    have h0' : (1:ℝ) ≤ f 0 := by exact_mod_cast h1 0
    simp [Fin.sum_univ_succ] at hu ⊢
    norm_num [abs_of_pos, abs_of_neg] at hu ⊢
    linarith
  · simp [Fin.sum_univ_succ]; norm_num
  -- the Delta++ (2/3, 2/3, 2/3): least 4
  · have hu := Lemma.placement_sum_ge f hf h1 Finset.univ
    simp [Fin.sum_univ_succ] at hu ⊢
    norm_num [abs_of_pos, abs_of_neg] at hu ⊢
    linarith
  · simp [Fin.sum_univ_succ]; norm_num
  -- the deuteron as six shares on one interval: least 9
  · have hu := Lemma.placement_sum_ge f hf h1 Finset.univ
    have h013 := Lemma.placement_sum_ge f hf h1 {0, 1, 3}
    simp [Fin.sum_univ_succ] at hu h013 ⊢
    norm_num [abs_of_pos, abs_of_neg] at hu h013 ⊢
    linarith
  · simp [Fin.sum_univ_succ]; norm_num

/-- **The least-energy whole has no fractional share (claim UP-V1-LEAST).** For modal circulations `J_n` (units
`s_*`) in distinct modes `n ≥ 1` with a nonzero integer total, the mode-energy floor `Σ_n n|J_n|` (units
`ω₁ s_*`) is at least `1`, since `Σ n|J_n| ≥ Σ|J_n| ≥ |Σ J_n| ≥ 1`; and it equals `1` only for one unit circle
in mode `1`, since equality forces `(n − 1)|J_n| = 0` for every mode. `III-up.md` section III-09 ("the single
circle `ω₁s_*` ... is the least energy over all returning waves with nonzero charge"; "The least-energy proton
electric wave has no fractional share"); section III-33, UP-V1. On the energy of the wave: `E_Q ≥ 1`, with
equality only for the single circle and every other mode empty (`Lemma.least_energy_whole_wave`). DERIVED on
the electric Form; the integer total is the hypothesis of the statement, physically CU-P11's whole-turn closing
(UNTRACED), and the physical reading is conditional on electric P1-P6 (UNTRACED). -/
theorem least_energy_whole_closed : Quarks.Up.Targets.Electric.least_energy_whole_goal := by
  intro S J hS ⟨m, hm0, hsum⟩
  have h1 : (1:ℝ) ≤ |∑ n ∈ S, J n| := by
    rw [hsum]
    have : (1:ℤ) ≤ |m| := Int.one_le_abs hm0
    have h' : ((1:ℤ):ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h'
  have h2 : |∑ n ∈ S, J n| ≤ ∑ n ∈ S, |J n| := Finset.abs_sum_le_sum_abs _ _
  have hge : ∀ n ∈ S, (1:ℝ) ≤ n := fun n hn => by exact_mod_cast hS n hn
  have h3 : ∑ n ∈ S, |J n| ≤ ∑ n ∈ S, (n:ℝ) * |J n| :=
    Finset.sum_le_sum fun n hn => by nlinarith [abs_nonneg (J n), hge n hn]
  refine ⟨by linarith, ?_⟩
  intro heq n hn hJ
  have hsplit : ∑ k ∈ S, ((k:ℝ) - 1) * |J k| = ∑ k ∈ S, (k:ℝ) * |J k| - ∑ k ∈ S, |J k| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have hnn : ∀ k ∈ S, 0 ≤ ((k:ℝ) - 1) * |J k| := fun k hk =>
    mul_nonneg (by linarith [hge k hk]) (abs_nonneg _)
  have hz : ∑ k ∈ S, ((k:ℝ) - 1) * |J k| = 0 := by
    have := Finset.sum_nonneg hnn
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
  have hone : ∀ k ∈ S, J k ≠ 0 → k = 1 := by
    intro k hk hJk
    rcases mul_eq_zero.1 (hall k hk) with h | h
    · have : (k:ℝ) = 1 := by linarith
      exact_mod_cast this
    · exact absurd (abs_eq_zero.1 h) hJk
  have hn1 := hone n hn hJ
  refine ⟨hn1, ?_⟩
  subst hn1
  have hS1 : ∑ k ∈ S, (k:ℝ) * |J k| = (1:ℕ) * |J 1| := by
    rw [Finset.sum_eq_single_of_mem 1 hn]
    intro k hk hk1
    have : J k = 0 := by
      by_contra h; exact hk1 (hone k hk h)
    simp [this]
  rw [hS1] at heq
  simpa using heq

/-- **The share family `u_δ` (claim III-09-FAMILY).** For every real `δ` the circulations
`(2/3 + δ, 2/3, −1/3 − δ)` total `1`, the whole returns and `∂J₁/∂δ = 1`; and any continuous family of
returning preparations has constant total (a continuous real function whose values all lie in `sℤ` is
constant, by the intermediate value theorem: between two different integers it would take a half-integer
value). The closing quantizes the whole and leaves every share continuous: the value `2/3` of an up share is a
preparation datum. `III-up.md` section III-09, "The share is not protected by the closing". DERIVED on the
electric Form; the return multiplier is the statement's, its physical force CU-P11's (UNTRACED). -/
theorem share_family_closed : Quarks.Up.Targets.Electric.share_family_goal := by
  refine ⟨fun δ => ⟨by ring, ?_, ?_⟩, ?_⟩
  · rw [show (2/3 + δ) + 2/3 + (-1/3 - δ) = (1:ℝ) by ring]
    exact (Lemma.return_one_iff 1 1 one_pos).2 ⟨1, by norm_num⟩
  · simpa using (hasDerivAt_id δ).const_add (2/3 : ℝ)
  · intro s hs J hJ hret t u
    by_contra hne
    obtain ⟨kt, hkt⟩ := Lemma.int_of_return (J t) s hs (hret t)
    obtain ⟨ku, hku⟩ := Lemma.int_of_return (J u) s hs (hret u)
    have hk : kt ≠ ku := by
      intro hk; apply hne
      have : J t / s = J u / s := by rw [hkt, hku, hk]
      field_simp at this; linarith
    have hg : Continuous fun x => J x / s := hJ.div_const s
    set y : ℝ := (min kt ku : ℤ) + 1 / 2 with hy
    have hmem : y ∈ Set.uIcc (J t / s) (J u / s) := by
      rw [hkt, hku, Set.mem_uIcc]
      rcases lt_or_gt_of_ne hk with h | h
      · left
        have h' : (kt:ℝ) + 1 ≤ ku := by exact_mod_cast h
        rw [hy, min_eq_left h.le]
        constructor <;> linarith
      · right
        have h' : (ku:ℝ) + 1 ≤ kt := by exact_mod_cast h
        rw [hy, min_eq_right h.le]
        constructor <;> linarith
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hg.continuousOn hmem
    obtain ⟨kc, hkc⟩ := Lemma.int_of_return (J c) s hs (hret c)
    simp only at hc
    rw [hkc, hy] at hc
    have h2 : (2 * kc : ℤ) = 2 * min kt ku + 1 := by
      have : (2 * kc : ℝ) = 2 * (min kt ku : ℤ) + 1 := by rw [hc]; ring
      exact_mod_cast this
    omega

/-- **The share range (claim III-14-RANGE).** If one mode carries `j` with `|j| ≤ I₁` and the rest carry `r` with
`|r| ≤ I_r`, then `(J_Q − I)/2 ≤ j ≤ (J_Q + I)/2`, `J_Q = j + r`, `I = I₁ + I_r`. The frozen statement is the
necessity half with the budget as hypotheses; the derivation gives more, proved as lemmas: the equivalence for
`|J_Q| ≤ I` (`Lemma.share_range_iff`), its realization by two circles and one linear mode
(`Lemma.share_range_realized`), and the budget on the wave from the mode bound (`Lemma.share_budget`,
`Lemma.share_range_wave`); see QS-03 gap D8. `III-up.md` section III-14, the electric row; manuscript section
2.1, equation (3). DERIVED; physical reading conditional on electric P1-P6 (UNTRACED). -/
theorem share_range_closed : Quarks.Up.Targets.Electric.share_range_goal := by
  intro j r I₁ Iᵣ hj hr
  have := abs_le.1 hj; have := abs_le.1 hr
  constructor <;> linarith

/-- **UP-T02, the return factors (claim UP-T02-RETURN).** A separated up `J = 2/3 s_*` has return multiplier
`e^{4πi/3} = −1/2 − (√3/2)i ≠ 1`, a separated anti-up `e^{−4πi/3} = −1/2 + (√3/2)i ≠ 1`, and the whole proton
`J_Q = s_*` returns. `III-up.md` section III-14, the electric row; the program, block 1. DERIVED arithmetic. -/
theorem separated_return_closed : Quarks.Up.Targets.Electric.separated_return_goal := by
  have c2 : cos (2 * π * (2 / 3)) = -1 / 2 := by
    rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have s2 : sin (2 * π * (2 / 3)) = -(√3 / 2) := by
    rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have eu : returnMultiplier (2/3) 1 = ⟨-1/2, -(√3/2)⟩ := by
    rw [Lemma.return_multiplier_eq, show 2 * π * (2/3:ℝ) / 1 = 2 * π * (2 / 3) by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, c2, s2]
    apply Complex.ext <;> simp
  have eb : returnMultiplier (-2/3) 1 = ⟨-1/2, √3/2⟩ := by
    rw [Lemma.return_multiplier_eq, show 2 * π * (-2/3:ℝ) / 1 = -(2 * π * (2 / 3)) by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      c2, s2]
    apply Complex.ext <;> simp
  refine ⟨eu, ?_, eb, ?_, ?_⟩
  · rw [eu]; intro h
    have := congrArg Complex.re h
    simp at this; norm_num at this
  · rw [eb]; intro h
    have := congrArg Complex.re h
    simp at this; norm_num at this
  · exact (Lemma.return_one_iff 1 1 one_pos).2 ⟨1, by norm_num⟩

/-- **UP-T02, UP-O4: a separated fractional wave is not a complete product (claim UP-T02), conditional on
CU-P11.** Assuming `Quarks.Core.H.CU_P11 complete J s` (UNTRACED: a complete electric product returns,
`e^{2πiJ/s} = 1`), a wave whose circulation is a third-integer but not an integer multiple of `s`, such as the
separated up's `2/3 s_*`, is not a complete product. The frozen statement (claims.json, `closure_type_sha256`)
carries the third-integer hypothesis; the proof uses only `J ∉ sℤ`, through the certified
`Patterns.Analysis.Electric.signed_return_iff` (`Lemma.return_one_iff`: the return holds exactly at `J ∈ sℤ`).
The derivation therefore excludes, on CU-P11, every complete product with a non-integer total (`I-q.md`, "Shares
inside one whole": "In fact every noninteger multiple is excluded"; manuscript section 2.1: "Every noninteger
total fails (2)"); the frozen form names the third-integer case (QS-03 gap D7). `III-up.md` section III-14, "A
separated up as a complete packet" and its end state: conditional on [CU-P11]. -/
theorem fractional_product_excluded_closed : ∀ (complete : Prop) (J s : ℝ),
    Quarks.Core.H.CU_P11 complete J s →
      Quarks.Up.Targets.Electric.fractional_product_excluded_goal complete J s := by
  intro complete J s h hs _ hnot hc
  exact hnot ((Lemma.return_one_iff J s hs).1 (h hc))

/-- **The two-axis, two-epoch probe inverse (claim III-09-PROBE).** The registered sine-profile probe
`F = f₀ e_a sin(nπξ/L)` has work rate `P_a(τ) = f₀ L Ẋ_{n,a}(τ)/2` on value axis `a`. Its rates on the two axes
at `τ₀` and a quarter modal period later, `q = τ₀ + π/(2ω_n)`, recover `X_n(τ₀)` (since
`Ẋ_n(q) = −ω_n X_n(τ₀)` in free evolution), `Ẋ_n(τ₀)` and the modal circulation
`J_n = μ ε(X_n, Ẋ_n) = (αL/2)(4/((f₀L)²ω_n))(P₂(q)P₁(τ₀) − P₁(q)P₂(τ₀))`, from the wave alone, without the
tag. `III-up.md` section III-09, "The resolving operation"; plan card QS-03. DERIVED on the electric Form; the
laboratory registration of such a probe is the open leaf `Leaf.lab_registration` (kind R, the stop). -/
theorem probe_inverse_closed : Quarks.Up.Targets.Electric.probe_inverse_goal := by
  intro α v L f₀ hL hv hf a₁ a₂ d₁ d₂ n hn τ₀
  simp only []
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hω : 0 < om v L n := div_pos (mul_pos (mul_pos hn' pi_pos) hv) hL
  have hq : om v L n * (τ₀ + π / (2 * om v L n)) = om v L n * τ₀ + π / 2 := by field_simp
  have hVq : ∀ (a d : ℕ → ℝ),
      Vc a d v L n (τ₀ + π / (2 * om v L n)) = -(om v L n * Xc a d v L n τ₀) := by
    intro a d
    simp only [Vc, Xc, hq, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring
  have hLf : f₀ * L ≠ 0 := mul_ne_zero hf hL.ne'
  simp only [probeRate, hVq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · unfold modalJ
    rw [(Lemma.cross_persist v L a₁ a₂ d₁ d₂ n τ₀).symm]
    field_simp
    ring

/-- **UP-T03, the three proton spectra (claim UP-T03).** The modal readout `−2⟨J[w_k]⟩`, `k = 1, …, 4`, of the
thirds preparation returns `(2/3, 2/3, −1/3, 0)`, of the halves `(1/2, 1/2, 0, 0)` and of the single circle
`(1, 0, 0, 0)` (model units): the certified readout (`Lemma.readout_model`) and the modal circulation of each
prepared circle (`Lemma.prep_single`). The whole charge is the same in the three; the spectra differ in each of
the first three harmonics. `III-up.md` sections III-09 and III-22; the program, block 2. DERIVED on the
electric Form; physical reading conditional on electric P1-P6 (UNTRACED); its laboratory registration is the
stop (`Leaf.lab_registration`). -/
theorem proton_spectra_closed : Quarks.Up.Targets.Electric.proton_spectra_goal := by
  have h3 : ∀ n ∈ ({1, 2, 3} : Finset ℕ), 0 < n := by decide
  have h2 : ∀ n ∈ ({1, 2} : Finset ℕ), 0 < n := by decide
  have h1 : ∀ n ∈ ({1} : Finset ℕ), 0 < n := by decide
  unfold Quarks.Up.Targets.Electric.proton_spectra_goal
  intro rd p3 p2 p1
  simp only [rd, p3, p2, p1]
  simp only [Lemma.readout_model _ _ h3 _ one_pos, Lemma.readout_model _ _ h3 _ two_pos,
    Lemma.readout_model _ _ h3 _ three_pos, Lemma.readout_model _ _ h3 4 (by norm_num),
    Lemma.readout_model _ _ h2 _ one_pos, Lemma.readout_model _ _ h2 _ two_pos,
    Lemma.readout_model _ _ h2 _ three_pos, Lemma.readout_model _ _ h2 4 (by norm_num),
    Lemma.readout_model _ _ h1 _ one_pos, Lemma.readout_model _ _ h1 _ two_pos,
    Lemma.readout_model _ _ h1 _ three_pos, Lemma.readout_model _ _ h1 4 (by norm_num)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Lemma.prep_single _ 1 one_pos _ _ rfl
  · exact Lemma.prep_single _ 2 two_pos _ _ rfl
  · exact Lemma.prep_single _ 3 three_pos _ _ rfl
  · exact Lemma.prep_single _ 1 one_pos _ _ rfl
  · exact Lemma.prep_single _ 2 two_pos _ _ rfl
  · exact Lemma.prep_single _ 1 one_pos _ _ rfl

/-- **UP-O2, the other three wholes' spectra (claim UP-O2-WHOLES).** The modal readout of the thirds neutron
returns `(2/3, −1/3, −1/3, 0)`, of the `Δ⁺⁺` `(2/3, 2/3, 2/3, 0)` and of the antiproton (the reflected thirds
proton) `(−2/3, −2/3, 1/3, 0)` (model units, phases `(0, π/2, π)`). `III-up.md` section III-09 and section 7;
the program, block 2. DERIVED on the electric Form; physical reading conditional on electric P1-P6
(UNTRACED); the laboratory registration of these spectra on tagged wholes, which III-22 lists as distinct
predictions, is the same stop (`Leaf.lab_registration`). -/
theorem wholes_spectra_closed : Quarks.Up.Targets.Electric.wholes_spectra_goal := by
  have h3 : ∀ n ∈ ({1, 2, 3} : Finset ℕ), 0 < n := by decide
  unfold Quarks.Up.Targets.Electric.wholes_spectra_goal
  intro rd n3 d3 pb
  simp only [rd, n3, d3, pb]
  simp only [Lemma.readout_model _ _ h3 _ one_pos, Lemma.readout_model _ _ h3 _ two_pos,
    Lemma.readout_model _ _ h3 _ three_pos, Lemma.readout_model _ _ h3 4 (by norm_num)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact Lemma.prep_single _ 1 one_pos _ _ rfl
  · exact Lemma.prep_single _ 2 two_pos _ _ rfl
  · exact Lemma.prep_single _ 3 three_pos _ _ rfl
  · exact Lemma.prep_single _ 1 one_pos _ _ rfl
  · exact Lemma.prep_single _ 2 two_pos _ _ rfl
  · exact Lemma.prep_single _ 3 three_pos _ _ rfl
  · exact Lemma.prep_single _ 1 one_pos _ _ rfl
  · exact Lemma.prep_single _ 2 two_pos _ _ rfl
  · exact Lemma.prep_single _ 3 three_pos _ _ rfl

/-- **UP-O3, the electric factor of the reversal (claim UP-O3-EL).** The value-plane reflection
`D(x₁, x₂) = (x₁, −x₂)` reverses every circulation, preserves every norm and every mode energy, and squares to
the identity; on a circular component it reverses the sense at the same radius (for `J = 0` both sides are the
zero vector). `III-up.md` section III-22, "The reversal, applied twice"; `III-antimatter.md` III-AM, equation
(15). DERIVED on the electric Form; physical reading conditional on electric P1-P6 (UNTRACED); the physical
antiparticle as this reversal is AS-P11's (UNTRACED), not used here. -/
theorem reflection_closed : Quarks.Up.Targets.Electric.reflection_goal := by
  refine ⟨fun X V => ⟨?_, ?_, ?_⟩, fun μ ω X V => ?_, fun n J φ τ => ?_⟩
  · simp only [eps, reflect]; ring
  · simp only [nsq, reflect]; ring
  · simp only [reflect, neg_neg]
  · simp only [modeE, nsq, reflect]; ring
  · by_cases hJ : J = 0
    · subst hJ
      simp [reflect, circX, circV]
    · simp only [reflect, circX, circV, abs_neg, Lemma.sense_neg J hJ]
      constructor <;> ext <;> simp

/-- **III-29, same-mode coherent shares and cancellation (claim III-29-EL).** Two same-sense up circles in mode
1 with relative phase `φ` give `J = E = (2/3)(2 + 2 cos φ)`; an up and a reversed up in one mode give `J = 0`
and `E = 4/3` for every phase (the signed reading cancels, the energy adds with no cross term); `u + (−u)`
gives `J = E = 0`; a linear wave of action `4/3` gives `J = 0`, `E = 4/3`. `III-up.md` sections III-12
("Cancellation and energy") and III-29; the program, block 3. DERIVED on the electric Form; physical reading
conditional on electric P1-P6 (UNTRACED). -/
theorem same_mode_closed : Quarks.Up.Targets.Electric.same_mode_goal := by
  have hr : √(2/3:ℝ) ^ 2 = 2/3 := Real.sq_sqrt (by norm_num)
  have hl : √(2 * (4/3):ℝ) ^ 2 = 2 * (4/3) := Real.sq_sqrt (by norm_num)
  have sp : sense (2/3:ℝ) = 1 := by simp [sense]; norm_num
  have sn : sense (-2/3:ℝ) = -1 := by simp [sense]; norm_num
  have ap : |(2/3:ℝ)| = 2/3 := abs_of_pos (by norm_num)
  have an : |(-2/3:ℝ)| = 2/3 := by rw [abs_of_neg (by norm_num)]; ring
  refine ⟨fun φ τ => ?_, fun φ τ => ?_, fun τ => ?_, fun φ ax τ => ?_⟩
  · have hcos := Real.cos_sub (τ + φ) τ
    rw [show τ + φ - τ = φ by ring] at hcos
    have h1 := sin_sq_add_cos_sq τ
    have h2 := sin_sq_add_cos_sq (τ + φ)
    simp only [modeJ, modeE, eps, nsq, vadd, circX, circV, sp, ap, Nat.cast_one, one_mul, add_zero,
      div_one, mul_one]
    constructor
    · linear_combination √(2/3) ^ 2 * h1 + √(2/3) ^ 2 * h2 - 2 * √(2/3) ^ 2 * hcos +
        (2 + 2 * cos φ) * hr
    · linear_combination √(2/3) ^ 2 * h1 + √(2/3) ^ 2 * h2 - 2 * √(2/3) ^ 2 * hcos +
        (2 + 2 * cos φ) * hr
  · have h1 := sin_sq_add_cos_sq τ
    have h2 := sin_sq_add_cos_sq (τ + φ)
    simp only [modeJ, modeE, eps, nsq, vadd, circX, circV, sp, sn, ap, an, Nat.cast_one, one_mul,
      add_zero, div_one, mul_one]
    constructor
    · linear_combination √(2/3) ^ 2 * h1 - √(2/3) ^ 2 * h2
    · linear_combination √(2/3) ^ 2 * h1 + √(2/3) ^ 2 * h2 + 2 * hr
  · simp only [modeJ, modeE, eps, nsq, vadd, circX, circV, sp, ap, Nat.cast_one, one_mul,
      add_zero, div_one, mul_one, Real.cos_add_pi, Real.sin_add_pi]
    constructor <;> ring
  · have h1 := sin_sq_add_cos_sq (τ + φ)
    have h3 := sin_sq_add_cos_sq ax
    simp only [modeJ, modeE, eps, nsq, lineX, lineV, Nat.cast_one, one_mul, div_one, mul_one]
    constructor
    · ring
    · linear_combination (√(2 * (4/3)) ^ 2 / 2) * (sin (τ + φ) ^ 2 + cos (τ + φ) ^ 2) * h3 +
        (√(2 * (4/3)) ^ 2 / 2) * h1 + (1/2) * hl

end Closed

/-! ## Lemmas on the energy of the wave that use the closures -/

namespace Lemma

/-- **The least-energy proton electric wave has no fractional share, on the energy of the wave.** In the model
units of section III-18, every finite superposition whose total modal circulation is a nonzero integer (a
returning whole of nonzero charge) has energy `E_Q ≥ 1` (units `ω₁ s_*`) at every clock reading; and
`E_Q = 1` only when the one nonzero modal circulation is in mode 1 with `|J_1| = 1` and every other mode carries
no energy: the single circle. From `Lemma.mode_floor_le_energy` and `Closed.least_energy_whole_closed`.
`III-up.md` section III-09 ("the single circle `ω₁s_*` ... is the least energy over all returning waves with
nonzero charge"; "The least-energy proton electric wave has no fractional share"). DERIVED on the electric Form;
the integer total is the hypothesis, physically CU-P11's closing (UNTRACED). -/
theorem least_energy_whole_wave (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (a₁ a₂ d₁ d₂ : ℕ → ℝ)
    (hJ : ∃ m : ℤ, m ≠ 0 ∧ ∑ n ∈ S, modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n = m) (τ : ℝ) :
    1 ≤ waveEnergy S a₁ a₂ d₁ d₂ (2 / π) 1 π τ ∧
      (waveEnergy S a₁ a₂ d₁ d₂ (2 / π) 1 π τ = 1 →
        (∀ n ∈ S, modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n ≠ 0 →
          n = 1 ∧ |modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n| = 1) ∧
        ∀ n ∈ S, n ≠ 1 → modeE (2 / π * π / 2) (om 1 π n)
          (Xc a₁ d₁ 1 π n τ, Xc a₂ d₂ 1 π n τ) (Vc a₁ d₁ 1 π n τ, Vc a₂ d₂ 1 π n τ) = 0) := by
  have hom : ∀ n : ℕ, om 1 π n = n := fun n => by unfold om; field_simp
  have hfloor := mode_floor_le_energy (2 / π) 1 π (by positivity) pi_pos S hS a₁ a₂ d₁ d₂ τ
  simp only [hom] at hfloor
  obtain ⟨hlow, heq⟩ := Closed.least_energy_whole_closed S (fun n => modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n) hS hJ
  refine ⟨le_trans hlow hfloor, fun hE => ?_⟩
  have hsum1 : ∑ n ∈ S, (n : ℝ) * |modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n| = 1 := by linarith
  have hone := heq hsum1
  refine ⟨hone, ?_⟩
  -- each mode energy equals its floor, since the sums are equal and every difference is nonnegative
  set En : ℕ → ℝ := fun n => modeE (2 / π * π / 2) (om 1 π n)
    (Xc a₁ d₁ 1 π n τ, Xc a₂ d₂ 1 π n τ) (Vc a₁ d₁ 1 π n τ, Vc a₂ d₂ 1 π n τ) with hEn
  have hsplit : waveEnergy S a₁ a₂ d₁ d₂ (2 / π) 1 π τ = ∑ n ∈ S, En n :=
    wave_energy_eq_modes (2 / π) 1 π pi_pos S hS a₁ a₂ d₁ d₂ τ
  have hbn : ∀ n ∈ S, (n : ℝ) * |modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n| ≤ En n := by
    intro n _
    have hb : om 1 π n * |modeJ (2 / π * π / 2) (Xc a₁ d₁ 1 π n τ, Xc a₂ d₂ 1 π n τ)
        (Vc a₁ d₁ 1 π n τ, Vc a₂ d₂ 1 π n τ)| ≤ En n :=
      Patterns.Analysis.Electric.mode_bound (by positivity) _ _ _
    rwa [modeJ_eq_modalJ, hom] at hb
  have hnn : ∀ n ∈ S, 0 ≤ En n - (n : ℝ) * |modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n| :=
    fun n hn => by linarith [hbn n hn]
  have hz : ∑ n ∈ S, (En n - (n : ℝ) * |modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n|) = 0 := by
    rw [Finset.sum_sub_distrib, ← hsplit, hE, hsum1]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
  intro n hn hn1
  have hJ0 : modalJ a₁ a₂ d₁ d₂ (2 / π) 1 π n = 0 := by
    by_contra h; exact hn1 (hone n hn h).1
  have := hall n hn
  rw [hJ0, abs_zero, mul_zero, sub_zero] at this
  exact this

/-- **The least energies of the seven share lists, on the energy of the wave** (model units, units `ω₁ s_*`):
every wave carrying the thirds proton's shares in distinct modes has energy at least `3`, the halves `3/2`, the
single circle `1`, the thirds neutron `7/3`, the `π⁺` `4/3`, the `Δ⁺⁺` `4`, the deuteron as six shares `9`, at
every clock reading: the placement floor (`Lemma.placement_floor_le_energy`) and its least value
(`Closed.least_energies_closed`). The three proton values are attained by the prepared circles
(`Lemma.proton_wave_energies`). `III-up.md` section III-09 ("Q-09 mode by mode gives `E_Q ≥ ω₁ Σ_i n_i|c_i|`,
with equality for circles"). DERIVED on the electric Form. -/
theorem least_energies_wave :
    waveLeast [2/3, 2/3, -1/3] 3 ∧ waveLeast [1/2, 1/2] (3/2) ∧ waveLeast [1] 1 ∧
      waveLeast [2/3, -1/3, -1/3] (7/3) ∧ waveLeast [2/3, 1/3] (4/3) ∧
      waveLeast [2/3, 2/3, 2/3] 4 ∧ waveLeast [2/3, 2/3, -1/3, 2/3, -1/3, -1/3] 9 := by
  obtain ⟨⟨l1, -⟩, ⟨l2, -⟩, ⟨l3, -⟩, ⟨l4, -⟩, ⟨l5, -⟩, ⟨l6, -⟩, ⟨l7, -⟩⟩ := Closed.least_energies_closed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro f hf h1 a₁ a₂ d₁ d₂ hJ τ
  · exact (l1 f hf h1).trans (placement_floor_le_energy _ f hf h1 a₁ a₂ d₁ d₂ hJ τ)
  · exact (l2 f hf h1).trans (placement_floor_le_energy _ f hf h1 a₁ a₂ d₁ d₂ hJ τ)
  · exact (l3 f hf h1).trans (placement_floor_le_energy _ f hf h1 a₁ a₂ d₁ d₂ hJ τ)
  · exact (l4 f hf h1).trans (placement_floor_le_energy _ f hf h1 a₁ a₂ d₁ d₂ hJ τ)
  · exact (l5 f hf h1).trans (placement_floor_le_energy _ f hf h1 a₁ a₂ d₁ d₂ hJ τ)
  · exact (l6 f hf h1).trans (placement_floor_le_energy _ f hf h1 a₁ a₂ d₁ d₂ hJ τ)
  · exact (l7 f hf h1).trans (placement_floor_le_energy _ f hf h1 a₁ a₂ d₁ d₂ hJ τ)

end Lemma

/-! ## The stop: the laboratory-to-mode registration of the modal probe -/

namespace Leaf

/-- **Leaf of kind R (open), the stop of independent identification.** `III-up.md` section III-09, "The
resolving operation" ("The physical connection still missing is the laboratory probe that addresses those
internal profiles and axes, with its gain, timing, selection and uncertainty"), section III-22 and Appendix D,
D2. The missing relationship, in the wave's variables: on an independently tagged whole whose electric wave is
the finite superposition `(S, a₁, a₂, d₁, d₂)` on `[0, L]`, the rates `P₁, P₂` that a laboratory instrument
reads at the laboratory clock reading `T` are the work of the registered sine-profile probe of mode `n` on the
two value axes, `P_a(T) = g · f₀ ∫₀ᴸ sin(nπξ/L) u̇_a(f_Q T + τ_off, ξ) dξ`, with the gain `g` (which also holds
the clock factor of a rate), the internal clock registration `dτ_Q = f_Q dT` of section III-09 and the epoch
offset `τ_off`. The work itself is derived (`Lemma.probe_work_rate`: `f₀ L Ẋ_{n,a}/2`); with `g ≠ 0`, `f_Q`
and `τ_off` registered, `Closed.probe_inverse_closed` applied to `P_a/g` at the internal epochs
`τ = f_Q T + τ_off` gives `J_n` without the tag. What is not yet understood: the physical coupling that makes a
laboratory interaction address the internal sine profiles and value-plane axes, and the registration of `g`,
`f_Q`, `τ_off` and the selection; no derivation or apparatus supplies it. Nothing in this step assumes it. -/
def lab_registration (P₁ P₂ : ℝ → ℝ) (g fQ τoff f₀ : ℝ) (S : Finset ℕ) (a₁ a₂ d₁ d₂ : ℕ → ℝ)
    (v L : ℝ) (n : ℕ) : Prop :=
  ∀ T : ℝ,
    P₁ T = g * (f₀ * ∫ ξ in (0:ℝ)..L, waveDot S a₁ d₁ v L (fQ * T + τoff) ξ * sin (n * π / L * ξ)) ∧
      P₂ T = g * (f₀ * ∫ ξ in (0:ℝ)..L, waveDot S a₂ d₂ v L (fQ * T + τoff) ξ * sin (n * π / L * ξ))

end Leaf

end Quarks.Up.Electric
