import CollapseFromObservation.TripsCycles

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# TRIP-1, Part C: the colour cycle

The colour stop (QS-04, `Quarks.Up.Colour.Leaf.complete_packet_closing`, kind R): which colour waves
are complete packets, which reading is compared around the comparison cycle, and in which unit
`s_C`. The four candidate cycles of the sources (QS-04 `gaps.json`, D1): `J_C`; the positive action
`I_C` on the two-direction band; the full temporal return, `2E_C/ν`; the spatial translation through
`4π`, `2J_C`. I-col, "The return, the action and the two currents": "Over the full free temporal
return, a mode winds `2|m|` times, so the action integral on that time orbit divided by `2π` is
`∑_m 2|m||b_m|² = 2E_C/ν`. The signed spatial translation through `4π` instead integrates its
constant generator to `4πJ_C`. These are distinct cycles."

**The colour Form used** (I-col (2) and (7); CC-P01, CC-P02, **UNTRACED**): the marked loop carries
a wave that changes sign on one circuit, so its harmonics are `m = b + 1/2`, `b ∈ ℤ` (`band`); with
canonical coefficients `b_m`, `I_C = ∑|b_m|²`, `E_C = ∑ ω_m|b_m|²` with `ω_m = ν|m|`, and
`J_C = ∑ m|b_m|²`. Finite sets of occupied bands, as in QS-04.

**What is derived (mathematics on that Form).**
* The four cycles as orbits of the coefficients, and their actions (`colour_cycle_actions`):
  translation through `2π`, `2πJ_C`; through `4π`, `2π·2J_C`; common phase, `2πI_C`; full temporal
  return through `4π/ν`, `2π·2E_C/ν`.
* What each cycle returns (`colour_circuit_returns_neg`, `colour_double_circuit_returns`,
  `colour_common_returns`, `colour_time_returns`): the translation through `2π` returns the wave
  times `−1` (the sign return); the other three return it exactly.
* On TRIP-PHASE, the closing each gives (`colour_closings`): the return through `4π` gives
  `2J_C ∈ sℤ`; the common phase gives `I_C ∈ sℤ`; the temporal return gives `2E_C/ν ∈ sℤ`. On
  TRIP-SIGN in addition (UNTRACED, this unit's addition: the circuit's return `−1` multiplies each
  trip), the circuit through `2π` gives `J_C ∈ s(ℤ + 1/2)`, a fifth candidate outside the form of
  QS-04's leaf. TRIP-SIGN would equally make two other half-cycles candidates, which also return the
  wave times `−1`: the half temporal return through `2π/ν` and the common phase through `π`; they
  are not formalized here.
* Of the four candidates of the sources, `J_C` (III-14's form, `exp(2πiJ_C/s) = 1`) and `2J_C` are
  one closing up to the unit, which is not calibrated (`same_lattice_up_to_unit`).
* On the lowest band in one direction, `I_C = 2J_C` and `2E_C/ν = I_C` (`lowest_band_readings`):
  those waves cannot tell the `4π` return, the common phase and the temporal return apart.
* Which waves separate which candidates (`lowest_line_closings`, `quarter_pair_closings`,
  `overtone_closings`, with `s = 1`): a lowest line
  of action `2` separates the circuit with its sign from the other three; the lowest band with both
  directions at action `1/4` each separates the `4π` return from the common phase and the temporal
  return; one line on the band `m = 3/2` with action `1/3` separates the common phase from the
  temporal return (and from the `4π` return and the circuit). The `4π` return and the common phase
  part only when both directions are occupied; the common phase and the temporal return part only
  when a band with `|m| ≥ 3/2` is occupied. The occupied neutral pair at action `1/2` each separates
  only the circuit with its sign from the rest (`neutral_pair_closings`); the circuit closing excludes
  every wave with `J_C = 0` (`circuit_closing_excludes_zero`).

**Where it stops.** TRIP-PHASE gives the closing of a stated turn. The colour documents define the
four cycles and do not define which one is the internal turn (I-col: "Neither the real signed fibre
on the `θ`-circle nor the action (7) specifies such a physical comparison, its domain of complete
packets or `s_C`"). So Part C is stopped at the colour internal turn, its unit `s_C` and its domain.
-/

open Finset Filter Topology Real

namespace CollapseFromObservation.Trips

open CollapseFromObservation

/-- The harmonic of band `b` on the marked colour loop with sign return, `m = b + 1/2` (I-col (2)). -/
noncomputable def band (b : ℤ) : ℝ := (b : ℝ) + 1 / 2

/-- `J_C = ∑ m|b_m|²` on the occupied bands `S` (I-col (7)). -/
noncomputable def colourJ (S : Finset ℤ) (c : ℤ → ℂ) : ℝ := ∑ b ∈ S, band b * Complex.normSq (c b)

/-- `I_C = ∑ |b_m|²`, the positive action (I-col (7)). -/
noncomputable def colourI (S : Finset ℤ) (c : ℤ → ℂ) : ℝ := ∑ b ∈ S, Complex.normSq (c b)

/-- `E_C = ∑ ω_m |b_m|²` with `ω_m = ν|m|` (I-col (7)). -/
noncomputable def colourE (ν : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) : ℝ :=
  ∑ b ∈ S, ν * |band b| * Complex.normSq (c b)

/-- The coefficients on the occupied bands, as a family indexed by `S`. -/
def onBands (S : Finset ℤ) (c : ℤ → ℂ) : S → ℂ := fun j => c j

/-- The rates of the translation round the loop: the harmonic `m`. -/
noncomputable def translationRates (S : Finset ℤ) : S → ℝ := fun j => band j

/-- The rates of the temporal evolution: `ω_m = ν|m|`. -/
noncomputable def timeRates (ν : ℝ) (S : Finset ℤ) : S → ℝ := fun j => ν * |band j|

theorem reading_translation (S : Finset ℤ) (c : ℤ → ℂ) :
    reading (translationRates S) (onBands S c) = colourJ S c := by
  unfold reading translationRates onBands colourJ
  exact Finset.sum_coe_sort S (fun b => band b * Complex.normSq (c b))

theorem reading_common (S : Finset ℤ) (c : ℤ → ℂ) :
    reading commonRates (onBands S c) = colourI S c := by
  unfold reading commonRates onBands colourI
  simp only [one_mul]
  exact Finset.sum_coe_sort S (fun b => Complex.normSq (c b))

theorem reading_time (ν : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) :
    reading (timeRates ν S) (onBands S c) = colourE ν S c := by
  unfold reading timeRates onBands colourE
  exact Finset.sum_coe_sort S (fun b => ν * |band b| * Complex.normSq (c b))

/-! ### What each cycle returns -/

theorem exp_neg_band_two_pi (b : ℤ) :
    Complex.exp (((-(band b * (2 * π)) : ℝ) : ℂ) * Complex.I) = -1 := by
  have e : ((-(band b * (2 * π)) : ℝ) : ℂ) * Complex.I =
      ((-b : ℤ) : ℂ) * (2 * π * Complex.I) + (-(π : ℂ) * Complex.I) := by
    unfold band; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, neg_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem exp_neg_band_four_pi (b : ℤ) :
    Complex.exp (((-(band b * (4 * π)) : ℝ) : ℂ) * Complex.I) = 1 := by
  have e : ((-(band b * (4 * π)) : ℝ) : ℂ) * Complex.I =
      2 * (((-(band b * (2 * π)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [e, two_mul, Complex.exp_add, exp_neg_band_two_pi]
  norm_num

/-- `2|m|` is an odd whole number, so `4π|m|` is a whole number of turns. -/
theorem exp_neg_abs_band_four_pi (b : ℤ) :
    Complex.exp (((-(|band b| * (4 * π)) : ℝ) : ℂ) * Complex.I) = 1 := by
  rcases le_or_gt 0 (band b) with h | h
  · rw [abs_of_nonneg h]; exact exp_neg_band_four_pi b
  · rw [abs_of_neg h]
    have e : -band b = band (-b - 1) := by unfold band; push_cast; ring
    rw [e]; exact exp_neg_band_four_pi _

/-- **The circuit through `2π` returns the colour wave times `−1`** (the sign return, CC-P01), for
every wave. Mathematics. -/
theorem colour_circuit_returns_neg (S : Finset ℤ) (c : ℤ → ℂ) :
    (fun j => orbit (translationRates S) (onBands S c) (2 * π) j) = (-1 : ℂ) • onBands S c :=
  orbit_eq_smul (w := translationRates S) (T := 2 * π) (σ := -1)
    (fun j => exp_neg_band_two_pi j) (onBands S c)

/-- **The translation through `4π` returns the colour wave exactly.** -/
theorem colour_double_circuit_returns (S : Finset ℤ) (c : ℤ → ℂ) :
    (fun j => orbit (translationRates S) (onBands S c) (4 * π) j) = onBands S c := by
  rw [orbit_eq_smul (w := translationRates S) (T := 4 * π) (σ := 1)
    (fun j => exp_neg_band_four_pi j) (onBands S c), one_smul]

/-- **The common phase through `2π` returns the colour wave exactly.** -/
theorem colour_common_returns (S : Finset ℤ) (c : ℤ → ℂ) :
    (fun j => orbit commonRates (onBands S c) (2 * π) j) = onBands S c :=
  circle_common_returns _

/-- **The full temporal return** through `4π/ν` returns the colour wave exactly (each mode winds
`2|m|` times). -/
theorem colour_time_returns {ν : ℝ} (hν : ν ≠ 0) (S : Finset ℤ) (c : ℤ → ℂ) :
    (fun j => orbit (timeRates ν S) (onBands S c) (4 * π / ν) j) = onBands S c := by
  have h : ∀ j : S,
      Complex.exp (((-(timeRates ν S j * (4 * π / ν)) : ℝ) : ℂ) * Complex.I) = 1 := by
    intro j
    have e : timeRates ν S j * (4 * π / ν) = |band j| * (4 * π) := by
      unfold timeRates; field_simp
    rw [e]
    exact exp_neg_abs_band_four_pi j
  rw [orbit_eq_smul (w := timeRates ν S) (T := 4 * π / ν) (σ := 1) h (onBands S c), one_smul]

/-- **The actions of the four cycles** (I-col's "distinct cycles"): `2πJ_C`, `2π·(2J_C)`, `2πI_C`,
`2π·(2E_C/ν)`. Mathematics. -/
theorem colour_cycle_actions {ν : ℝ} (hν : ν ≠ 0) (S : Finset ℤ) (c : ℤ → ℂ) :
    (∫ t in (0 : ℝ)..(2 * π), orbitOneForm (translationRates S) (onBands S c) t) =
        2 * π * colourJ S c ∧
    (∫ t in (0 : ℝ)..(4 * π), orbitOneForm (translationRates S) (onBands S c) t) =
        2 * π * (2 * colourJ S c) ∧
    (∫ t in (0 : ℝ)..(2 * π), orbitOneForm commonRates (onBands S c) t) =
        2 * π * colourI S c ∧
    (∫ t in (0 : ℝ)..(4 * π / ν), orbitOneForm (timeRates ν S) (onBands S c) t) =
        2 * π * (2 * colourE ν S c / ν) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cycle_action, reading_translation]
  · rw [cycle_action, reading_translation]; ring
  · rw [cycle_action, reading_common]
  · rw [cycle_action, reading_time]; field_simp; ring

/-! ### The closing each cycle gives on TRIP-PHASE -/

/-- `−e^{iA} = 1` exactly when `A/(2π) ∈ ℤ + 1/2`. -/
theorem neg_exp_eq_one_iff {s J : ℝ} (hs : s ≠ 0) :
    (-1 : ℂ) * Complex.exp (((2 * π * J / s : ℝ) : ℂ) * Complex.I) = 1 ↔
      ∃ n : ℤ, J = (n + 1 / 2) * s := by
  have e : (-1 : ℂ) * Complex.exp (((2 * π * J / s : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((J / s + 1 / 2) / 1 * (2 * π)) : ℝ) * Complex.I) := by
    have hpi : Complex.exp ((π : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    rw [← hpi, ← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [e]
  change WholeTurn 1 (J / s + 1 / 2) ↔ _
  rw [wholeTurn_iff one_ne_zero]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - 1, ?_⟩
    push_cast
    have : J / s = m - 1 / 2 := by linarith
    field_simp at this
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    push_cast
    rw [hn]
    field_simp
    ring

/-- **The closings of the four colour cycles on TRIP-PHASE.** On the anchor and TRIP-PHASE (with
each cycle's own return: `−1` for the circuit through `2π`, `1` for the other three):
* circuit through `2π`: the wave exists exactly when `J_C = (n + 1/2) s`;
* translation through `4π`: exactly when `2J_C = n s`;
* common phase: exactly when `I_C = n s`;
* full temporal return: exactly when `2E_C/ν = n s`.
Premises: ANCHOR-EXT (OBSERVED), ROUTE-TURN, TRIP-PHASE, EXIST-READING (UNTRACED); for the first
line also TRIP-SIGN (UNTRACED: the circuit's return `−1` multiplies each trip, AP1's joining phase);
the colour Form (CC-P01, CC-P02, UNTRACED); and in each line the choice of that cycle as the colour
internal turn (not defined by the colour documents). The first line is a fifth candidate, outside
the form `e^{2πi·cycle/s_C} = 1` of QS-04's leaf. -/
theorem colour_closings {s ν : ℝ} (hs : s ≠ 0) (hν : ν ≠ 0) (S : Finset ℤ) (c : ℤ → ℂ)
    {R₁ R₂ R₃ R₄ : TripRoutes}
    (h₁ : TripPhaseReturn s
      (∫ t in (0 : ℝ)..(2 * π), orbitOneForm (translationRates S) (onBands S c) t) (-1) R₁)
    (h₂ : TripPhase s
      (∫ t in (0 : ℝ)..(4 * π), orbitOneForm (translationRates S) (onBands S c) t) R₂)
    (h₃ : TripPhase s (∫ t in (0 : ℝ)..(2 * π), orbitOneForm commonRates (onBands S c) t) R₃)
    (h₄ : TripPhase s
      (∫ t in (0 : ℝ)..(4 * π / ν), orbitOneForm (timeRates ν S) (onBands S c) t) R₄) :
    (R₁.WaveExists ↔ ∃ n : ℤ, colourJ S c = (n + 1 / 2) * s) ∧
    (R₂.WaveExists ↔ ∃ n : ℤ, 2 * colourJ S c = n * s) ∧
    (R₃.WaveExists ↔ ∃ n : ℤ, colourI S c = n * s) ∧
    (R₄.WaveExists ↔ ∃ n : ℤ, 2 * colourE ν S c / ν = n * s) := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := colour_cycle_actions hν S c
  rw [a₁] at h₁
  rw [a₂] at h₂
  rw [a₃] at h₃
  rw [a₄] at h₄
  refine ⟨?_, wave_exists_iff_int hs h₂, wave_exists_iff_int hs h₃, wave_exists_iff_int hs h₄⟩
  rw [wave_exists_iff_return (by simp) h₁]
  exact neg_exp_eq_one_iff hs

/-! ### What the definitions decide among the candidates -/

/-- **`J_C` and `2J_C` are one closing up to the unit.** III-14's candidate, `J_C` in the unit `s`,
is the `2J_C` candidate in the unit `2s`. The unit `s_C` is not calibrated, so the two candidates
are not distinguished by the definitions. Mathematics. -/
theorem same_lattice_up_to_unit (J s : ℝ) :
    (∃ n : ℤ, J = n * s) ↔ (∃ n : ℤ, 2 * J = n * (2 * s)) := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn]; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩

/-- The circuit closing implies the `4π` closing. Mathematics. -/
theorem circuit_closing_imp_double {J s : ℝ} (h : ∃ n : ℤ, J = (n + 1 / 2) * s) :
    ∃ n : ℤ, 2 * J = n * s := by
  obtain ⟨n, hn⟩ := h
  exact ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩

/-- **The circuit closing excludes every wave with `J_C = 0`.** Mathematics. -/
theorem circuit_closing_excludes_zero {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ n : ℤ, (0 : ℝ) = (n + 1 / 2) * s := by
  rintro ⟨n, hn⟩
  have h : ((n : ℝ) + 1 / 2) = 0 := by
    rcases mul_eq_zero.mp hn.symm with h | h
    · exact h
    · exact absurd h hs
  have h2 : (2 * n + 1 : ℝ) = 0 := by linarith
  have h3 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- **On the lowest band in one direction three candidates coincide.** If every occupied band is
the lowest band `m = 1/2`, then `I_C = 2J_C` and `2E_C/ν = I_C`. Mathematics. -/
theorem lowest_band_readings {ν : ℝ} (hν : ν ≠ 0) {S : Finset ℤ} (hS : ∀ b ∈ S, b = 0)
    (c : ℤ → ℂ) : colourI S c = 2 * colourJ S c ∧ 2 * colourE ν S c / ν = colourI S c := by
  have hband : ∀ b ∈ S, band b = 1 / 2 := fun b hb => by rw [hS b hb]; simp [band]
  constructor
  · unfold colourI colourJ
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [hband b hb]; ring
  · unfold colourE colourI
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hband b hb, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    field_simp

/-- The occupied neutral pair on the lowest band: the line `m = 1/2` and its reflected line
`m = −1/2`, each with action `1/2` (in the unit `s = 1`). -/
noncomputable def neutralPair : ℤ → ℂ := fun _ => ((Real.sqrt (1 / 2) : ℝ) : ℂ)

/-- The bands of the neutral pair: `b = 0` (`m = 1/2`) and `b = −1` (`m = −1/2`). -/
def neutralBands : Finset ℤ := {0, -1}

/-- **The neutral pair separates only the circuit with its sign.** With `s = 1`: `J_C = 0`,
`I_C = 1` and `2E_C/ν = 1`. So the `4π` return, the common phase and the temporal return all pass,
and the circuit with its sign (on TRIP-SIGN) fails. Mathematics. -/
theorem neutral_pair_closings {ν : ℝ} (hν : ν ≠ 0) :
    colourJ neutralBands neutralPair = 0 ∧ colourI neutralBands neutralPair = 1 ∧
      2 * colourE ν neutralBands neutralPair / ν = 1 ∧
      (∃ n : ℤ, 2 * colourJ neutralBands neutralPair = n * 1) ∧
      (∃ n : ℤ, colourI neutralBands neutralPair = n * 1) ∧
      (∃ n : ℤ, 2 * colourE ν neutralBands neutralPair / ν = n * 1) ∧
      ¬ (∃ n : ℤ, colourJ neutralBands neutralPair = (n + 1 / 2) * 1) := by
  have hJ : colourJ neutralBands neutralPair = 0 := by
    simp [colourJ, neutralBands, neutralPair, band]; norm_num
  have hI : colourI neutralBands neutralPair = 1 := by
    simp [colourI, neutralBands, neutralPair]
  have hE : 2 * colourE ν neutralBands neutralPair / ν = 1 := by
    simp [colourE, neutralBands, neutralPair, band]
    rw [abs_of_neg (by norm_num : (-1 + 2⁻¹ : ℝ) < 0), div_eq_iff hν]
    ring
  refine ⟨hJ, hI, hE, ⟨0, by rw [hJ]; simp⟩, ⟨1, by rw [hI]; simp⟩, ⟨1, by rw [hE]; simp⟩, ?_⟩
  rw [hJ]
  exact circuit_closing_excludes_zero one_ne_zero

/-! ### Which waves separate which candidates -/

theorem band_zero : band 0 = 1 / 2 := by simp [band]

theorem band_neg_one : band (-1) = -(1 / 2) := by unfold band; push_cast; ring

theorem band_one : band 1 = 3 / 2 := by unfold band; push_cast; ring

theorem not_halfInt_one : ¬ ∃ n : ℤ, (1 : ℝ) = (n + 1 / 2) * 1 := by
  rintro ⟨n, hn⟩
  have h2 : (2 * n : ℝ) = 1 := by linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem not_int_half : ¬ ∃ n : ℤ, (1 / 2 : ℝ) = n * 1 := by
  rintro ⟨n, hn⟩
  have h2 : (2 * n : ℝ) = 1 := by linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem not_int_third : ¬ ∃ n : ℤ, (1 / 3 : ℝ) = n * 1 := by
  rintro ⟨n, hn⟩
  have h2 : (3 * n : ℝ) = 1 := by linarith
  have h3 : (3 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- A lowest line `m = 1/2` of action `2` (in the unit `s = 1`). -/
noncomputable def lowestLine2 : ℤ → ℂ := fun _ => ((Real.sqrt 2 : ℝ) : ℂ)

/-- The lowest band with both directions occupied at action `1/4` each. -/
noncomputable def quarterPair : ℤ → ℂ := fun _ => ((1 / 2 : ℝ) : ℂ)

/-- One line on the band `m = 3/2` with action `1/3`. -/
noncomputable def overtoneThird : ℤ → ℂ := fun _ => ((Real.sqrt (1 / 3) : ℝ) : ℂ)

/-- **A lowest line of action `2` separates the circuit with its sign from the other three.** With
`s = 1`: `J_C = 1`, `I_C = 2`, `2E_C/ν = 2`; the circuit closing fails, the `4π` return, the
common phase and the temporal return pass. Mathematics. -/
theorem lowest_line_closings {ν : ℝ} (hν : ν ≠ 0) :
    colourJ {0} lowestLine2 = 1 ∧ colourI {0} lowestLine2 = 2 ∧
      2 * colourE ν {0} lowestLine2 / ν = 2 ∧
      ¬ (∃ n : ℤ, colourJ {0} lowestLine2 = (n + 1 / 2) * 1) ∧
      (∃ n : ℤ, 2 * colourJ {0} lowestLine2 = n * 1) ∧
      (∃ n : ℤ, colourI {0} lowestLine2 = n * 1) ∧
      (∃ n : ℤ, 2 * colourE ν {0} lowestLine2 / ν = n * 1) := by
  have hq : Complex.normSq (lowestLine2 0) = 2 := normSq_sqrt_ofReal (by norm_num)
  have hJ : colourJ {0} lowestLine2 = 1 := by
    rw [colourJ, Finset.sum_singleton, band_zero, hq]; norm_num
  have hI : colourI {0} lowestLine2 = 2 := by
    rw [colourI, Finset.sum_singleton, hq]
  have hE : 2 * colourE ν {0} lowestLine2 / ν = 2 := by
    rw [colourE, Finset.sum_singleton, band_zero, hq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      div_eq_iff hν]
    ring
  refine ⟨hJ, hI, hE, ?_, ⟨2, by rw [hJ]; norm_num⟩, ⟨2, by rw [hI]; norm_num⟩,
    ⟨2, by rw [hE]; norm_num⟩⟩
  rw [hJ]
  exact not_halfInt_one

/-- **Both lowest directions at `1/4` each separate the `4π` return from the common phase and the
temporal return.** With `s = 1`: `J_C = 0`, `I_C = 1/2`, `2E_C/ν = 1/2`; the `4π` return passes,
the common phase, the temporal return and the circuit with its sign fail. Mathematics. -/
theorem quarter_pair_closings {ν : ℝ} (hν : ν ≠ 0) :
    colourJ neutralBands quarterPair = 0 ∧ colourI neutralBands quarterPair = 1 / 2 ∧
      2 * colourE ν neutralBands quarterPair / ν = 1 / 2 ∧
      ¬ (∃ n : ℤ, colourJ neutralBands quarterPair = (n + 1 / 2) * 1) ∧
      (∃ n : ℤ, 2 * colourJ neutralBands quarterPair = n * 1) ∧
      ¬ (∃ n : ℤ, colourI neutralBands quarterPair = n * 1) ∧
      ¬ (∃ n : ℤ, 2 * colourE ν neutralBands quarterPair / ν = n * 1) := by
  have hq : ∀ b, Complex.normSq (quarterPair b) = 1 / 4 := fun b => by
    simp only [quarterPair, Complex.normSq_ofReal]; norm_num
  have hpair : (0 : ℤ) ∉ ({-1} : Finset ℤ) := by simp
  have hJ : colourJ neutralBands quarterPair = 0 := by
    rw [colourJ, neutralBands, Finset.sum_insert hpair, Finset.sum_singleton, hq, hq, band_zero,
      band_neg_one]
    ring
  have hI : colourI neutralBands quarterPair = 1 / 2 := by
    rw [colourI, neutralBands, Finset.sum_insert hpair, Finset.sum_singleton, hq, hq]
    norm_num
  have hE : 2 * colourE ν neutralBands quarterPair / ν = 1 / 2 := by
    rw [colourE, neutralBands, Finset.sum_insert hpair, Finset.sum_singleton, hq, hq, band_zero,
      band_neg_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), div_eq_iff hν]
    ring
  refine ⟨hJ, hI, hE, ?_, ⟨0, by rw [hJ]; norm_num⟩, ?_, ?_⟩
  · rw [hJ]; exact circuit_closing_excludes_zero one_ne_zero
  · rw [hI]; exact not_int_half
  · rw [hE]; exact not_int_half

/-- **One line on `m = 3/2` with action `1/3` separates the common phase from the temporal
return.** With `s = 1`: `J_C = 1/2`, `I_C = 1/3`, `2E_C/ν = 1`; the circuit with its sign, the `4π`
return and the temporal return pass, the common phase fails. Mathematics. -/
theorem overtone_closings {ν : ℝ} (hν : ν ≠ 0) :
    colourJ {1} overtoneThird = 1 / 2 ∧ colourI {1} overtoneThird = 1 / 3 ∧
      2 * colourE ν {1} overtoneThird / ν = 1 ∧
      (∃ n : ℤ, colourJ {1} overtoneThird = (n + 1 / 2) * 1) ∧
      (∃ n : ℤ, 2 * colourJ {1} overtoneThird = n * 1) ∧
      ¬ (∃ n : ℤ, colourI {1} overtoneThird = n * 1) ∧
      (∃ n : ℤ, 2 * colourE ν {1} overtoneThird / ν = n * 1) := by
  have hq : Complex.normSq (overtoneThird 1) = 1 / 3 := normSq_sqrt_ofReal (by norm_num)
  have hJ : colourJ {1} overtoneThird = 1 / 2 := by
    rw [colourJ, Finset.sum_singleton, band_one, hq]; norm_num
  have hI : colourI {1} overtoneThird = 1 / 3 := by
    rw [colourI, Finset.sum_singleton, hq]
  have hE : 2 * colourE ν {1} overtoneThird / ν = 1 := by
    rw [colourE, Finset.sum_singleton, band_one, hq, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      div_eq_iff hν]
    ring
  refine ⟨hJ, hI, hE, ⟨0, by rw [hJ]; norm_num⟩, ⟨1, by rw [hJ]; norm_num⟩, ?_,
    ⟨1, by rw [hE]; norm_num⟩⟩
  rw [hI]
  exact not_int_third

end CollapseFromObservation.Trips
