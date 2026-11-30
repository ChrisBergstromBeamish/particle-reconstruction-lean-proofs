import CollapseFromObservation.TripsWholeTurn

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# TRIP-1, Part B: the cycles of the circle spaces and the closing TRIP-PHASE gives on each

TRIP-PHASE (UNTRACED) gives a closing for a stated turn: one trip of action `A` adds the phase
`A/s`. It does not say which cycle of a space is its internal turn. The electric documents define
that turn (the value-plane turn of equation (2)). The documents of the four circle spaces (colour,
inertia, gravitational coupling, charge coupling) define several distinct cycles each and select
none (I-in: "Neither test has been physically selected for inertia"; I-gc: "GP2–GP4 give neither
that physical comparison for complete GC packets nor its unit or domain"; I-ec: "No such rotation or
calibration has been identified as the receiver's complete-packet action"; I-col: "These are
distinct cycles").

**The cycles, in canonical coefficients.** Each cycle the documents name moves the canonical
coefficients `b_j` along `b_j(t) = e^{−i w_j t} b_j` with rates `w_j`; its reading is
`∑_j w_j |b_j|²` (`reading`), and the canonical one-form `−Im ∑_j conj(b_j) ḃ_j` (I-col: "On each
real oscillator `P dx` differs from `−Im(z̄ dz)` by the exact differential `d(xP)/2`") is that reading
at every `t` (`orbitOneForm_eq`). So the action of the cycle through `T` is `T` times its reading
(`cycle_action`). The common phase of all coefficients has rates `1` and reading the positive action
`Q = ∑|b_j|²`; the time return has rates `ω_j`; a translation round the circle has rates given by
the signed harmonic. The documents name the common phase and the time return for inertia,
gravitational coupling and charge coupling, and the signed translation reading for gravitational
coupling (I-gc: "Neither is the signed internal translation reading") and colour; the translation
cycle for inertia and charge coupling is this unit's addition.

**Premises of every closing here:** ANCHOR-EXT (OBSERVED), ROUTE-TURN, TRIP-PHASE, EXIST-READING
(UNTRACED), TRIP-DOMAIN for an isolated wave (UNTRACED: the closing applies to a wave that makes its
own trips), the space's Form (UNTRACED), and the choice of the cycle as the internal turn, which the
documents do not make.

**What is proved here.**
* `cycle_wave_exists_iff`: on the anchor and TRIP-PHASE, for any cycle returning the wave times `σ`,
  the wave exists exactly when `σ e^{i T·reading/s} = 1`.
* The electric space: the value-plane turn (rates `±1` on the circular coefficients, reading `J_Q`)
  and the common oscillator phase (rates `1`, reading `I`) give different closings on I-q's own
  example, circular actions `2s/3, s/3` (`electric_cycles_differ`): the cycle is load-bearing, and the
  electric documents' choice of the value-plane turn is what puts CU-P11's form on `J_Q`.
* The periodic circle spaces (inertia, gravitational coupling, charge coupling, real waves on a
  periodic circle with integer degrees): the common phase, the time return through `2π/ν` and the
  translation through `2π` all return the wave exactly (`circle_common_returns`,
  `circle_time_returns`, `circle_translation_returns`); TRIP-PHASE turns each into a closing on its
  reading (`circle_closings`); and on I-in's own example (`J₁ = s/2, J₂ = s/4`) the common phase
  closing fails while the time closing passes (`inertia_cycles_differ`).

**What is not yet understood (rule 10).** For each circle space, which of its cycles is the internal
turn whose trips add, its unit `s`, and the domain of waves whose trips are open routes. The
documents define the cycles, not the turn.
-/

open Finset Filter Topology Real

namespace CollapseFromObservation.Trips

open CollapseFromObservation

variable {ι : Type*}

/-! ### Cycles of canonical coefficients -/

/-- The orbit of canonical coefficients under the cycle with rates `w`:
`b_j(t) = e^{−i w_j t} b_j`. -/
noncomputable def orbit (w : ι → ℝ) (b : ι → ℂ) (t : ℝ) (j : ι) : ℂ :=
  Complex.exp (((-(w j * t) : ℝ) : ℂ) * Complex.I) * b j

/-- The reading the cycle generates, `∑_j w_j |b_j|²`. -/
noncomputable def reading [Fintype ι] (w : ι → ℝ) (b : ι → ℂ) : ℝ :=
  ∑ j, w j * Complex.normSq (b j)

/-- The canonical one-form `−Im ∑_j conj(b_j(t)) ḃ_j(t)` on the tangent of the orbit at `t`. -/
noncomputable def orbitOneForm [Fintype ι] (w : ι → ℝ) (b : ι → ℂ) (t : ℝ) : ℝ :=
  -(∑ j, star (orbit w b t j) * deriv (fun t => orbit w b t j) t).im

theorem hasDerivAt_orbit (w : ι → ℝ) (b : ι → ℂ) (j : ι) (t : ℝ) :
    HasDerivAt (fun t => orbit w b t j) (((-w j : ℝ) : ℂ) * Complex.I * orbit w b t j) t := by
  have h1 : HasDerivAt (fun t : ℝ => (-(w j * t) : ℝ)) (-w j) t := by
    have h0 := (hasDerivAt_id t).const_mul (-w j)
    have e : (fun t : ℝ => (-(w j * t) : ℝ)) = fun y => -w j * id y := by
      funext y; simp only [id]; ring
    rw [e]
    convert h0 using 1
    ring
  have h2 := ((h1.ofReal_comp).mul_const Complex.I).cexp.mul_const (b j)
  unfold orbit
  convert h2 using 1
  ring

theorem normSq_orbit (w : ι → ℝ) (b : ι → ℂ) (t : ℝ) (j : ι) :
    Complex.normSq (orbit w b t j) = Complex.normSq (b j) := by
  unfold orbit
  rw [Complex.normSq_mul, normSq_exp_real_mul_I, one_mul]

theorem star_mul_real_I_mul (a : ℝ) (z : ℂ) :
    star z * ((a : ℂ) * Complex.I * z) = ((a * Complex.normSq z : ℝ) : ℂ) * Complex.I := by
  rw [Complex.star_def]
  have h : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
  push_cast
  calc (starRingEnd ℂ) z * ((a : ℂ) * Complex.I * z)
      = (a : ℂ) * Complex.I * ((starRingEnd ℂ) z * z) := by ring
    _ = (a : ℂ) * (Complex.normSq z : ℂ) * Complex.I := by rw [h]; ring

/-- **Along the orbit the one-form is the reading**, at every `t`. Mathematics. -/
theorem orbitOneForm_eq [Fintype ι] (w : ι → ℝ) (b : ι → ℂ) (t : ℝ) :
    orbitOneForm w b t = reading w b := by
  unfold orbitOneForm reading
  have h : ∀ j, star (orbit w b t j) * deriv (fun t => orbit w b t j) t =
      ((-w j * Complex.normSq (b j) : ℝ) : ℂ) * Complex.I := by
    intro j
    rw [(hasDerivAt_orbit w b j t).deriv, star_mul_real_I_mul, normSq_orbit]
  simp_rw [h]
  rw [Complex.im_sum]
  simp

/-- **The action of a cycle through `T` is `T` times its reading.** Mathematics. -/
theorem cycle_action [Fintype ι] (w : ι → ℝ) (b : ι → ℂ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, orbitOneForm w b t) = T * reading w b := by
  simp_rw [orbitOneForm_eq]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- If every coefficient picks up the same factor `σ` after `T`, the orbit returns the wave times
`σ`. -/
theorem orbit_eq_smul {w : ι → ℝ} {T : ℝ} {σ : ℂ}
    (h : ∀ j, Complex.exp (((-(w j * T) : ℝ) : ℂ) * Complex.I) = σ) (b : ι → ℂ) :
    (fun j => orbit w b T j) = σ • b := by
  funext j
  simp only [orbit, Pi.smul_apply, smul_eq_mul]
  rw [h j]

/-- **The closing TRIP-PHASE gives on a cycle.** On the anchor and TRIP-PHASE for a cycle of
rates `w` through `T` that returns the wave times `σ` (`‖σ‖ = 1`), the wave the trips leave exists
exactly when `σ e^{i T·reading/s} = 1`. Premises: ANCHOR-EXT (OBSERVED), ROUTE-TURN, TRIP-PHASE,
EXIST-READING (UNTRACED), TRIP-SIGN when `σ ≠ 1` (UNTRACED), and the choice of this cycle as the
internal turn (not defined by the documents for the circle spaces). -/
theorem cycle_wave_exists_iff [Fintype ι] {w : ι → ℝ} {b : ι → ℂ} {T s : ℝ} {σ : ℂ} (hσ : ‖σ‖ = 1)
    {R : TripRoutes} (hR : TripPhaseReturn s (∫ t in (0 : ℝ)..T, orbitOneForm w b t) σ R) :
    R.WaveExists ↔ σ * Complex.exp (((T * reading w b / s : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [cycle_action] at hR
  exact wave_exists_iff_return hσ hR

/-- For a cycle that returns the wave exactly and whose action is `2π` times a reading `K`, the
closing is the whole-turn test on `K`. -/
theorem closing_of_two_pi {s K : ℝ} {R : TripRoutes} (hR : TripPhaseReturn s (2 * π * K) 1 R) :
    R.WaveExists ↔ WholeTurn s K := by
  rw [← tripPhase_iff_return_one] at hR
  exact wave_exists_iff_wholeTurn hR

/-! ### The electric space: the value-plane turn and the common oscillator phase -/

/-- The rates of the electric value-plane turn on the circular coefficients `b_{n±}`: the turn
multiplies `b_{n+}` by `e^{−iψ}` and `b_{n−}` by `e^{iψ}` (I-q, "Which turn measures charge?"). -/
def electricTurnRates {M : ℕ} : Fin M × Bool → ℝ := fun j => if j.2 then 1 else -1

/-- The rates of the common oscillator phase: every coefficient turns together. -/
def commonRates {κ : Type*} : κ → ℝ := fun _ => 1

/-- The reading of the value-plane turn is the circulation `J_Q = ∑_n (|b_{n+}|² − |b_{n−}|²)`. -/
theorem reading_electricTurn {M : ℕ} (b : Fin M × Bool → ℂ) :
    reading electricTurnRates b =
      ∑ n, (Complex.normSq (b (n, true)) - Complex.normSq (b (n, false))) := by
  unfold reading electricTurnRates
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp
  ring

/-- I-q's example of one mode with circular actions `2s/3` and `s/3`, here with `s = 1`. -/
noncomputable def thirdsMode : Fin 1 × Bool → ℂ :=
  fun j => if j.2 then ((Real.sqrt (2 / 3) : ℝ) : ℂ) else ((Real.sqrt (1 / 3) : ℝ) : ℂ)

theorem normSq_sqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : Complex.normSq ((Real.sqrt x : ℝ) : ℂ) = x := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt hx]

/-- **The electric cycle is load-bearing** (I-q: "With circular actions `2s_*/3, s_*/3`, the ordinary
action is `s_*` and the signed action is `s_*/3`"). On that mode, with `s = 1`: the common oscillator
phase reads `1` and passes the whole-turn test; the value-plane turn reads `1/3` and fails it. So
TRIP-PHASE on the common phase would pass the third, and TRIP-PHASE on the value-plane turn excludes
it. Mathematics. -/
theorem electric_cycles_differ :
    reading commonRates thirdsMode = 1 ∧ WholeTurn 1 (reading commonRates thirdsMode) ∧
      reading electricTurnRates thirdsMode = 1 / 3 ∧
      ¬ WholeTurn 1 (reading electricTurnRates thirdsMode) := by
  have hc : reading commonRates thirdsMode = 1 := by
    unfold reading commonRates thirdsMode
    rw [Fintype.sum_prod_type]
    simp
    norm_num
  have ht : reading electricTurnRates thirdsMode = 1 / 3 := by
    rw [reading_electricTurn]
    simp [thirdsMode]
    norm_num
  refine ⟨hc, ?_, ht, ?_⟩
  · rw [hc, wholeTurn_iff one_ne_zero]; exact ⟨1, by simp⟩
  · rw [ht, wholeTurn_iff one_ne_zero]
    rintro ⟨m, hm⟩
    have h3 : (3 * m : ℝ) = 1 := by linarith
    have h3' : (3 * m : ℤ) = 1 := by exact_mod_cast h3
    omega

/-! ### The periodic circle spaces: inertia, gravitational coupling, charge coupling -/

/-- On a periodic circle every degree is a whole number of windings: `e^{−2πi n} = 1`. -/
theorem exp_neg_int_two_pi (n : ℤ) : Complex.exp (((-((n : ℝ) * (2 * π)) : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨-n, by push_cast; ring⟩

/-- **The common phase returns the wave exactly** after `2π`. -/
theorem circle_common_returns (b : ι → ℂ) : (fun j => orbit commonRates b (2 * π) j) = b := by
  have h := orbit_eq_smul (w := commonRates) (T := 2 * π) (σ := 1)
    (fun j => by simpa [commonRates] using exp_neg_int_two_pi 1) b
  rw [h, one_smul]

/-- **The time return**: with frequencies `ν n_j` (integer degrees `n_j`), the evolution through
`2π/ν` returns the wave exactly. -/
theorem circle_time_returns {ν : ℝ} (hν : ν ≠ 0) (deg : ι → ℕ) (b : ι → ℂ) :
    (fun j => orbit (fun j => ν * deg j) b (2 * π / ν) j) = b := by
  have h := orbit_eq_smul (w := fun j => ν * deg j) (T := 2 * π / ν) (σ := 1) (fun j => by
    have e : ν * (deg j : ℝ) * (2 * π / ν) = ((deg j : ℤ) : ℝ) * (2 * π) := by
      push_cast; field_simp
    rw [e]; exact exp_neg_int_two_pi _) b
  rw [h, one_smul]

/-- **The translation round the circle**: with signed integer harmonics `k_j`, the translation through
`2π` returns the wave exactly. -/
theorem circle_translation_returns (k : ι → ℤ) (b : ι → ℂ) :
    (fun j => orbit (fun j => (k j : ℝ)) b (2 * π) j) = b := by
  have h := orbit_eq_smul (w := fun j => (k j : ℝ)) (T := 2 * π) (σ := 1)
    (fun j => exp_neg_int_two_pi (k j)) b
  rw [h, one_smul]

/-- **The closing on each periodic-circle cycle, on TRIP-PHASE.** For the common phase (reading the
positive action `Q = ∑|b_j|²`), the time return through `2π/ν` (reading `E/ν = ∑ n_j|b_j|²`), and the
translation through `2π` (reading the signed translation `∑ k_j|b_j|²`), each returning the wave
exactly, the wave the trips leave exists exactly when that reading passes the whole-turn test.
Premises: ANCHOR-EXT (OBSERVED), ROUTE-TURN, TRIP-PHASE, EXIST-READING (UNTRACED), and the choice of
the cycle as the internal turn (not defined by the documents). -/
theorem circle_closings [Fintype ι] {s ν : ℝ} (hν : ν ≠ 0) (deg : ι → ℕ) (k : ι → ℤ) (b : ι → ℂ)
    {R₁ R₂ R₃ : TripRoutes}
    (h₁ : TripPhase s (∫ t in (0 : ℝ)..(2 * π), orbitOneForm commonRates b t) R₁)
    (h₂ : TripPhase s (∫ t in (0 : ℝ)..(2 * π / ν), orbitOneForm (fun j => ν * deg j) b t) R₂)
    (h₃ : TripPhase s (∫ t in (0 : ℝ)..(2 * π), orbitOneForm (fun j => (k j : ℝ)) b t) R₃) :
    (R₁.WaveExists ↔ WholeTurn s (∑ j, Complex.normSq (b j))) ∧
    (R₂.WaveExists ↔ WholeTurn s (∑ j, (deg j : ℝ) * Complex.normSq (b j))) ∧
    (R₃.WaveExists ↔ WholeTurn s (∑ j, (k j : ℝ) * Complex.normSq (b j))) := by
  rw [cycle_action] at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩
  · have e : 2 * π * reading commonRates b = 2 * π * ∑ j, Complex.normSq (b j) := by
      simp [reading, commonRates]
    rw [e] at h₁; exact wave_exists_iff_wholeTurn h₁
  · have e : 2 * π / ν * reading (fun j => ν * deg j) b =
        2 * π * ∑ j, (deg j : ℝ) * Complex.normSq (b j) := by
      unfold reading
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [e] at h₂; exact wave_exists_iff_wholeTurn h₂
  · exact wave_exists_iff_wholeTurn h₃

/-- I-in's example, two degrees with cycle actions `J₁ = s/2` and `J₂ = s/4`, here with `s = 1`. -/
noncomputable def inertiaExample : Fin 2 → ℂ := ![((Real.sqrt (1 / 2) : ℝ) : ℂ), (1 / 2 : ℂ)]

/-- The degrees of I-in's example. -/
def inertiaDegrees : Fin 2 → ℕ := ![1, 2]

/-- **The inertia cycles are load-bearing** (I-in: "For example `J₁=s/2, J₂=s/4` gives `Q=3s/4` and
`E_*/ν=s` at the same ordinary return. The two proposed action-phase tests distinguish these very
same data."). With `s = 1`: the common phase reads `3/4` and fails the whole-turn test; the time
return reads `1` and passes it. Mathematics. -/
theorem inertia_cycles_differ :
    ∑ j, Complex.normSq (inertiaExample j) = 3 / 4 ∧
      ¬ WholeTurn 1 (∑ j, Complex.normSq (inertiaExample j)) ∧
      ∑ j, (inertiaDegrees j : ℝ) * Complex.normSq (inertiaExample j) = 1 ∧
      WholeTurn 1 (∑ j, (inertiaDegrees j : ℝ) * Complex.normSq (inertiaExample j)) := by
  have hQ : ∑ j, Complex.normSq (inertiaExample j) = 3 / 4 := by
    simp [Fin.sum_univ_two, inertiaExample]; norm_num
  have hE : ∑ j, (inertiaDegrees j : ℝ) * Complex.normSq (inertiaExample j) = 1 := by
    simp [Fin.sum_univ_two, inertiaExample, inertiaDegrees]; norm_num
  refine ⟨hQ, ?_, hE, ?_⟩
  · rw [hQ, wholeTurn_iff one_ne_zero]
    rintro ⟨m, hm⟩
    have h4 : (4 * m : ℝ) = 3 := by linarith
    have h4' : (4 * m : ℤ) = 3 := by exact_mod_cast h4
    omega
  · rw [hE, wholeTurn_iff one_ne_zero]; exact ⟨1, by simp⟩

end CollapseFromObservation.Trips
