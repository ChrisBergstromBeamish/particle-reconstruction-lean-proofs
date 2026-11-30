import Quarks.Up.Targets.Inertia
import Patterns.Analysis.Inertia
import Pilot.R.Centre
import Pilot.MA.Closures

/-!
# The inertia wave of the prepared whole and the centre response of its carried stores (QS-07)

**HINT.** Chris, 16 November 2026, msg_112, OPL-0108, also located at BN-E15. No ruling ID was
supplied. Word for word, as `III-up.md` ("The question and the author's setup") gives it:

> This is an important point... Only afterwards do we look at it and ask whether it looks like three smaller patterns inside
> I don't think it has the three patterns, just what is observed. That said, you might see the patterns if you take the fourier transform (or the equivalent for the internal space).  The stability comes from the small amount of admissable possibilities that are passed from granularity to collapse.

**HINT.** The author on three words, as supplied for this sequence (no ruling ID was supplied):

> mass doesn't exist. Mass is actually a collection of attributes that humans have attributed to "one thing" or "what is".

**The setup, in the source's words** (`III-up.md` section III-09): "The worked preparation is one
tagged proton at one place in a flat local laboratory." Its inertia row: "Lowest circle mode of
energy `E_I > 0`", read as "`E_I`; centre response through the carried total `E₀`". "Let `X(T)` be
the external centre of the whole on `M^{3,1}`, with laboratory clock `T` and constant velocity `V`."
No Collapse is constructed, tested or used in this step.

**What this step does.** It constructs the circle mode on the centre's own clock (the wave, its
derivatives, the free equation, the mean-zero domain, its energy by quadrature at every own-clock
reading, its cycle action), distinguishes the centre clock `k(V)` from the internal readings (the
laboratory history of the same carried preparation advances its phase at `k n ν`, while its
own-clock energy, action, degree and amplitude are the same at every velocity), derives the centre
response from the own-clock action (`∂_k L = −E₀`, `P = E₀V/(C²k)`, `H = E₀/k`,
`H² − C²P² = E₀²`), verifies the carried-energy coefficient at zero speed (`E₀/C²`) and at nonzero
speed (`E₀/(C²k³)` along the motion, `E₀/(C²k)` across it), tests one carried preparation at
`V = 0` and `V = 3C/5`, and exhibits what one centre sum fixes and what it leaves: the carried
total, and nothing of its allocation among the carried stores (`n − 1` free directions). The
physical allocation stops at the missing ownership map (`Leaf.ownership_map`, kind R).

**Labels.** The circle, its action and its mean-zero domain are IP1, IP2 and IP4 (UNTRACED). The
clock `k = √(1 − V²/C²)` is IP3's clock, an IMPORT from local special relativity, and for a moving
whole RP premise 2 (held by the author; IMPORT where named). The coupling of the wave's action to
that clock, `L = k L_*(u, u_t/k)`, is IP3's coupling (UNTRACED). The ownership of the stores
carried on the centre clock is WM ownership (UNTRACED). Every theorem below is mathematics on these
Forms and assumes none of them; each closure's physical reading is conditional on the atoms its
claim names in `claims.json`.
-/

namespace Quarks.Up.Inertia

noncomputable section

open Real Quarks.Core.Types.Inertia Quarks.Core.Types.Inertia.Port

/-! ## The circle mode on the centre's own clock -/

/-- The standing circle mode of degree `n`, amplitude `A`, own-clock phase `δ` and orientation `θ₀`,
on the centre's own clock `τ`: `u(τ, θ) = A √2 cos n(θ − θ₀) cos(nντ + δ)` (`I-in.md` (G2);
manuscript section 2.5). -/
def circleWave (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) : ℝ :=
  A * √2 * cos (n * (θ - θ₀)) * cos (n * ν * τ + δ)

/-- Its own-clock velocity `u_τ`. -/
def circleWaveDot (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) : ℝ :=
  -(A * √2 * cos (n * (θ - θ₀)) * (n * ν) * sin (n * ν * τ + δ))

/-- Its slope `u_θ`. -/
def circleWaveSlope (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) : ℝ :=
  -(A * √2 * n * sin (n * (θ - θ₀)) * cos (n * ν * τ + δ))

/-- The energy by quadrature, `E_* = (κ/2) ∫ (u_τ² + ν² u_θ²) dμ` with `dμ = dθ/(2π)`
(`I-in.md` (G1)), of own-clock velocity data `ut` and slope data `uθ`. -/
def quadEnergy (κ ν : ℝ) (ut uθ : ℝ → ℝ) : ℝ :=
  κ / 2 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (ut θ ^ 2 + ν ^ 2 * uθ θ ^ 2))

/-- The amplitude that gives a mode of degree `n` the energy `E`: `A = √(2E/κ)/(nν)`
(`I-in.md`, "On that inertia branch a supplied target rest energy fixes `|A|`"). -/
def amplitudeFor (κ ν E : ℝ) (n : ℕ) : ℝ := √(2 * E / κ) / (n * ν)

/-- The pilot's coupled action (`Patterns.Analysis.Inertia.CoupledAction`, `L = k L_*(u, u_t/k)` at
fixed laboratory data) at the laboratory data of the circle mode at own-clock reading `τ`, carried at
velocity `V`: `T = ∫u_t² dμ = k(V)² ∫u_τ² dμ` (the laboratory velocity is `u_t = k u_τ`) and
`G = ∫u_θ² dμ`. -/
def modeCoupledAction (κ ν A δ θ₀ τ : ℝ) (n : ℕ) (C V : ℝ) (hC : 0 < C) :
    Patterns.Analysis.Inertia.CoupledAction where
  κ := κ
  ν := ν
  T := clockRate V C ^ 2 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), circleWaveDot A ν δ θ₀ n τ θ ^ 2)
  G := 1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), circleWaveSlope A ν δ θ₀ n τ θ ^ 2
  C := C
  hC := hC

/-- The total of `n` stores, the linear map `e ↦ Σᵢ eᵢ` (the reading that one centre measurement
supplies, `III-up.md` section III-09, "a centre measurement at one velocity fixes one sum"). -/
def totalMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

namespace Lemma

/-! ### The wave, its equation, its domain and its energy -/

/-- The own-clock derivative of the circle mode is `circleWaveDot`. -/
theorem wave_time_deriv (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) :
    HasDerivAt (fun τ => circleWave A ν δ θ₀ n τ θ) (circleWaveDot A ν δ θ₀ n τ θ) τ := by
  have h := (((hasDerivAt_id τ).const_mul ((n : ℝ) * ν)).add_const δ).cos.const_mul
    (A * √2 * cos (n * (θ - θ₀)))
  convert h using 1
  · funext s; simp [circleWave]
  · simp [circleWaveDot]; ring

/-- The angular derivative of the circle mode is `circleWaveSlope`. -/
theorem wave_angle_deriv (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) :
    HasDerivAt (fun θ => circleWave A ν δ θ₀ n τ θ) (circleWaveSlope A ν δ θ₀ n τ θ) θ := by
  have h := ((((hasDerivAt_id θ).sub_const θ₀).const_mul (n : ℝ)).cos.const_mul (A * √2)).mul_const
    (cos (n * ν * τ + δ))
  convert h using 1
  · funext s; simp [circleWave]
  · simp only [circleWaveSlope, id]; ring

/-- **The free equation `u_ττ = ν² u_θθ`** (IP2, `I-in.md` (G1)): the second own-clock derivative is
`−(nν)² u`, the second angular derivative is `−n² u`. -/
theorem wave_equation (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) :
    HasDerivAt (fun τ => circleWaveDot A ν δ θ₀ n τ θ) (-((n * ν) ^ 2) * circleWave A ν δ θ₀ n τ θ) τ ∧
      HasDerivAt (fun θ => circleWaveSlope A ν δ θ₀ n τ θ) (-((n : ℝ) ^ 2) * circleWave A ν δ θ₀ n τ θ) θ ∧
      -((n * ν) ^ 2) * circleWave A ν δ θ₀ n τ θ = ν ^ 2 * (-((n : ℝ) ^ 2) * circleWave A ν δ θ₀ n τ θ) := by
  refine ⟨?_, ?_, by ring⟩
  · have h := (((hasDerivAt_id τ).const_mul ((n : ℝ) * ν)).add_const δ).sin.const_mul
      (-(A * √2 * cos (n * (θ - θ₀)) * (n * ν)))
    convert h using 1
    · funext s; simp [circleWaveDot]
    · simp [circleWave]; ring
  · have h := ((((hasDerivAt_id θ).sub_const θ₀).const_mul (n : ℝ)).sin.const_mul
      (-(A * √2 * n))).mul_const (cos (n * ν * τ + δ))
    convert h using 1
    · funext s; simp [circleWaveSlope]
    · simp [circleWave]; ring

/-- The circle mode returns after one whole turn of the circle (IP1: no seam, no endpoint). -/
theorem wave_periodic (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) :
    circleWave A ν δ θ₀ n τ (θ + 2 * π) = circleWave A ν δ θ₀ n τ θ := by
  unfold circleWave
  have : (n : ℝ) * (θ + 2 * π - θ₀) = n * (θ - θ₀) + (n : ℕ) * (2 * π) := by ring
  rw [this, Real.cos_add_nat_mul_two_pi]

/-- **The mean-zero domain** (IP4, `∫u dμ = ∫π dμ = 0`): the circle mode and its own-clock velocity
integrate to zero over the circle at every own-clock reading. -/
theorem wave_mean_zero (A ν δ θ₀ τ : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ θ in (0:ℝ)..(2 * π), circleWave A ν δ θ₀ n τ θ) = 0 ∧
      (∫ θ in (0:ℝ)..(2 * π), circleWaveDot A ν δ θ₀ n τ θ) = 0 := by
  have hz := Patterns.Analysis.Inertia.integral_cos_int_two_pi (n : ℤ) (by exact_mod_cast hn.ne')
    (n * θ₀)
  have e : ∀ θ : ℝ, cos (n * (θ - θ₀)) = cos (((n : ℤ) : ℝ) * θ - n * θ₀) := fun θ => by
    push_cast; ring_nf
  constructor
  · have h : ∀ θ, circleWave A ν δ θ₀ n τ θ =
        (A * √2 * cos (n * ν * τ + δ)) * cos (((n : ℤ) : ℝ) * θ - n * θ₀) := fun θ => by
      unfold circleWave; rw [e]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, hz, mul_zero]
  · have h : ∀ θ, circleWaveDot A ν δ θ₀ n τ θ =
        (-(A * √2 * (n * ν) * sin (n * ν * τ + δ))) * cos (((n : ℤ) : ℝ) * θ - n * θ₀) := fun θ => by
      unfold circleWaveDot; rw [e]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, hz, mul_zero]

/-- **The energy by quadrature at every own-clock reading** (`I-in.md` (G2)): the circle mode has
`E_* = κA²n²ν²/2 = modeEnergy κ A ν n` at every `τ`, by name from the certified
`Patterns.Analysis.Inertia.standing_energy`. -/
theorem wave_energy (κ ν A δ θ₀ τ : ℝ) {n : ℕ} (hn : 0 < n) :
    quadEnergy κ ν (circleWaveDot A ν δ θ₀ n τ) (circleWaveSlope A ν δ θ₀ n τ) = modeEnergy κ A ν n := by
  unfold quadEnergy circleWaveDot circleWaveSlope modeEnergy
  exact Patterns.Analysis.Inertia.standing_energy hn

/-- The two quadratures of the circle mode separately: `∫u_τ² dμ = A²n²ν² sin²D` and
`∫u_θ² dμ = A²n² cos²D`, `D = nντ + δ`. -/
theorem wave_quadratures (A ν δ θ₀ τ : ℝ) {n : ℕ} (hn : 0 < n) :
    1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), circleWaveDot A ν δ θ₀ n τ θ ^ 2 =
        A ^ 2 * n ^ 2 * ν ^ 2 * sin (n * ν * τ + δ) ^ 2 ∧
      1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), circleWaveSlope A ν δ θ₀ n τ θ ^ 2 =
        A ^ 2 * n ^ 2 * cos (n * ν * τ + δ) ^ 2 := by
  obtain ⟨hc, hs⟩ := Patterns.Analysis.Inertia.integral_cos_sq_nat hn θ₀
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  constructor
  · have h : ∀ θ, circleWaveDot A ν δ θ₀ n τ θ ^ 2 =
        (2 * A ^ 2 * n ^ 2 * ν ^ 2 * sin (n * ν * τ + δ) ^ 2) * cos (n * (θ - θ₀)) ^ 2 := fun θ => by
      unfold circleWaveDot; simp only [neg_sq, mul_pow, h2]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, hc]
    field_simp
  · have h : ∀ θ, circleWaveSlope A ν δ θ₀ n τ θ ^ 2 =
        (2 * A ^ 2 * n ^ 2 * cos (n * ν * τ + δ) ^ 2) * sin (n * (θ - θ₀)) ^ 2 := fun θ => by
      unfold circleWaveSlope; simp only [neg_sq, mul_pow, h2]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, hs]
    field_simp

/-- The cycle action of the mode, `J = (1/2π) ∮ p dz = E/(nν)` (`I-in.md` (N2)), by name from the
certified `Patterns.Analysis.Inertia.standing_action`. -/
theorem wave_action (κ ν A : ℝ) {n : ℕ} (hn : 0 < n) (hν : 0 < ν) :
    1 / (2 * π) * ∫ D in (0:ℝ)..(2 * π), (-(κ * A * n * ν * Real.sin D)) * (-(A * Real.sin D)) =
      modeEnergy κ A ν n / (n * ν) :=
  Patterns.Analysis.Inertia.standing_action hn hν

/-- **A standing wave for every positive store energy, on the wave itself.** For `κ, ν > 0`, every
degree `n ≥ 1` and every positive energy `E`, the solved circle mode with `A = √(2E/κ)/(nν)` has
energy `E` by quadrature at every own-clock reading, every phase and every orientation. -/
theorem standing_wave_on_wave {κ ν E : ℝ} {n : ℕ} (hκ : 0 < κ) (hν : 0 < ν) (hE : 0 < E) (hn : 0 < n)
    (δ θ₀ τ : ℝ) :
    quadEnergy κ ν (circleWaveDot (amplitudeFor κ ν E n) ν δ θ₀ n τ)
      (circleWaveSlope (amplitudeFor κ ν E n) ν δ θ₀ n τ) = E := by
  rw [wave_energy κ ν _ δ θ₀ τ hn]
  unfold modeEnergy amplitudeFor
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- The averaged own-clock Lagrangian of the solved mode is zero: `L_* = (κ/2)(∫u_τ² − ν²∫u_θ²) dμ`
on the mode is `(κ/2)A²n²ν²(sin²D − cos²D)`, whose average over one cycle of `D` vanishes. Inserting
the solved wave into the unvaried action and averaging loses the centre response; varying at fixed
wave data first keeps it (`I-in.md`, after (G3)). -/
theorem averaged_lagrangian_zero (κ ν A : ℝ) (n : ℕ) :
    1 / (2 * π) * ∫ D in (0:ℝ)..(2 * π),
      κ / 2 * (A ^ 2 * n ^ 2 * ν ^ 2 * sin D ^ 2 - ν ^ 2 * (A ^ 2 * n ^ 2 * cos D ^ 2)) = 0 := by
  have e : ∀ D : ℝ, κ / 2 * (A ^ 2 * n ^ 2 * ν ^ 2 * sin D ^ 2 - ν ^ 2 * (A ^ 2 * n ^ 2 * cos D ^ 2)) =
      (κ / 2 * A ^ 2 * n ^ 2 * ν ^ 2) * (sin D ^ 2 - cos D ^ 2) := fun D => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, integral_sin_sq,
    integral_cos_sq]
  · simp
  · exact (continuous_sin.pow 2).intervalIntegrable _ _
  · exact (continuous_cos.pow 2).intervalIntegrable _ _

/-- **Coherent contributions to one circle add with their cross term** (`I-in.md` (V1) paragraph;
manuscript section 2.5, "Coherent waves on one circle add with their cross term"):
`E_*[u + w] = E_*[u] + E_*[w] + κ ∫(u_τ w_τ + ν² u_θ w_θ) dμ` for continuous data. -/
theorem coherent_cross_term (κ ν : ℝ) {ut uθ wt wθ : ℝ → ℝ} (h1 : Continuous ut) (h2 : Continuous uθ)
    (h3 : Continuous wt) (h4 : Continuous wθ) :
    quadEnergy κ ν (fun θ => ut θ + wt θ) (fun θ => uθ θ + wθ θ) =
      quadEnergy κ ν ut uθ + quadEnergy κ ν wt wθ +
        κ * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (ut θ * wt θ + ν ^ 2 * (uθ θ * wθ θ))) := by
  unfold quadEnergy
  have e : ∀ θ, (ut θ + wt θ) ^ 2 + ν ^ 2 * (uθ θ + wθ θ) ^ 2 =
      (ut θ ^ 2 + ν ^ 2 * uθ θ ^ 2) + (wt θ ^ 2 + ν ^ 2 * wθ θ ^ 2) +
        2 * (ut θ * wt θ + ν ^ 2 * (uθ θ * wθ θ)) := fun θ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The two cases of `coherent_cross_term` (`I-in.md`): equal contributions give `E_*[2u] = 4E_*[u]`;
opposite contributions give zero. -/
theorem coherent_equal_opposite (κ ν : ℝ) (ut uθ : ℝ → ℝ) :
    quadEnergy κ ν (fun θ => ut θ + ut θ) (fun θ => uθ θ + uθ θ) = 4 * quadEnergy κ ν ut uθ ∧
      quadEnergy κ ν (fun θ => ut θ + -ut θ) (fun θ => uθ θ + -uθ θ) = 0 := by
  unfold quadEnergy
  constructor
  · have e : ∀ θ, (ut θ + ut θ) ^ 2 + ν ^ 2 * (uθ θ + uθ θ) ^ 2 = 4 * (ut θ ^ 2 + ν ^ 2 * uθ θ ^ 2) :=
      fun θ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul]
    ring
  · simp

/-! ### The centre clock and the internal readings -/

/-- The centre clock is positive on the timelike branch, by name from the certified
`Patterns.Analysis.Inertia.CoupledAction.clock_pos`. -/
theorem clock_pos {V C : ℝ} (hC : 0 < C) (hV : |V| < C) : 0 < clockRate V C :=
  (⟨0, 0, 0, 0, C, hC⟩ : Patterns.Analysis.Inertia.CoupledAction).clock_pos hV

/-- `k² = 1 − V²/C²` on the timelike branch (`CoupledAction.clock_sq`). -/
theorem clock_sq {V C : ℝ} (hC : 0 < C) (hV : |V| < C) : clockRate V C ^ 2 = 1 - V ^ 2 / C ^ 2 :=
  (⟨0, 0, 0, 0, C, hC⟩ : Patterns.Analysis.Inertia.CoupledAction).clock_sq hV

/-- `dk/dV = −V/(C²k)` (`CoupledAction.hasDerivAt_clock`). -/
theorem clock_deriv {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    HasDerivAt (fun V => clockRate V C) (-(V / (C ^ 2 * clockRate V C))) V :=
  (⟨0, 0, 0, 0, C, hC⟩ : Patterns.Analysis.Inertia.CoupledAction).hasDerivAt_clock hV

/-- At zero speed the centre clock runs at the laboratory rate. -/
theorem clock_zero (C : ℝ) : clockRate 0 C = 1 := by simp [clockRate]

/-- **The laboratory history of the carried preparation.** A centre at velocity `V` runs its own
clock at `τ = k t`; the laboratory history `t ↦ u(k t, θ)` of the same circle mode has laboratory
velocity `k u_τ`. -/
theorem lab_history (A ν δ θ₀ k : ℝ) (n : ℕ) (t θ : ℝ) :
    HasDerivAt (fun t => circleWave A ν δ θ₀ n (k * t) θ) (k * circleWaveDot A ν δ θ₀ n (k * t) θ) t := by
  have h := (wave_time_deriv A ν δ θ₀ n (k * t) θ).comp t ((hasDerivAt_id t).const_mul k)
  exact h.congr_deriv (by ring)

/-- **The centre clock is not an internal reading.** On the laboratory clock the same mode is the
mode of rate `kν`: its phase advances at `k n ν` (`I-in.md`, "The internal phase advances at `qω_n`
on the laboratory clock"). -/
theorem lab_rate (A ν δ θ₀ k : ℝ) (n : ℕ) (t θ : ℝ) :
    circleWave A ν δ θ₀ n (k * t) θ = circleWave A (k * ν) δ θ₀ n t θ := by
  unfold circleWave; ring_nf

/-- **The internal readings are the same at every velocity.** For any laboratory velocity data `ut`
that is the laboratory-time derivative of the laboratory history `t ↦ u(k t, θ)` at every `θ` (so, by
`lab_history`, `ut = k u_τ`), the own-clock energy read with `u_τ = u_t/k` at any clock rate `k ≠ 0`
is the mode's energy `κA²n²ν²/2` at every laboratory reading `t`. -/
theorem own_clock_readings_from_lab (κ ν A δ θ₀ k t : ℝ) {n : ℕ} (hn : 0 < n) (hk : k ≠ 0)
    (ut : ℝ → ℝ) (hut : ∀ θ, HasDerivAt (fun t => circleWave A ν δ θ₀ n (k * t) θ) (ut θ) t) :
    quadEnergy κ ν (fun θ => ut θ / k) (circleWaveSlope A ν δ θ₀ n (k * t)) = modeEnergy κ A ν n := by
  have h : ∀ θ, ut θ / k = circleWaveDot A ν δ θ₀ n (k * t) θ := fun θ => by
    rw [(hut θ).unique (lab_history A ν δ θ₀ k n t θ)]; field_simp
  simp_rw [h]
  exact wave_energy κ ν A δ θ₀ (k * t) hn

/-- **Every centre reading depends on the speed only through `V/C`** (the author's HINT msg_872: "C
can be the units that all speed is expressed as"): `k(V, C) = k(V/C, 1)`, `C·P(E, V, C) = P(E, V/C, 1)`
and `H(E, V, C) = H(E, V/C, 1)`. -/
theorem speed_in_units_of_C (E V : ℝ) {C : ℝ} (hC : 0 < C) :
    clockRate V C = clockRate (V / C) 1 ∧ C * centreMomentum E V C = centreMomentum E (V / C) 1 ∧
      centreEnergy E V C = centreEnergy E (V / C) 1 := by
  have hC0 : C ≠ 0 := hC.ne'
  have hk : clockRate V C = clockRate (V / C) 1 := by
    unfold clockRate; congr 1; field_simp
  refine ⟨hk, ?_, ?_⟩
  · unfold centreMomentum; rw [hk]; field_simp
  · unfold centreEnergy; rw [hk]

/-! ### The own-clock action and the centre response -/

/-- **The own-clock derivative** (`I-in.md` (V1), `III-up.md` III-09 "Centre"), for a store whose
velocity `ẏ` lies in any real normed space `W` (the store's own coordinates, one component or many):
for a rest Lagrangian `L₀` (at the store's fixed coordinates `y`) with velocity derivative `D` at
`w = (1/k)ẏ`, the own-clock action `k L₀((1/k)ẏ)` has `∂_k = L₀(w) − D w` at fixed `ẏ`, the negative
of the store's own energy `E = D w − L₀(w)`. By name, the certified shared step
`Pilot.R.Cent.centre_deriv`. -/
theorem own_clock_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L₀ : W → ℝ)
    (D : W →L[ℝ] ℝ) (ydot : W) {k : ℝ} (hk : k ≠ 0) (hL : HasFDerivAt L₀ D ((1 / k) • ydot)) :
    HasDerivAt (fun k => k * L₀ ((1 / k) • ydot)) (L₀ ((1 / k) • ydot) - D ((1 / k) • ydot)) k :=
  Pilot.R.Cent.centre_deriv L₀ D ydot hk hL

/-- The one-component case of `own_clock_deriv`, in the Core form `ownClockAction`. -/
theorem own_clock_deriv_scalar (L₀ : ℝ → ℝ) (d ydot : ℝ) {k : ℝ} (hk : k ≠ 0)
    (hL : HasDerivAt L₀ d (ydot / k)) :
    HasDerivAt (fun k => ownClockAction L₀ ydot k) (L₀ (ydot / k) - d * (ydot / k)) k := by
  have e : ∀ q : ℝ, (1 / q) • ydot = ydot / q := fun q => by rw [smul_eq_mul]; ring
  have hF : HasFDerivAt L₀ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) ((1 / k) • ydot) := by
    rw [e]; exact hL.hasFDerivAt
  have h := own_clock_deriv L₀ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) ydot hk hF
  simp only [e] at h
  have hfun : (fun k => ownClockAction L₀ ydot k) = fun q => q * L₀ (ydot / q) := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
  ring

/-- **Carried stores add once each** (`I-in.md` (V1); `III-up.md` III-09, "Distinct carried stores
add their energies once each"). For a finite family of stores, store `i` with its own coordinates'
velocity `ẏᵢ` in its own real normed space `Wᵢ`, own-clock action `k L₀ᵢ((1/k)ẏᵢ)` weighted by `χᵢ`,
and a laboratory-clock action `Lᵢ^lab` (no centre dependence) weighted by `1 − χᵢ`: the centre
derivative is `−Σ χᵢ Eᵢ`, `Eᵢ = Dᵢwᵢ − L₀ᵢ(wᵢ)`. A store off the centre clock contributes nothing;
each store on it contributes its own energy once. The weights and energies are any real numbers: an
interaction or binding term enters as one more term (with no velocity dependence, `L₀ = −U`, `D = 0`,
its own energy `U` at its actual sign), counted once, so no bound `0 ≤ eᵢ ≤ E₀` follows from the
total; two readings of one store are one term (`III-up.md` III-09, "Two readouts describe the same
store in one case only ... enter once"). -/
theorem carried_stores_deriv {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] (χ : ι → ℝ) (L₀ : ∀ i, W i → ℝ)
    (D : ∀ i, W i →L[ℝ] ℝ) (ydot : ∀ i, W i) (Llab : ι → ℝ) {k : ℝ} (hk : k ≠ 0)
    (hL : ∀ i, HasFDerivAt (L₀ i) (D i) ((1 / k) • ydot i)) :
    HasDerivAt (fun k => ∑ i, (χ i * (k * L₀ i ((1 / k) • ydot i)) + (1 - χ i) * Llab i))
      (-∑ i, χ i * (D i ((1 / k) • ydot i) - L₀ i ((1 / k) • ydot i))) k := by
  have h : HasDerivAt (fun k => ∑ i, (χ i * (k * L₀ i ((1 / k) • ydot i)) + (1 - χ i) * Llab i))
      (∑ i, χ i * (L₀ i ((1 / k) • ydot i) - D i ((1 / k) • ydot i))) k :=
    HasDerivAt.fun_sum fun i _ =>
      ((own_clock_deriv (L₀ i) (D i) (ydot i) hk (hL i)).const_mul (χ i)).add_const _
  convert h using 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The centre reads the carried sum.** On the timelike branch, with `k = k(V)`, the centre action
of the family of `carried_stores_deriv` (each store with its own velocity space) has velocity
derivative `E₀V/(C²k)` with `E₀ = Σ χᵢ Eᵢ`: the centre momentum of the carried total
(`III-up.md` III-09). -/
theorem carried_centre_momentum {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] (χ : ι → ℝ) (L₀ : ∀ i, W i → ℝ)
    (D : ∀ i, W i →L[ℝ] ℝ) (ydot : ∀ i, W i) (Llab : ι → ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C)
    (hL : ∀ i, HasFDerivAt (L₀ i) (D i) ((1 / clockRate V C) • ydot i)) :
    HasDerivAt
      (fun V => ∑ i, (χ i * (clockRate V C * L₀ i ((1 / clockRate V C) • ydot i)) +
        (1 - χ i) * Llab i))
      (centreMomentum (∑ i, χ i * (D i ((1 / clockRate V C) • ydot i) -
        L₀ i ((1 / clockRate V C) • ydot i))) V C) V := by
  have hk := clock_pos hC hV
  have h := (carried_stores_deriv χ L₀ D ydot Llab hk.ne' hL).comp V (clock_deriv hC hV)
  refine h.congr_deriv ?_
  unfold centreMomentum
  field_simp

/-- **The centre action of a carried total.** The own-clock term `−kE₀` (`Port.ownClockTerm`,
`III-up.md` III-10) has velocity derivative `P = E₀V/(C²k)`. -/
theorem own_clock_term_momentum (E₀ : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    HasDerivAt (fun V => ownClockTerm (clockRate V C) E₀) (centreMomentum E₀ V C) V := by
  have h := ((clock_deriv hC hV).mul_const E₀).neg
  convert h using 1
  · funext W; simp [ownClockTerm]
  · unfold centreMomentum; ring

/-- **The control: an action on the laboratory clock.** An action with no centre dependence has zero
velocity derivative at every velocity, while the own-clock term of the same carried total has
`P = E₀V/(C²k) ≠ 0` at every nonzero `V` and `E₀ ≠ 0`. Both have the same resting wave; the
variation shows which premise does the work, IP3's coupling (manuscript section 2.5). -/
theorem lab_clock_control (Llab E₀ : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) (hV0 : V ≠ 0)
    (hE : E₀ ≠ 0) :
    HasDerivAt (fun _ : ℝ => Llab) 0 V ∧
      HasDerivAt (fun V => ownClockTerm (clockRate V C) E₀) (centreMomentum E₀ V C) V ∧
      centreMomentum E₀ V C ≠ 0 := by
  refine ⟨hasDerivAt_const V Llab, own_clock_term_momentum E₀ hC hV, ?_⟩
  have hk := clock_pos hC hV
  unfold centreMomentum
  exact div_ne_zero (mul_ne_zero hE hV0) (by positivity)

/-- **The centre identities** (`I-in.md` (G3); manuscript section 2.5): on the timelike branch,
`H² − C²P² = E₀²`, the Legendre term `H − PV = kE₀`, `Hk = E₀`, and `P = (E₀/(C²k)) V`. -/
theorem centre_identities (E₀ : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    centreEnergy E₀ V C ^ 2 - C ^ 2 * centreMomentum E₀ V C ^ 2 = E₀ ^ 2 ∧
      centreEnergy E₀ V C - centreMomentum E₀ V C * V = clockRate V C * E₀ ∧
      centreEnergy E₀ V C * clockRate V C = E₀ ∧
      centreMomentum E₀ V C = E₀ / (C ^ 2 * clockRate V C) * V := by
  have hk := clock_pos hC hV
  have hk2 := clock_sq hC hV
  have hk0 : clockRate V C ≠ 0 := hk.ne'
  have hC0 : C ≠ 0 := hC.ne'
  unfold centreEnergy centreMomentum
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (E₀ / clockRate V C) ^ 2 - C ^ 2 * (E₀ * V / (C ^ 2 * clockRate V C)) ^ 2
        = E₀ ^ 2 / clockRate V C ^ 2 * (1 - V ^ 2 / C ^ 2) := by field_simp
      _ = E₀ ^ 2 := by rw [← hk2]; field_simp
  · calc E₀ / clockRate V C - E₀ * V / (C ^ 2 * clockRate V C) * V
        = E₀ / clockRate V C * (1 - V ^ 2 / C ^ 2) := by field_simp
      _ = clockRate V C * E₀ := by rw [← hk2]; field_simp
  · field_simp
  · ring

/-- **The action-type reading is the same at every velocity** (`I-in.md`, after (G3)):
`(H − PV)/(k ω) = E₀/ω`. The Legendre term and the laboratory frequency both carry the clock
rate `k`. -/
theorem action_reading_unchanged (E₀ ω : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) (hω : ω ≠ 0) :
    (centreEnergy E₀ V C - centreMomentum E₀ V C * V) / (clockRate V C * ω) = E₀ / ω := by
  rw [(centre_identities E₀ hC hV).2.1]
  have hk := clock_pos hC hV
  field_simp

/-- **The carried-energy coefficient at every timelike speed, along the motion.** At fixed carried
total, `dP/dV = E₀/(C²k³)`; at zero speed it is `E₀/C²` (`I-in.md`, `M_∥ = M_I γ³`). -/
theorem momentum_deriv (E₀ : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    HasDerivAt (fun V => centreMomentum E₀ V C) (E₀ / (C ^ 2 * clockRate V C ^ 3)) V := by
  have hk := clock_pos hC hV
  have hk2 := clock_sq hC hV
  have hk0 : clockRate V C ≠ 0 := hk.ne'
  have hC0 : C ≠ 0 := hC.ne'
  have hden : C ^ 2 * clockRate V C ≠ 0 := by positivity
  have h := ((hasDerivAt_id V).const_mul E₀).div ((clock_deriv hC hV).const_mul (C ^ 2)) hden
  convert h using 1
  · funext W; simp [centreMomentum]
  · simp only [id, mul_one]
    calc E₀ / (C ^ 2 * clockRate V C ^ 3)
        = E₀ / (C ^ 2 * clockRate V C ^ 3) * (clockRate V C ^ 2 + V ^ 2 / C ^ 2) := by
          rw [hk2]; ring
      _ = _ := by field_simp; ring

/-- The port's inertial coefficient: `∂P/∂V|₀ = E₀/C² = Port.inertialCoefficient E₀ C`. -/
theorem rest_coefficient (E₀ : ℝ) {C : ℝ} (hC : 0 < C) :
    centreMomentum E₀ 0 C = 0 ∧
      HasDerivAt (fun V => centreMomentum E₀ V C) (inertialCoefficient E₀ C) 0 := by
  refine ⟨by simp [centreMomentum], ?_⟩
  have h := momentum_deriv E₀ hC (V := 0) (by simpa using hC)
  rw [clock_zero] at h
  simpa [inertialCoefficient] using h

/-- **One carried preparation at two speeds** (the card's test): the carried total `E` read at
`V = 0` and at `V = 3C/5`, where `k = 4/5` exactly. At rest: `k = 1`, `P = 0`, `H = E`,
`dP/dV = E/C²`. At `3C/5`: `P = 3E/(4C)`, `H = 5E/4`, `H² − C²P² = E²`, `H − PV = 4E/5`,
`dP/dV = 125E/(64C²)` along the motion. -/
theorem two_speeds (E : ℝ) {C : ℝ} (hC : 0 < C) :
    (clockRate 0 C = 1 ∧ centreMomentum E 0 C = 0 ∧ centreEnergy E 0 C = E ∧
      HasDerivAt (fun V => centreMomentum E V C) (E / C ^ 2) 0) ∧
    (clockRate (3 * C / 5) C = 4 / 5 ∧ centreMomentum E (3 * C / 5) C = 3 * E / (4 * C) ∧
      centreEnergy E (3 * C / 5) C = 5 * E / 4 ∧
      centreEnergy E (3 * C / 5) C ^ 2 - C ^ 2 * centreMomentum E (3 * C / 5) C ^ 2 = E ^ 2 ∧
      centreEnergy E (3 * C / 5) C - centreMomentum E (3 * C / 5) C * (3 * C / 5) = 4 * E / 5 ∧
      HasDerivAt (fun V => centreMomentum E V C) (125 * E / (64 * C ^ 2)) (3 * C / 5)) := by
  have hC0 : C ≠ 0 := hC.ne'
  have hk : clockRate (3 * C / 5) C = 4 / 5 := by
    unfold clockRate
    rw [show 1 - (3 * C / 5) ^ 2 / C ^ 2 = (4 / 5 : ℝ) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by norm_num)
  have hV : |3 * C / 5| < C := by rw [abs_of_pos (by positivity)]; linarith
  have hid := centre_identities E hC hV
  refine ⟨⟨clock_zero C, (rest_coefficient E hC).1, by simp [centreEnergy, clock_zero], ?_⟩,
    ⟨hk, ?_, ?_, hid.1, ?_, ?_⟩⟩
  · simpa [inertialCoefficient] using (rest_coefficient E hC).2
  · unfold centreMomentum; rw [hk]; field_simp
  · unfold centreEnergy; rw [hk]; field_simp
  · rw [hid.2.1, hk]; ring
  · have h := momentum_deriv E hC hV
    rw [hk] at h
    convert h using 1
    field_simp
    ring

/-! ### The centre response in three dimensions and at finite speed -/

/-- **The centre momentum as a gradient, in any complete real inner product space.** The own-clock
term of a carried total, `W ↦ −E₀ √(1 − ‖W‖²/C²)`, has gradient `P = (E₀/(C²k)) V` at every timelike
velocity `V`. By name from the certified `Pilot.R.Cent.grad_V`. -/
theorem vector_momentum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (E₀ : ℝ) {C : ℝ} (hC : 0 < C) (V : F) (hV : 0 < 1 - ‖V‖ ^ 2 / C ^ 2) :
    HasGradientAt (fun W : F => ownClockTerm (√(1 - ‖W‖ ^ 2 / C ^ 2)) E₀)
      ((E₀ / (C ^ 2 * √(1 - ‖V‖ ^ 2 / C ^ 2))) • V) V := by
  have h := Pilot.R.Cent.grad_V E₀ C 1 hC V hV
  convert h using 1
  funext W; simp [ownClockTerm]; ring

/-- **In three dimensions, by name from the pilot's vector closure.** The centre action of a carried
total is the pilot's coupled action with `T = 0`, `κ = 2`, `ν = 1`, `G = E₀`; the certified
`Pilot.Closed.inertia_centre_vector_goal_closed` then gives, on `EuclideanSpace ℝ (Fin 3)`, the
gradient `P = (E₀/(C²k)) V` and `∂P_i/∂V_j|₀ = (E₀/C²) δ_ij`. -/
theorem vector_centre_three (E₀ : ℝ) {C : ℝ} (hC : 0 < C) (V : EuclideanSpace ℝ (Fin 3))
    (hV : ‖V‖ < C) :
    HasFDerivAt (fun W : EuclideanSpace ℝ (Fin 3) => ownClockTerm (√(1 - ‖W‖ ^ 2 / C ^ 2)) E₀)
        (innerSL ℝ ((E₀ / (C ^ 2 * √(1 - ‖V‖ ^ 2 / C ^ 2))) • V)) V ∧
      HasFDerivAt (fun W : EuclideanSpace ℝ (Fin 3) => (E₀ / (C ^ 2 * √(1 - ‖W‖ ^ 2 / C ^ 2))) • W)
        ((E₀ / C ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 := by
  -- The pilot closure's statement, written out here, so that the proof reads the closure by name and no
  -- auxiliary declaration of the goal module.
  have hgoal : ∀ (κ ν T G C : ℝ), 0 < C → ∀ V : EuclideanSpace ℝ (Fin 3), ‖V‖ < C →
      HasFDerivAt (fun W : EuclideanSpace ℝ (Fin 3) =>
          κ / 2 * (T / √(1 - ‖W‖ ^ 2 / C ^ 2) - √(1 - ‖W‖ ^ 2 / C ^ 2) * ν ^ 2 * G))
        (innerSL ℝ ((κ / 2 * (T / √(1 - ‖V‖ ^ 2 / C ^ 2) ^ 2 + ν ^ 2 * G) /
          (C ^ 2 * √(1 - ‖V‖ ^ 2 / C ^ 2))) • V)) V ∧
      HasFDerivAt (fun W : EuclideanSpace ℝ (Fin 3) =>
          (κ / 2 * (T / √(1 - ‖W‖ ^ 2 / C ^ 2) ^ 2 + ν ^ 2 * G) / (C ^ 2 * √(1 - ‖W‖ ^ 2 / C ^ 2))) • W)
        ((κ / 2 * (T / √(1 - ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 / C ^ 2) ^ 2 + ν ^ 2 * G) / C ^ 2) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 :=
    Pilot.Closed.inertia_centre_vector_goal_closed
  obtain ⟨h1, h2⟩ := hgoal 2 1 0 E₀ C hC V hV
  constructor
  · convert h1 using 1
    · funext W; simp [ownClockTerm]
    · congr 2; simp
  · convert h2 using 1
    · funext W; simp
    · simp

/-- **The carried-energy coefficient at finite speed, in any real inner product space**
(`I-in.md`, "`∂P_i/∂V_j = M_I(γδ_ij + γ³V_iV_j/C²)`"). At fixed carried total `E₀`, the momentum
`P(W) = (E₀/(C²k(W))) W` has derivative `h ↦ (E₀/(C²k)) h + (E₀/(C⁴k³)) ⟪V, h⟫ V` at every
timelike `V`. -/
theorem finite_speed_tensor {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (E₀ : ℝ) {C : ℝ} (hC : 0 < C) (V : F) (hV : ‖V‖ < C) :
    HasFDerivAt (fun W : F => (E₀ / (C ^ 2 * √(1 - ‖W‖ ^ 2 / C ^ 2))) • W)
      ((E₀ / (C ^ 2 * √(1 - ‖V‖ ^ 2 / C ^ 2))) • ContinuousLinearMap.id ℝ F +
        (innerSL ℝ V).smulRight ((E₀ / (C ^ 4 * √(1 - ‖V‖ ^ 2 / C ^ 2) ^ 3)) • V)) V := by
  have hC0 : C ≠ 0 := hC.ne'
  have hrad : 0 < 1 - ‖V‖ ^ 2 / C ^ 2 := by
    have h1 : ‖V‖ ^ 2 < C ^ 2 := by nlinarith [norm_nonneg V]
    rw [sub_pos, div_lt_one (by positivity)]; exact h1
  have hq := Real.sqrt_pos.2 hrad
  have hg : HasDerivAt (fun r : ℝ => 1 - r / C ^ 2) (-(1 / C ^ 2)) (‖V‖ ^ 2) := by
    have := ((hasDerivAt_id (‖V‖ ^ 2)).div_const (C ^ 2)).const_sub 1
    convert this using 1; simp
  have hs := hg.sqrt hrad.ne'
  have hd := (hs.const_mul (C ^ 2)).inv (by positivity)
  have hφ := hd.const_mul E₀
  have hn : HasFDerivAt (fun W : F => ‖W‖ ^ 2) (2 • innerSL ℝ V) V :=
    (hasStrictFDerivAt_norm_sq V).hasFDerivAt
  have hc := hφ.comp_hasFDerivAt V hn
  have hP := hc.smul (hasFDerivAt_id V)
  convert hP using 1
  · funext W; simp [Function.comp, div_eq_mul_inv]
  · ext h
    set q := √(1 - ‖V‖ ^ 2 / C ^ 2) with hqdef
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      Function.comp, id, Pi.inv_apply, smul_eq_mul, nsmul_eq_mul]
    rw [← hqdef, smul_smul]
    have hq0 : q ≠ 0 := hq.ne'
    congr 1
    congr 1
    field_simp
    ring

/-- Along the motion and across it (`I-in.md`, `M_∥ = M_Iγ³`, `M_⊥ = M_Iγ`): the derivative of
`finite_speed_tensor` sends `V` to `(E₀/(C²k³)) V` and every `h` with `⟪V, h⟫ = 0` to
`(E₀/(C²k)) h`. -/
theorem longitudinal_transverse {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (E₀ : ℝ) {C : ℝ} (hC : 0 < C) (V : F) (hV : ‖V‖ < C) :
    ((E₀ / (C ^ 2 * √(1 - ‖V‖ ^ 2 / C ^ 2))) • ContinuousLinearMap.id ℝ F +
        (innerSL ℝ V).smulRight ((E₀ / (C ^ 4 * √(1 - ‖V‖ ^ 2 / C ^ 2) ^ 3)) • V)) V =
        (E₀ / (C ^ 2 * √(1 - ‖V‖ ^ 2 / C ^ 2) ^ 3)) • V ∧
      ∀ h : F, inner ℝ V h = 0 →
        ((E₀ / (C ^ 2 * √(1 - ‖V‖ ^ 2 / C ^ 2))) • ContinuousLinearMap.id ℝ F +
          (innerSL ℝ V).smulRight ((E₀ / (C ^ 4 * √(1 - ‖V‖ ^ 2 / C ^ 2) ^ 3)) • V)) h =
          (E₀ / (C ^ 2 * √(1 - ‖V‖ ^ 2 / C ^ 2))) • h := by
  have hC0 : C ≠ 0 := hC.ne'
  have hrad : 0 < 1 - ‖V‖ ^ 2 / C ^ 2 := by
    have h1 : ‖V‖ ^ 2 < C ^ 2 := by nlinarith [norm_nonneg V]
    rw [sub_pos, div_lt_one (by positivity)]; exact h1
  have hq := Real.sqrt_pos.2 hrad
  have hq2 := Real.sq_sqrt hrad.le
  set q := √(1 - ‖V‖ ^ 2 / C ^ 2) with hqdef
  have hV2 : ‖V‖ ^ 2 = C ^ 2 * (1 - q ^ 2) := by rw [hq2]; field_simp; ring
  constructor
  · simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_smul, ← add_smul]
    congr 1
    rw [hV2]
    field_simp
    ring
  · intro h hh
    simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hh]

/-! ### The pilot's coupled action on the circle mode -/

/-- **The coupled action of the actual circle mode.** At the laboratory data of the circle mode
carried at velocity `V` (`modeCoupledAction`), the pilot's `CoupledAction` has own-clock energy
`E_* = κA²n²ν²/2` (the mode's own energy, the same at every `V`), velocity derivative of its
Lagrangian at fixed laboratory data equal to the centre momentum `E_*V/(C²k)` of that carried store,
and Hamiltonian `E_*/k`. By name from the certified `CoupledAction.centre_derivatives` and
`CoupledAction.inertia_centre`. -/
theorem pilot_on_circle_mode (κ ν A δ θ₀ τ : ℝ) {n : ℕ} (hn : 0 < n) {C V : ℝ} (hC : 0 < C)
    (hV : |V| < C) :
    (modeCoupledAction κ ν A δ θ₀ τ n C V hC).energy V = modeEnergy κ A ν n ∧
      HasDerivAt (modeCoupledAction κ ν A δ θ₀ τ n C V hC).lagrangian
        (centreMomentum (modeEnergy κ A ν n) V C) V ∧
      (modeCoupledAction κ ν A δ θ₀ τ n C V hC).hamiltonian V =
        centreEnergy (modeEnergy κ A ν n) V C := by
  have hk := clock_pos hC hV
  obtain ⟨hK, hP⟩ := wave_quadratures A ν δ θ₀ τ hn
  have hE : (modeCoupledAction κ ν A δ θ₀ τ n C V hC).energy V = modeEnergy κ A ν n := by
    change κ / 2 * (clockRate V C ^ 2 *
        (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), circleWaveDot A ν δ θ₀ n τ θ ^ 2) / clockRate V C ^ 2 +
        ν ^ 2 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), circleWaveSlope A ν δ θ₀ n τ θ ^ 2)) =
      modeEnergy κ A ν n
    rw [hK, hP, mul_div_cancel_left₀ _ (pow_ne_zero 2 hk.ne')]
    unfold modeEnergy
    linear_combination (κ / 2 * A ^ 2 * (n : ℝ) ^ 2 * ν ^ 2) * Real.sin_sq_add_cos_sq (n * ν * τ + δ)
  refine ⟨hE, ?_, ?_⟩
  · have h := ((modeCoupledAction κ ν A δ θ₀ τ n C V hC).centre_derivatives hV).2
    convert h using 1
    change _ = (modeCoupledAction κ ν A δ θ₀ τ n C V hC).energy V * V / (C ^ 2 * clockRate V C)
    rw [hE]; rfl
  · rw [((modeCoupledAction κ ν A δ θ₀ τ n C V hC).inertia_centre hV).1, hE]; rfl

/-- **Each Fourier term contributes once.** For `2π`-periodic `C¹` data on the circle, the energy by
quadrature, and with it the inertial coefficient `E_*/C²` it supplies, is the sum over `n ∈ ℤ` of the
circle Fourier terms, each term once: a real degree-`n` mode contributes through the two terms `±n`,
and the term `n = 0` is present unless the data lie in IP4's mean-zero domain. By name from the
certified `Pilot.Closed.inertia_modal_identification_goal_closed`, whose statement is written out in
the proof. -/
theorem coefficient_mode_sum (κ ν C : ℝ) (u₀ u₀' u₁ : ℝ → ℝ) (hu₀ : ∀ θ, HasDerivAt u₀ (u₀' θ) θ)
    (hu₀' : Continuous u₀') (hu₁ : Continuous u₁) (hp₀ : Function.Periodic u₀ (2 * π))
    (hp₁ : Function.Periodic u₁ (2 * π)) :
    HasSum (fun n : ℤ => κ / 2 *
        (‖((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0:ℝ)..(2 * π),
            (u₁ θ : ℂ) * Complex.exp ((((-((n:ℝ) * θ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 +
         ν ^ 2 * (n:ℝ) ^ 2 *
         ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0:ℝ)..(2 * π),
            (u₀ θ : ℂ) * Complex.exp ((((-((n:ℝ) * θ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2) / C ^ 2)
      (inertialCoefficient (quadEnergy κ ν u₁ u₀') C) := by
  -- The pilot closure's statement, written out here (as for `vector_centre_three`).
  have hgoal : ∀ (κ ν : ℝ) (u₀ u₀' u₁ : ℝ → ℝ),
      (∀ θ, HasDerivAt u₀ (u₀' θ) θ) → Continuous u₀' → Continuous u₁ →
      Function.Periodic u₀ (2 * π) → Function.Periodic u₁ (2 * π) →
      HasSum (fun n : ℤ => κ / 2 *
          (‖((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0:ℝ)..(2 * π),
              (u₁ θ : ℂ) * Complex.exp ((((-((n:ℝ) * θ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 +
           ν ^ 2 * (n:ℝ) ^ 2 *
           ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0:ℝ)..(2 * π),
              (u₀ θ : ℂ) * Complex.exp ((((-((n:ℝ) * θ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2))
        (κ / 2 * ((1 / (2 * π)) * ∫ θ in (0:ℝ)..(2 * π), (u₁ θ ^ 2 + ν ^ 2 * u₀' θ ^ 2))) :=
    Pilot.Closed.inertia_modal_identification_goal_closed
  have h := hgoal κ ν u₀ u₀' u₁ hu₀ hu₀' hu₁ hp₀ hp₁
  unfold inertialCoefficient quadEnergy
  exact h.div_const (C ^ 2)

/-- **Every occupied wave has positive inertia** (`I-in.md` N1 table, "On IP3 every occupied wave has
strictly positive low-speed inertia"): on modal data with some nonzero quadrature, the energy is
positive, and so is `E_*/C²`. By name from the certified `Patterns.Analysis.Inertia.inertia_zero_iff`. -/
theorem occupied_positive_inertia {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) (ω x r : ℕ → ℝ)
    (hω : ∀ j, 0 < ω j) (hs : Summable fun j => κ / 2 * (r j ^ 2 + ω j ^ 2 * x j ^ 2))
    (hocc : ∃ j, x j ≠ 0 ∨ r j ≠ 0) :
    0 < inertialCoefficient (∑' j, κ / 2 * (r j ^ 2 + ω j ^ 2 * x j ^ 2)) C := by
  have hnn : 0 ≤ ∑' j, κ / 2 * (r j ^ 2 + ω j ^ 2 * x j ^ 2) :=
    tsum_nonneg fun j => by positivity
  have hne : ∑' j, κ / 2 * (r j ^ 2 + ω j ^ 2 * x j ^ 2) ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hocc
    have := (Patterns.Analysis.Inertia.inertia_zero_iff hκ ω x r hω hs).1 h0 j
    tauto
  unfold inertialCoefficient
  exact div_pos (lt_of_le_of_ne hnn (Ne.symm hne)) (by positivity)

/-! ### What one centre reading fixes, and what it leaves -/

/-- **One centre reading fixes the carried total.** On the timelike branch: the energy reading `H` at
one velocity gives `E₀ = kH`; the momentum reading at one nonzero velocity gives
`E₀ = C²kP/V`; the coefficient at rest gives `E₀ = C²·(dP/dV)|₀`. Each reading is injective in
`E₀`. The energy inverse reads the carried total when every store whose energy enters `H` runs on the
centre clock (WM ownership); with a store off the clock `H` also holds that store's energy, and the
momentum, the rest coefficient and the impulse pair still read the carried total
(`off_clock_store_readings`). -/
theorem one_reading_fixes_the_sum {E E' V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    clockRate V C * centreEnergy E V C = E ∧
      (V ≠ 0 → C ^ 2 * clockRate V C * centreMomentum E V C / V = E) ∧
      (centreEnergy E V C = centreEnergy E' V C → E = E') ∧
      (V ≠ 0 → centreMomentum E V C = centreMomentum E' V C → E = E') ∧
      (∀ c, HasDerivAt (fun W => centreMomentum E W C) c 0 → E = C ^ 2 * c) := by
  have hk := clock_pos hC hV
  have hC0 : C ≠ 0 := hC.ne'
  have hk0 : clockRate V C ≠ 0 := hk.ne'
  refine ⟨?_, fun hV0 => ?_, fun h => ?_, fun hV0 h => ?_, fun c hc => ?_⟩
  · unfold centreEnergy; field_simp
  · unfold centreMomentum; field_simp
  · unfold centreEnergy at h; field_simp at h; exact h
  · unfold centreMomentum at h
    have := (div_left_inj₀ (by positivity : C ^ 2 * clockRate V C ≠ 0)).1 h
    exact mul_right_cancel₀ hV0 this
  · have h := (rest_coefficient E hC).2.unique hc
    unfold inertialCoefficient at h
    rw [← h]; field_simp

/-- **The impulse reading** (`I-in.md`, "Independent impulse test"): from rest to `V`, the received
work `W = H(V) − H(0)` and impulse `I = P(V)` satisfy `2E₀W + W² − C²I² = 0`, so a received work
`W ≠ 0` and impulse give `E₀ = (C²I² − W²)/(2W)`: one more reading of the same carried total. -/
theorem impulse_reading (E : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    2 * E * (centreEnergy E V C - centreEnergy E 0 C) + (centreEnergy E V C - centreEnergy E 0 C) ^ 2 -
        C ^ 2 * centreMomentum E V C ^ 2 = 0 ∧
      (centreEnergy E V C - centreEnergy E 0 C ≠ 0 →
        E = (C ^ 2 * centreMomentum E V C ^ 2 - (centreEnergy E V C - centreEnergy E 0 C) ^ 2) /
          (2 * (centreEnergy E V C - centreEnergy E 0 C))) := by
  have h0 : centreEnergy E 0 C = E := by simp [centreEnergy, clock_zero]
  have hid := (centre_identities E hC hV).1
  rw [h0]
  have key : 2 * E * (centreEnergy E V C - E) + (centreEnergy E V C - E) ^ 2 -
      C ^ 2 * centreMomentum E V C ^ 2 = 0 := by linear_combination hid
  refine ⟨key, fun hW => ?_⟩
  field_simp
  linear_combination -key + 2 * hid

/-- **Readings with a store off the centre clock** (the first trial expression of `mixed_response`:
`H = E₁/k + E₂`, `P = E₁V/(C²k)`, `E₁` carried on the centre clock, `E₂` on the laboratory clock).
The momentum at one nonzero velocity, the coefficient at rest and the work–impulse pair
(`W = H(V) − H(0)`, in which `E₂` cancels) read the carried total `E₁`; the energy inverse `kH` reads
`E₁ + kE₂`, and the rest-energy reading `H(0)` reads `E₁ + E₂` while `C²·(dP/dV)|₀ = E₁`. -/
theorem off_clock_store_readings (E₁ E₂ : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    (V ≠ 0 → C ^ 2 * clockRate V C * centreMomentum E₁ V C / V = E₁) ∧
      HasDerivAt (fun W => centreMomentum E₁ W C) (E₁ / C ^ 2) 0 ∧
      2 * E₁ * ((centreEnergy E₁ V C + E₂) - (centreEnergy E₁ 0 C + E₂)) +
          ((centreEnergy E₁ V C + E₂) - (centreEnergy E₁ 0 C + E₂)) ^ 2 -
          C ^ 2 * centreMomentum E₁ V C ^ 2 = 0 ∧
      clockRate V C * (centreEnergy E₁ V C + E₂) = E₁ + clockRate V C * E₂ ∧
      centreEnergy E₁ 0 C + E₂ = E₁ + E₂ := by
  have hk := clock_pos hC hV
  have h0 : centreEnergy E₁ 0 C = E₁ := by simp [centreEnergy, clock_zero]
  refine ⟨(one_reading_fixes_the_sum (E' := E₁) hC hV).2.1, ?_, ?_, ?_, by rw [h0]⟩
  · simpa [inertialCoefficient] using (rest_coefficient E₁ hC).2
  · rw [add_sub_add_right_eq_sub]
    exact (impulse_reading E₁ hC hV).1
  · unfold centreEnergy; field_simp

/-- **The fixed-momentum mixed response** (`I-in.md`, "Which stores move with a centre": at fixed
total momentum `∂H/∂E_I = q` and `∂(qω_s)/∂E_I = ω_s C²P²/H³`). With carried stores `E_I` and `E_s`
on one centre clock and `H = √((E_I + E_s)² + C²P²)` at fixed momentum `P`, a change of `E_I` changes
`H` at the rate `q = E₀/H` and the laboratory phase rate `qω` of a spectator store of own frequency
`ω` at the rate `ωC²P²/H³`: a change of one store read on another store's laboratory phase rate,
nonzero exactly when `P ≠ 0`. -/
theorem fixed_momentum_mixed_response (Es ω C P : ℝ) {EI : ℝ} (hE : 0 < EI + Es) :
    HasDerivAt (fun x => √((x + Es) ^ 2 + C ^ 2 * P ^ 2))
        ((EI + Es) / √((EI + Es) ^ 2 + C ^ 2 * P ^ 2)) EI ∧
      HasDerivAt (fun x => (x + Es) / √((x + Es) ^ 2 + C ^ 2 * P ^ 2) * ω)
        (ω * C ^ 2 * P ^ 2 / √((EI + Es) ^ 2 + C ^ 2 * P ^ 2) ^ 3) EI := by
  have hg : 0 < (EI + Es) ^ 2 + C ^ 2 * P ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hg
  have hs2 := Real.sq_sqrt hg.le
  have hin : HasDerivAt (fun x => (x + Es) ^ 2 + C ^ 2 * P ^ 2) (2 * (EI + Es)) EI := by
    have := (((hasDerivAt_id EI).add_const Es).pow 2).add_const (C ^ 2 * P ^ 2)
    convert this using 1 <;> simp
  have hsq := hin.sqrt hg.ne'
  constructor
  · refine hsq.congr_deriv ?_
    field_simp
  · have hq := (((hasDerivAt_id EI).add_const Es).div hsq hs.ne').mul_const ω
    refine hq.congr_deriv ?_
    simp only [id]
    field_simp
    rw [hs2]
    ring

/-- **With the two ownership data of the stop, the allocation is fixed** (the relations
`Leaf.ownership_map` names). If for every store `i` an independent change `Δεᵢ ≠ 0` of that store
alone, in its own units, changes the carried total read at the centre by `ΔE₀ᵢ = χᵢ cᵢ Δεᵢ`, and the
store's own energy `εᵢ` converts into the centre's units by `cᵢ ≠ 0`, `eᵢ = cᵢ εᵢ`, then two
configurations `(χ, e)` and `(χ', e')` with the same data have the same indicators and the same
energies, store by store, and so the same allocation. -/
theorem ownership_data_fixes {ι : Type*} (χ e χ' e' ε c Δε ΔE₀ : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (hΔ : ∀ i, Δε i ≠ 0) (he : ∀ i, e i = c i * ε i) (he' : ∀ i, e' i = c i * ε i)
    (hr : ∀ i, ΔE₀ i = χ i * (c i * Δε i)) (hr' : ∀ i, ΔE₀ i = χ' i * (c i * Δε i)) :
    (∀ i, χ i = χ' i) ∧ (∀ i, e i = e' i) ∧ ∀ i, χ i * e i = χ' i * e' i := by
  have hχ : ∀ i, χ i = χ' i := fun i =>
    mul_right_cancel₀ (mul_ne_zero (hc i) (hΔ i)) ((hr i).symm.trans (hr' i))
  have hee : ∀ i, e i = e' i := fun i => (he i).trans (he' i).symm
  exact ⟨hχ, hee, fun i => by rw [hχ i, hee i]⟩

/-- The redistributions that keep the total are the kernel of the total map. -/
theorem mem_redistributions {n : ℕ} (δ : Fin n → ℝ) :
    δ ∈ LinearMap.ker (totalMap n) ↔ ∑ i, δ i = 0 := by
  simp [totalMap]

/-- **`n − 1` undetermined redistributions** (`III-up.md` III-09, "the allocation among `n` carried
stores has `n − 1` undetermined redistributions"): for `n ≥ 1` stores, the redistributions that keep
the total form a subspace of dimension exactly `n − 1`. -/
theorem redistributions_rank {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (totalMap n)) = n - 1 := by
  have hsurj : LinearMap.range (totalMap n) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 x, ?_⟩
    simp [totalMap]
  have h := LinearMap.finrank_range_add_finrank_ker (totalMap n)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- A nonzero redistribution of two or more stores that keeps the total. -/
theorem two_store_redistribution {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ : Fin n → ℝ, δ ≠ 0 ∧ ∑ i, δ i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨Pi.single 0 1 - Pi.single 1 1, fun h => ?_, ?_⟩
  · have h0 := congrFun h 0
    have h10 : (1 : Fin (m + 2)) ≠ 0 := by
      intro h1
      have := congrArg Fin.val h1
      simp at this
    simp [h10.symm] at h0
  · simp [Finset.sum_sub_distrib]

/-- **The allocation is not fixed by any centre reading.** For `n ≥ 2` stores, every allocation has
another, different allocation with the same total, and the two give the same centre momentum and
energy at every velocity, so no velocity scan of the centre separates them. The store energies are
any real numbers: an interaction or binding entry is one of them, counted once at its sign, so even
`0 ≤ eᵢ ≤ E₀` does not follow from the total (manuscript section 2.5, "The complete count"). -/
theorem allocation_freedom {n : ℕ} (hn : 2 ≤ n) (e : Fin n → ℝ) :
    ∃ e' : Fin n → ℝ, e' ≠ e ∧ ∑ i, e' i = ∑ i, e i ∧
      ∀ V C, centreMomentum (∑ i, e' i) V C = centreMomentum (∑ i, e i) V C ∧
        centreEnergy (∑ i, e' i) V C = centreEnergy (∑ i, e i) V C := by
  obtain ⟨δ, hδ, hs⟩ := two_store_redistribution hn
  have hsum : ∑ i, (e + δ) i = ∑ i, e i := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hs, add_zero]
  refine ⟨e + δ, fun h => hδ ?_, hsum, fun V C => by rw [hsum]; exact ⟨rfl, rfl⟩⟩
  have := congrArg (fun f => f - e) h
  simpa using this

/-- **Not even which stores are carried is fixed by one sum.** Two stores: carrying only the first
with energies `(E₀, x)`, or carrying both with energies `(E₀ − x, x)`, give the same carried total
`E₀`, and the ownership indicators differ. -/
theorem indicator_freedom (E₀ x : ℝ) :
    ∑ i, (![1, 0] : Fin 2 → ℝ) i * (![E₀, x] : Fin 2 → ℝ) i = E₀ ∧
      ∑ i, (![1, 1] : Fin 2 → ℝ) i * (![E₀ - x, x] : Fin 2 → ℝ) i = E₀ ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![1, 1] := by
  refine ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two], fun h => ?_⟩
  have := congrFun h 1
  simp at this

/-- **The two trial centre expressions** (`I-in.md`, "Which stores move with a centre"; WM §10):
with one store `E₁` on the centre clock and one `E₂` on the laboratory clock,
`H = E₁/k + E₂`, `P = E₁V/(C²k)` and `H² − C²P² = E₁² + 2E₁E₂/k + E₂²`; with both on the centre
clock, `H² − C²P² = (E₁ + E₂)²`. -/
theorem mixed_response (E₁ E₂ : ℝ) {V C : ℝ} (hC : 0 < C) (hV : |V| < C) :
    (centreEnergy E₁ V C + E₂) ^ 2 - C ^ 2 * centreMomentum E₁ V C ^ 2 =
        E₁ ^ 2 + 2 * E₁ * E₂ / clockRate V C + E₂ ^ 2 ∧
      centreEnergy (E₁ + E₂) V C ^ 2 - C ^ 2 * centreMomentum (E₁ + E₂) V C ^ 2 = (E₁ + E₂) ^ 2 := by
  have h1 := (centre_identities E₁ hC hV).1
  refine ⟨?_, (centre_identities (E₁ + E₂) hC hV).1⟩
  have hk := clock_pos hC hV
  have hH : centreEnergy E₁ V C = E₁ / clockRate V C := rfl
  rw [show (centreEnergy E₁ V C + E₂) ^ 2 - C ^ 2 * centreMomentum E₁ V C ^ 2 =
      (centreEnergy E₁ V C ^ 2 - C ^ 2 * centreMomentum E₁ V C ^ 2) + 2 * centreEnergy E₁ V C * E₂ +
        E₂ ^ 2 by ring, h1, hH]
  ring

/-- At nonzero speed the two trial expressions read different invariants when both stores are
occupied; at rest they read the same. A moving centre reading therefore separates a store on the
centre clock from one off it (I-in's `6.3663` against `5` at `0.9C`), and still reads only the sum
of the stores on the clock. -/
theorem mixed_response_separates {E₁ E₂ V C : ℝ} (hC : 0 < C) (hV : |V| < C) (hV0 : V ≠ 0)
    (h₁ : 0 < E₁) (h₂ : 0 < E₂) :
    (E₁ + E₂) ^ 2 < E₁ ^ 2 + 2 * E₁ * E₂ / clockRate V C + E₂ ^ 2 ∧
      E₁ ^ 2 + 2 * E₁ * E₂ / clockRate 0 C + E₂ ^ 2 = (E₁ + E₂) ^ 2 := by
  have hk := clock_pos hC hV
  have hk2 := clock_sq hC hV
  have hk1 : clockRate V C < 1 := by
    have hVsq : 0 < V ^ 2 / C ^ 2 := by positivity
    nlinarith
  refine ⟨?_, by rw [clock_zero]; ring⟩
  have : 2 * E₁ * E₂ < 2 * E₁ * E₂ / clockRate V C := by
    rw [lt_div_iff₀ hk]
    nlinarith [mul_pos h₁ h₂]
  nlinarith

/-- **One instance: with a per-store readout, the allocation is fixed.** If each store `i` has a
laboratory reading `Rᵢ = gᵢ χᵢ eᵢ` with registered gain `gᵢ ≠ 0`, two configurations with the same
readings carry the same energy store by store, and the readings sum to the carried total. A reading
of one store by itself is one route only (the author's HINT msg_856: "I don't think we've often be
able to observe just one interal wave or space"); `ownership_data_fixes` reads the whole's centre after
a change of one store. -/
theorem ownership_readout_fixes {ι : Type*} [Fintype ι] (R g χ e χ' e' : ι → ℝ)
    (hg : ∀ i, g i ≠ 0) (h : ∀ i, R i = g i * (χ i * e i)) (h' : ∀ i, R i = g i * (χ' i * e' i)) :
    (∀ i, χ i * e i = χ' i * e' i) ∧ ∑ i, R i / g i = ∑ i, χ i * e i := by
  refine ⟨fun i => mul_left_cancel₀ (hg i) ((h i).symm.trans (h' i)), ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i]; field_simp [hg i]

end Lemma

/-! ## The stop -/

namespace Leaf

/-- **Leaf of kind R (open), the stop of the physical allocation: the ownership map.** `III-up.md`
section III-09, "The single energy count and the identity exported" ("Which of the seven stores the
proton carries on its centre clock, and how much of `E_p` belongs to each, is not supplied by any
space document: a centre measurement at one velocity fixes one sum, and the allocation among `n`
carried stores has `n − 1` undetermined redistributions"), its end state ("The allocation of the
proton's rest energy among its stores is **stopped at** [no ownership map for the stores carried on
the centre clock]"), section III-22 ("How much of the whole's rest energy each share's store carries
is the ownership question of §III-09, unresolved for both") and Appendix D, D6 ("Rank-one
allocation; one sum fixed by a centre measurement"; to close: "An independent change or readout of
the stores, for example the fixed-momentum mixed response, and measured internal scales
`L, v, α, Ω`"). The missing relationship, in the model's variables, in D6's two parts, for the
stores `i` of one tagged whole with ownership indicators `χᵢ ∈ {0, 1}` (on the centre clock or not)
and energies `eᵢ` in the centre's units:
(a) **the indicators**: an independent change `Δεᵢ ≠ 0` of store `i` alone, in its own units, and the
change `ΔE₀ᵢ` of the carried total it produces as read at the centre, `ΔE₀ᵢ = χᵢ cᵢ Δεᵢ`. The centre
readings that carry it are proved: the momentum at one nonzero speed, the coefficient at rest and
the work–impulse pair read the carried total even with a store off the clock
(`Lemma.off_clock_store_readings`), and at fixed momentum the change is read on a spectator store's
laboratory phase rate, `∂(qω_s)/∂E_I = ω_sC²P²/H³` (`Lemma.fixed_momentum_mixed_response`, I-in's
fixed-momentum mixed response); the moving invariant separates the two trial centre expressions
(`Lemma.mixed_response_separates`, 6.3663088257 against 5 at `0.9C`);
(b) **each store's energy in the centre's units**: its own energy `εᵢ` in its own declared units,
from its own wave's readings with the measured internal scales (`L, v, α, Ω`, and `a_I, v_I, κ_I`
for the inertia wave), and its conversion `cᵢ ≠ 0` into the centre's units, `eᵢ = cᵢ εᵢ`.
With both, the allocation is fixed (`Lemma.ownership_data_fixes`); a reading of each store by itself
is one instance (`Lemma.ownership_readout_fixes`). What is not yet understood: which physical
operation changes one store of a tagged whole alone, which stores a tagged whole carries on its
centre clock, and how each store's own units convert into the centre's; no derivation or apparatus
supplies them. One centre sum leaves the allocation free (`Lemma.allocation_freedom`,
`Lemma.redistributions_rank`). Nothing in this step assumes this leaf. -/
def ownership_map {ι : Type} [Fintype ι] (χ e ε c Δε ΔE₀ : ι → ℝ) : Prop :=
  ∀ i, (χ i = 0 ∨ χ i = 1) ∧ (c i ≠ 0 ∧ e i = c i * ε i) ∧
    (Δε i ≠ 0 ∧ ΔE₀ i = χ i * (c i * Δε i))

end Leaf

/-! ## The closures of the QS-07 claims -/

namespace Closed

/-- **IN-STANDING** (manuscript section 2.5). A standing wave for every positive store energy, at every
degree `n ≥ 1`: by name from the certified `Patterns.Analysis.Inertia.inertia_positive_range`; on the
wave itself, `Lemma.standing_wave_on_wave`. Mathematics; its physical reading as the inertia wave of a
whole is conditional on IP1, IP2 and IP4 (UNTRACED). -/
theorem standing_wave_closed : Quarks.Up.Targets.Inertia.standing_wave_goal := by
  intro κ ν E n hκ hν hE hn
  exact Patterns.Analysis.Inertia.inertia_positive_range hκ hν n hn E hE

/-- **III-09-IN-OWN** (`III-up.md` III-09, "Centre", `∂_kL = −E₀`). The own-clock derivative of a
store with rest Lagrangian `(m/2)w² − U`, from `Lemma.own_clock_deriv_scalar` (the one-component case
of `Lemma.own_clock_deriv`, the certified `Pilot.R.Cent.centre_deriv`, which holds for a velocity in
any real normed space). Mathematics; its physical reading is conditional on IP3's coupling
(UNTRACED). -/
theorem own_clock_closed : Quarks.Up.Targets.Inertia.own_clock_goal := by
  intro m U ydot k hk
  have hL : HasDerivAt (fun w : ℝ => m / 2 * w ^ 2 - U) (m * (ydot / k)) (ydot / k) := by
    have := ((hasDerivAt_pow 2 (ydot / k)).const_mul (m / 2)).sub_const U
    convert this using 1; push_cast; ring
  have h := Lemma.own_clock_deriv_scalar (fun w : ℝ => m / 2 * w ^ 2 - U) (m * (ydot / k)) ydot hk.ne' hL
  convert h using 1
  ring

/-- **III-09-IN-CENTRE** (`III-up.md` III-09 and III-10; manuscript section 2.5). On the timelike
branch `H² − C²P² = E₀²` for `P = E₀V/(C²k)`, `H = E₀/k`; at zero speed `P = 0` and
`∂P/∂V|₀ = E₀/C²` (`Lemma.centre_identities`, `Lemma.rest_coefficient`; the coefficient at every
speed is `Lemma.momentum_deriv`, the three-dimensional forms `Lemma.vector_centre_three` and
`Lemma.finite_speed_tensor`). The frozen statement is an identity on the Core formulas
`centreMomentum` and `centreEnergy`; the derivation of `P` as the velocity derivative of the action
and of `H` through its Legendre term is carried by `Lemma.own_clock_term_momentum`,
`Lemma.carried_centre_momentum`, `Lemma.pilot_on_circle_mode` and `Lemma.centre_identities`
(`H − PV = kE₀`). Mathematics; its physical reading is conditional on IP3's clock (IMPORT, local
special relativity), IP3's coupling (UNTRACED) and, for a moving whole, RP premise 2 (held by the
author, IMPORT). -/
theorem centre_closed : Quarks.Up.Targets.Inertia.centre_goal := by
  refine ⟨fun E₀ C V hC hV => (Lemma.centre_identities E₀ hC hV).1, fun E₀ C hC => ?_⟩
  obtain ⟨h0, hd⟩ := Lemma.rest_coefficient E₀ hC
  exact ⟨h0, hd⟩

/-- **III-09-IN-SUM** (`III-up.md` III-09, "The single energy count and the identity exported"). A
redistribution that keeps the total keeps the reading; for `n ≥ 2` a nonzero one exists. The
stronger forms: `Lemma.redistributions_rank` (exactly `n − 1` free directions),
`Lemma.allocation_freedom` (the same centre readings at every velocity),
`Lemma.indicator_freedom`, and the inverse `Lemma.one_reading_fixes_the_sum`. Mathematics; the
physical allocation is stopped at the missing ownership map (`Leaf.ownership_map`, III-up D6); its
reading as the carried total is conditional on WM ownership (UNTRACED). -/
theorem one_sum_closed : Quarks.Up.Targets.Inertia.one_sum_goal := by
  refine ⟨fun n e δ hδ => by rw [Finset.sum_add_distrib, hδ, add_zero], fun n hn => ?_⟩
  exact Lemma.two_store_redistribution hn

end Closed

end

end Quarks.Up.Inertia
