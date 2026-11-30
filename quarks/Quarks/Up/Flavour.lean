import Mathlib
import Quarks.Core.Types
import Quarks.Core.Premises
import Quarks.Up.Targets.Flavour
import Patterns.Analysis.Flavour
import Patterns.Finite.Flavour
import Pilot.P.ManualFlavour
import Pilot.MA.Closures

/-!
# Quarks.Up.Flavour (QS-05): the flavour step of the up construction

The flavour wave of the prepared whole on the fixed-end flavour interval `K_F = [0, L]`, with the prepared indices
distinguished from their physical tags. The whole of `III-up.md` section III-09 (one tagged proton at one place in a
flat local laboratory) is prepared on the flavour interval alone: one real scalar wave with both ends fixed, its
standing profiles `φ_n = √2 sin(nπξ/L)` at every positive integer index `n`, frequencies `ω_n = nω₁`,
`ω₁ = πv/L`. The step computes the two occupied modes of the worked preparation, the driven-port check and the
neighbouring-mode overlap of the stated drive, and the index alternatives, against the frozen targets
`Quarks.Up.Targets.Flavour`. Each closure `Closed.*` concludes its frozen target by name. The index of a mode is a
reading of the wave; the name "up" attached to an index is not.

**The author's setup, as `III-up.md` records it ("The setup, in these words").** "The observer prepares or
identifies one whole hadron, for example a proton, at one place in `M^{3,1}`. The whole is what is observed. It has
one wave on each of the seven separate internal spaces ... Nothing is assumed about three smaller patterns inside
it. Only afterwards does the calculation take the Fourier transform, or its equivalent on each internal space, and
ask whether components that look like quarks appear there." The author's words (HINT, 16 November 2026, `msg_112`,
OPL-0108, also located at BN-E15; no ruling ID was supplied): "This is an important point... Only afterwards do we
look at it and ask whether it looks like three smaller patterns inside" and "I don't think it has the three
patterns, just what is observed. That said, you might see the patterns if you take the fourier transform (or the
equivalent for the internal space).  The stability comes from the small amount of admissable possibilities that are
passed from granularity to collapse." His decoupling instruction (HINT, 26 November 2026, `msg_660`, OPL-0021; no
ruling ID was supplied): "We want do decouple the challenges as much as possible and solve each decoupled problem."
On the flavour interval the equivalent of the transform is the projection on the standing profiles,
`q_n = ⟨φ_n, u⟩`, `r_n = ⟨φ_n, u̇⟩` (`Lemma.transform`).

**What is proved here, and on what.** Every closure and lemma is mathematics on the flavour Form of
`Quarks.Core.Types.Flavour` and of this module (the profiles, the modal quadratures, the wave of a finite
superposition, its energy by quadrature with `dμ = dξ/L`, the orbit action `J = 𝓘ωA²/2 = E/ω`, the port drive and
its closed-form trajectory). The Form's physical selections are **UNTRACED**: flavour P1 (OPL-0377, the fixed-end
scalar interval with its measure and clock), P2 (OPL-0170, the positive quadratic action), P3 (OPL-0171, both
displacement traces zero, finite energy), P4 (OPL-0172, a singly occupied index as a candidate physical type), P5
(OPL-0173, the matched-action preparation of the port example) and P6 (OPL-0174, the supplied additive port). The
labels `n_u = 1`, `n_d = 2` of the worked preparation are UP-N1 (**UNTRACED**, the label pairing of `III-up.md`
section 5). The reading of a published neutral-meson rate as the beat `dΩ_F` is the comparison beat interpretation
(**IMPORT**, the pilot's `P5.H_flavour_beat`, MX-P05) on the carried-clock branch (**UNTRACED**, MX-P06). A closure's
physical reading is conditional on the atoms claims.json assigns to its claim; the mathematics assumes none, which
gives the strongest statement. Every claim also inherits claims.json's `conditions_all` (the cumulative Part II
handover SW-II-H, U-II, not yet agreed; the author's held premises OP-G1 to OP-G8) for its physical reading; no
closure uses a Part II result. Units: `𝓘_F`, `ω₁`, `Q_F`, `L`, `v` explicit, or `𝓘_F = ω₁ = 1` where the frozen
target states it; no laboratory calibration enters, and no action unit of another space is borrowed (`III-up.md`
section III-14, "Transformation of the units").

**Both occupied modes, from the wave.** The worked preparation's flavour wave, index `1` with action `2Q_F/3` and
index `2` with action `Q_F/3`, is a solved fixed-end wave (`Lemma.free_equation`, `Lemma.wave_ends`), returns at
`T_F = 2π/ω₁` (`Lemma.wave_return`), and has by quadrature on the interval at every clock reading the flavour energy
`E_F = 4ω₁Q_F/3`, the sum of its two equal modal energies `2ω₁Q_F/3` (`Lemma.wave_energy_modal`,
`Lemma.example_wave`, `Lemma.example_modes`); its transform reads indices `1` and `2` and nothing else. At the same
total action the least flavour energy is `ω₁Q_F`, on a pure first mode only (`Lemma.least_energy`); the worked
preparation lies `ω₁Q_F/3` above it (`Lemma.example_above_least`).

**The prepared indices and their tags: the index alternatives.** The flavour equations contain no name. Every index
carries every energy and every action (`Lemma.every_index_every_reading`, through the certified
`Patterns.Analysis.Flavour.pure_wave_energy`); six designated indices admit `6! = 720` bijections from six names
(`Closed.bijection_count_closed`, `Lemma.bijections_six`), `36` within independent electric signs
(`Lemma.bijections_within_signs`), every relabelling keeps the designated indices (`Lemma.relabel_keeps_indices`),
and six-index sets exist beyond every bound (`Lemma.six_sets_unbounded`). The worked preparation's equal modal
energies fix only `n_d = 2n_u` (`Lemma.equal_energy_iff`; the dilated alternatives `(k, 2k)` read the same energies
on the spacing `ω₁/k`, `Lemma.dilated_example`); the swapped choice `(2, 1)` makes the `d → u` change cost
`+ω₁Q_F/3` instead of releasing it (`Lemma.swapped_example`, `Closed.transition_energy_closed`). The stated drive
`w = cos(πξ/L)` connects neighbours only (`Closed.neighbour_overlap_closed`): `F₁₂ = 1/2` on the worked indices,
`1/2` on every translation `(1 + s, 2 + s)`, `0` on every dilation `(k, 2k)` with `k ≥ 2` (`Lemma.example_overlap`,
`Lemma.overlap_translated`, `Lemma.overlap_dilated`); its direct entry connects only indices with gap `1`, and it
does not select `n_u`. Its force on the modes is the derivative of the interaction energy (`Lemma.drive_force`,
`Lemma.drive_first_mode`).

**The driven port.** The additive port of P6 carries a mode exactly from rest to rest in one fundamental period,
and its work is the change of the mode's energy (`Closed.port_transfer_closed`, `Lemma.port_energy_account`); in the
worked example mode `1` gives up `1`, mode `2` receives `2`, the source supplies `1`, and the matched action is `1`
before and after (`Closed.port_example_closed`, `Lemma.port_example_wave`). The same port read at onset gives the
velocity quadrature, and two readings a quarter cycle apart give both quadratures and the modal energy
(`Lemma.port_onset_power`, `Lemma.port_readout_inverse`).

**The separate timing domain.** The four neutral-meson rate windows are a different domain: the exact surviving
spacing set, the disconnected union itself and not its upper bound (`Lemma.exact_timing_set`, through the certified
`Patterns.Finite.Flavour.four_window_set`), its maximum and witness (`Lemma.timing_set_maximum`), the alias moves
(`Closed.alias_closed`, `Lemma.alias_moves`, through `Pilot.P.ManualFlavour`). Nothing from those windows is
transferred to the up preparation's indices; the worked preparation's own beat has the same aliases
(`Lemma.example_beat_alias`).

**Reuse, at its audit status.** `Patterns.Analysis.Flavour` (`pure_wave_energy`, `two_line_fringe`) and
`Patterns.Finite.Flavour` (`four_window_set`, `exact_maximum`, `four_gap_witness`, `dilation_preserves_rates`,
`translation_preserves_gap`) are certified modules that the independent audit LEAN-3 read.
`Pilot.P.ManualFlavour` (`rate_dilate2`, `gap_dilate2`, `gap_translate1`, `alias_nonempty`) and
`Pilot.Closed.dirichlet_spectrum_interval_goal_closed` (the fixed-end spectrum on `[0, L]`, `Lemma.fixed_end_spectrum`)
are the pilot's, kernel-checked with standard axioms only and unread by an independent audit, **provisional** by
`PILOT_BRIEF.md` ("until then every closure of the pilot is provisional"). The neighbouring-mode overlap is proved
here from mathlib (the frozen target names the certified `Patterns.Analysis.Spectra.flavour_multiplication_matrix`,
a module outside this unit's reuse list).

**The two stops.** The flavour closing `G_F` (`Leaf.flavour_closing`, `III-up.md` D5; `I-fl.md` N1), with the
reason the free equations supply none derived (`Lemma.amplitude_scaling`, `Lemma.no_least_action`,
`Lemma.half_action_mode`, `Lemma.candidate_cycles`); and an independently registered flavour tag
(`Leaf.independent_tag`, the registered port readout on independently tagged wholes). Nothing in this step assumes
either.

No step here constructs, tests or uses a Collapse. Contact with general relativity, comparison only: none for the
spectrum, the modes, the energies, the overlaps, the ports, the counts and the aliases (no external coordinate,
metric or horizon). `Lemma.clock_registration` touches general relativity's premise of one proper time for every
clock of a body, whatever its constitution (the universality of the gravitational redshift; comparison only): every
flavour action reading (`J_n`, `Q_F`, the action `Q_F/3` moved in `d → u`) is the same at every registration `f_F`,
and the energies scale by `f_F`; the premise would make the registrations of the separate spaces change together,
which no conservation argument here supplies (`III-up.md` section III-09 registers each `f_a` separately; `I-fl.md`
Appendix C: "For any positive `g(T)`, `dE_n/dT = g dE_n/dτ = 0`, while `d arg z_n/dT = −gω_n`. Thus the conservation
result leaves the clock conversion undetermined"); the burden is on that premise. The observation that could
decide: the ratio of an independently indexed flavour frequency of one tagged whole to another internal frequency of
the same whole at two gravitational potentials or two velocities; no flavour frequency has been measured on a tagged
whole. The common event horizon is not touched.
-/

set_option linter.style.longLine false

namespace Quarks.Up.Flavour

noncomputable section

open Real Quarks.Core.Types.Flavour

/-! ## The flavour wave of a whole on the fixed-end interval `K_F = [0, L]` -/

/-- The angular frequency of mode `n`, `ω_n = nπv/L = n ω₁` (`I-fl.md` G1). -/
def modeFreq (v L : ℝ) (n : ℕ) : ℝ := n * π * v / L

/-- The derivative of the standing profile, `φ_n′(ξ) = √2 (nπ/L) cos(nπξ/L)`. -/
def slopeProfile (L : ℝ) (n : ℕ) (ξ : ℝ) : ℝ := √2 * (n * π / L) * cos (n * π / L * ξ)

/-- The displacement quadrature of mode `n` in free evolution, `q_n(τ) = A_n cos(ω_nτ + δ_n)`. -/
def modeQ (A δ : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) : ℝ := A n * cos (modeFreq v L n * τ + δ n)

/-- The velocity quadrature of mode `n`, `r_n(τ) = −A_n ω_n sin(ω_nτ + δ_n)`. -/
def modeR (A δ : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  -(A n * modeFreq v L n * sin (modeFreq v L n * τ + δ n))

/-- The flavour wave of a finite superposition, `u(τ, ξ) = Σ_{n∈S} q_n(τ) φ_n(ξ)`. -/
def wave (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ ξ : ℝ) : ℝ := ∑ n ∈ S, modeQ A δ v L n τ * profile L n ξ

/-- Its velocity `u̇(τ, ξ) = Σ_{n∈S} r_n(τ) φ_n(ξ)`. -/
def waveVel (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ ξ : ℝ) : ℝ := ∑ n ∈ S, modeR A δ v L n τ * profile L n ξ

/-- Its slope `u_ξ(τ, ξ) = Σ_{n∈S} q_n(τ) φ_n′(ξ)`. -/
def waveSlope (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ ξ : ℝ) : ℝ :=
  ∑ n ∈ S, modeQ A δ v L n τ * slopeProfile L n ξ

/-- Its second spatial derivative `u_ξξ(τ, ξ) = −Σ_{n∈S} q_n(τ) (nπ/L)² φ_n(ξ)`. -/
def waveCurv (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ ξ : ℝ) : ℝ :=
  ∑ n ∈ S, -(modeQ A δ v L n τ * (n * π / L) ^ 2 * profile L n ξ)

/-- The flavour energy of the wave by quadrature on the interval with the normalized measure `dμ = dξ/L`,
`E_F = (𝓘/2)(‖u̇‖² + v²‖u_ξ‖²)` (`I-fl.md` G1). -/
def waveEnergy (I v L : ℝ) (S : Finset ℕ) (A δ : ℕ → ℝ) (τ : ℝ) : ℝ :=
  I / 2 * (1 / L * ∫ ξ in (0:ℝ)..L, (waveVel S A δ v L τ ξ ^ 2 + v ^ 2 * waveSlope S A δ v L τ ξ ^ 2))

/-- The positive orbit action of a pure mode, `J = (1/2π)∮ p dq = 𝓘ωA²/2 = E/ω` (`I-fl.md` G2). -/
def modeAction (I ω A : ℝ) : ℝ := I * ω * A ^ 2 / 2

/-- The amplitude of a pure mode of frequency `ω` that carries the action share `c`, `A = √(2c/(𝓘ω))`. -/
def shareAmp (I ω c : ℝ) : ℝ := √(2 * c / (I * ω))

/-- The two occupied modes of the worked preparation (`III-up.md` section III-09, the flavour row): index `1`
carries the action share `2Q_F/3` and index `2` the share `Q_F/3`; every other index is empty. The labels
`n_u = 1`, `n_d = 2` are UP-N1's (**UNTRACED**); the definition carries indices and shares only. -/
def exampleAmp (I v L QF : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then shareAmp I (modeFreq v L 1) (2 / 3 * QF)
  else if n = 2 then shareAmp I (modeFreq v L 2) (1 / 3 * QF) else 0

/-- The overlap of the multiplication source `w = cos(πξ/L)` between modes `m` and `n`,
`F_mn = ⟨φ_m, w φ_n⟩ = (1/L)∫₀ᴸ φ_m cos(πξ/L) φ_n dξ` (`III-up.md` section III-13; `I-fl.md` G3, `C_mn[w]`). -/
def overlap (L : ℝ) (m n : ℕ) : ℝ := 1 / L * ∫ ξ in (0:ℝ)..L, profile L m ξ * (cos (π / L * ξ) * profile L n ξ)

/-- The interaction energy of the multiplication source `w = cos(πξ/L)` of strength `ε` on a finite superposition
with displacement quadratures `q`, `H_int = (𝓘ε/2)⟨u, wu⟩ = (𝓘ε/2) Σ_n Σ_m q_n q_m F_nm` (`I-fl.md` G3; P6's
interaction, **UNTRACED** as a physical source; `Lemma.interaction_energy_integral`). -/
def interactionEnergy (I ε L : ℝ) (S : Finset ℕ) (q : ℕ → ℝ) : ℝ :=
  I * ε / 2 * ∑ n ∈ S, ∑ m ∈ S, q n * q m * overlap L n m

namespace Lemma

/-! ### Integrals on the interval (mathlib only) -/

/-- `∫₀ᴸ cos(kπξ/L) dξ = L` for `k = 0` and `0` for every other integer `k`. -/
theorem integral_cos_int (L : ℝ) (hL : 0 < L) (k : ℤ) :
    ∫ ξ in (0:ℝ)..L, cos (k * π / L * ξ) = if k = 0 then L else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (k:ℝ) * π / L ≠ 0 := by
      have : (k:ℝ) ≠ 0 := by exact_mod_cast hk
      exact div_ne_zero (mul_ne_zero this pi_pos.ne') hL.ne'
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hc, integral_cos, smul_eq_mul,
      mul_zero, sin_zero, sub_zero, show (k:ℝ) * π / L * L = k * π by field_simp, sin_int_mul_pi,
      mul_zero]

theorem cont_cos_mul (c : ℝ) : Continuous fun ξ : ℝ => cos (c * ξ) := by fun_prop

/-- `∫₀ᴸ sin(mπξ/L) sin(nπξ/L) dξ = (L/2) δ_mn` for positive indices. -/
theorem integral_sin_sin (L : ℝ) (hL : 0 < L) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ ξ in (0:ℝ)..L, sin (m * π / L * ξ) * sin (n * π / L * ξ) = if m = n then L / 2 else 0 := by
  have e : (fun ξ => sin (m * π / L * ξ) * sin (n * π / L * ξ)) = fun ξ =>
      (cos ((((m:ℤ) - n : ℤ) : ℝ) * π / L * ξ) - cos ((((m + n : ℕ) : ℤ) : ℝ) * π / L * ξ)) / 2 := by
    funext ξ
    rw [show (((m:ℤ) - n : ℤ) : ℝ) * π / L * ξ = m * π / L * ξ - n * π / L * ξ by push_cast; ring,
      show (((m + n : ℕ) : ℤ) : ℝ) * π / L * ξ = m * π / L * ξ + n * π / L * ξ by push_cast; ring,
      cos_sub, cos_add]
    ring
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((cont_cos_mul _).intervalIntegrable _ _) ((cont_cos_mul _).intervalIntegrable _ _),
    integral_cos_int L hL, integral_cos_int L hL]
  have h2 : ((m + n : ℕ) : ℤ) ≠ 0 := by omega
  rw [ite_eq_right h2]
  by_cases hmn : m = n
  · subst hmn; simp
  · have h1 : ((m:ℤ) - n) ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right hmn]; ring

/-- `∫₀ᴸ cos(mπξ/L) cos(nπξ/L) dξ = (L/2) δ_mn` for positive indices. -/
theorem integral_cos_cos (L : ℝ) (hL : 0 < L) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ ξ in (0:ℝ)..L, cos (m * π / L * ξ) * cos (n * π / L * ξ) = if m = n then L / 2 else 0 := by
  have e : (fun ξ => cos (m * π / L * ξ) * cos (n * π / L * ξ)) = fun ξ =>
      (cos ((((m:ℤ) - n : ℤ) : ℝ) * π / L * ξ) + cos ((((m + n : ℕ) : ℤ) : ℝ) * π / L * ξ)) / 2 := by
    funext ξ
    rw [show (((m:ℤ) - n : ℤ) : ℝ) * π / L * ξ = m * π / L * ξ - n * π / L * ξ by push_cast; ring,
      show (((m + n : ℕ) : ℤ) : ℝ) * π / L * ξ = m * π / L * ξ + n * π / L * ξ by push_cast; ring,
      cos_sub, cos_add]
    ring
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add
    ((cont_cos_mul _).intervalIntegrable _ _) ((cont_cos_mul _).intervalIntegrable _ _),
    integral_cos_int L hL, integral_cos_int L hL]
  have h2 : ((m + n : ℕ) : ℤ) ≠ 0 := by omega
  rw [ite_eq_right h2]
  by_cases hmn : m = n
  · subst hmn; simp
  · have h1 : ((m:ℤ) - n) ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right hmn]; ring

/-- The standing profiles are orthogonal on `[0, L]`: `∫₀ᴸ φ_m φ_n dξ = L δ_mn` (so `⟨φ_m, φ_n⟩ = δ_mn` in
`dμ = dξ/L`, `I-fl.md` G1). -/
theorem profile_orth (L : ℝ) (hL : 0 < L) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ ξ in (0:ℝ)..L, profile L m ξ * profile L n ξ = if m = n then L else 0 := by
  have e : (fun ξ => profile L m ξ * profile L n ξ) = fun ξ => 2 * (sin (m * π / L * ξ) * sin (n * π / L * ξ)) := by
    funext ξ; unfold profile
    rw [show √2 * sin (m * π / L * ξ) * (√2 * sin (n * π / L * ξ)) =
      (√2 * √2) * (sin (m * π / L * ξ) * sin (n * π / L * ξ)) by ring, Real.mul_self_sqrt (by norm_num)]
  rw [e, intervalIntegral.integral_const_mul, integral_sin_sin L hL hm hn]
  split_ifs <;> ring

/-- The slope profiles are orthogonal on `[0, L]`: `∫₀ᴸ φ_m′ φ_n′ dξ = L (nπ/L)² δ_mn` (`I-fl.md` G1,
`⟨φ_m′, φ_n′⟩ = k_n² δ_mn`). -/
theorem slope_orth (L : ℝ) (hL : 0 < L) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ ξ in (0:ℝ)..L, slopeProfile L m ξ * slopeProfile L n ξ = if m = n then L * (n * π / L) ^ 2 else 0 := by
  have e : (fun ξ => slopeProfile L m ξ * slopeProfile L n ξ) = fun ξ =>
      (2 * (m * π / L) * (n * π / L)) * (cos (m * π / L * ξ) * cos (n * π / L * ξ)) := by
    funext ξ; unfold slopeProfile
    rw [show √2 * (m * π / L) * cos (m * π / L * ξ) * (√2 * (n * π / L) * cos (n * π / L * ξ)) =
      (√2 * √2) * (m * π / L) * (n * π / L) * (cos (m * π / L * ξ) * cos (n * π / L * ξ)) by ring,
      Real.mul_self_sqrt (by norm_num)]
  rw [e, intervalIntegral.integral_const_mul, integral_cos_cos L hL hm hn]
  split_ifs with h
  · subst h; ring
  · ring

theorem profile_continuous (L : ℝ) (n : ℕ) : Continuous (profile L n) := by
  unfold profile; fun_prop

theorem slopeProfile_continuous (L : ℝ) (n : ℕ) : Continuous (slopeProfile L n) := by
  unfold slopeProfile; fun_prop

/-- Parseval for a finite superposition of orthogonal continuous profiles on `[0, L]`. -/
theorem integral_sq_sum (L : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    (N : ℕ → ℝ) (horth : ∀ m ∈ S, ∀ n ∈ S, ∫ ξ in (0:ℝ)..L, f m ξ * f n ξ = if m = n then N m else 0) :
    ∫ ξ in (0:ℝ)..L, (∑ n ∈ S, c n * f n ξ) ^ 2 = ∑ n ∈ S, c n ^ 2 * N n := by
  have e : (fun ξ => (∑ n ∈ S, c n * f n ξ) ^ 2) =
      fun ξ => ∑ m ∈ S, ∑ n ∈ S, c m * c n * (f m ξ * f n ξ) := by
    funext ξ; rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro n _; ring
  have hint : ∀ m n, IntervalIntegrable (fun ξ => c m * c n * (f m ξ * f n ξ)) MeasureTheory.volume 0 L :=
    fun m n => (continuous_const.mul ((hf m).mul (hf n))).intervalIntegrable _ _
  have hint2 : ∀ m ∈ S, IntervalIntegrable (fun ξ => ∑ n ∈ S, c m * c n * (f m ξ * f n ξ))
      MeasureTheory.volume 0 L := by
    intro m _
    have : Continuous (fun ξ => ∑ n ∈ S, c m * c n * (f m ξ * f n ξ)) :=
      continuous_finsetSum _ (fun n _ => continuous_const.mul ((hf m).mul (hf n)))
    exact this.intervalIntegrable _ _
  rw [e, intervalIntegral.integral_finsetSum hint2]
  apply Finset.sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_finsetSum (fun n _ => hint m n)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl (fun n hn => by rw [horth m hm n hn])]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq S m (fun n => c m * c n * N m), ite_eq_left_iff.mpr (fun h => absurd hm h)]
  ring

/-- `∫₀ᴸ φ_j (Σ_{n∈S} c_n φ_n) dξ = c_j L` when `j ∈ S`, and `0` otherwise. -/
theorem integral_profile_sum (L : ℝ) (hL : 0 < L) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℝ)
    (j : ℕ) (hj : 0 < j) :
    ∫ ξ in (0:ℝ)..L, profile L j ξ * ∑ n ∈ S, c n * profile L n ξ = if j ∈ S then c j * L else 0 := by
  have e : (fun ξ => profile L j ξ * ∑ n ∈ S, c n * profile L n ξ) =
      fun ξ => ∑ n ∈ S, c n * (profile L j ξ * profile L n ξ) := by
    funext ξ; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  have hint : ∀ n ∈ S, IntervalIntegrable (fun ξ => c n * (profile L j ξ * profile L n ξ))
      MeasureTheory.volume 0 L := fun n _ =>
    (continuous_const.mul ((profile_continuous L j).mul (profile_continuous L n))).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl (fun n hn => by rw [profile_orth L hL hj (hS n hn)])]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq S j (fun n => c n * L)]

/-! ### The wave: its derivatives, its free equation, its ends, its return, its energy and its transform -/

theorem modeFreq_eq (v L : ℝ) (n : ℕ) : modeFreq v L n = v * (n * π / L) := by unfold modeFreq; ring

theorem modeQ_hasDerivAt (A δ : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt (fun t => modeQ A δ v L n t) (modeR A δ v L n τ) τ := by
  unfold modeQ modeR
  have h := ((hasDerivAt_id' τ).const_mul (modeFreq v L n)).add_const (δ n)
  have := (h.cos).const_mul (A n)
  convert this using 1; ring

theorem modeR_hasDerivAt (A δ : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt (fun t => modeR A δ v L n t) (-(modeFreq v L n ^ 2 * modeQ A δ v L n τ)) τ := by
  unfold modeR modeQ
  have h := ((hasDerivAt_id' τ).const_mul (modeFreq v L n)).add_const (δ n)
  have := ((h.sin).const_mul (A n * modeFreq v L n)).neg
  convert this using 1; ring

theorem profile_hasDerivAt (L : ℝ) (n : ℕ) (ξ : ℝ) :
    HasDerivAt (fun x => profile L n x) (slopeProfile L n ξ) ξ := by
  unfold profile slopeProfile
  have := (((hasDerivAt_id' ξ).const_mul ((n:ℝ) * π / L)).sin).const_mul √2
  convert this using 1; ring

theorem slopeProfile_hasDerivAt (L : ℝ) (n : ℕ) (ξ : ℝ) :
    HasDerivAt (fun x => slopeProfile L n x) (-((n * π / L) ^ 2 * profile L n ξ)) ξ := by
  unfold profile slopeProfile
  have := (((hasDerivAt_id' ξ).const_mul ((n:ℝ) * π / L)).cos).const_mul (√2 * (n * π / L))
  convert this using 1; ring

/-- `∂_τ u = u̇`: the velocity of the wave is the sum of the modal velocities. -/
theorem wave_hasDerivAt_time (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ ξ : ℝ) :
    HasDerivAt (fun t => wave S A δ v L t ξ) (waveVel S A δ v L τ ξ) τ := by
  unfold wave waveVel
  exact HasDerivAt.fun_sum (fun n _ => (modeQ_hasDerivAt A δ v L n τ).mul_const (profile L n ξ))

/-- `∂_ξ u = u_ξ`. -/
theorem wave_hasDerivAt_pos (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ ξ : ℝ) :
    HasDerivAt (fun x => wave S A δ v L τ x) (waveSlope S A δ v L τ ξ) ξ := by
  unfold wave waveSlope
  exact HasDerivAt.fun_sum (fun n _ => (profile_hasDerivAt L n ξ).const_mul (modeQ A δ v L n τ))

/-- **The free flavour equation** `ü = v²u_ξξ` (`I-fl.md` G1, the stationarity of `S_F`): the time derivative of
the velocity is `v²` times the second spatial derivative, for every finite superposition at every clock reading
and every place, since `ω_n = v·nπ/L`. -/
theorem free_equation (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ ξ : ℝ) :
    HasDerivAt (fun t => waveVel S A δ v L t ξ) (v ^ 2 * waveCurv S A δ v L τ ξ) τ ∧
      HasDerivAt (fun x => waveSlope S A δ v L τ x) (waveCurv S A δ v L τ ξ) ξ := by
  constructor
  · unfold waveVel waveCurv
    have := HasDerivAt.fun_sum (u := S) (x := τ)
      (fun n _ => (modeR_hasDerivAt A δ v L n τ).mul_const (profile L n ξ))
    convert this using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    rw [modeFreq_eq]; ring
  · unfold waveSlope waveCurv
    have := HasDerivAt.fun_sum (u := S) (x := ξ)
      (fun n _ => (slopeProfile_hasDerivAt L n ξ).const_mul (modeQ A δ v L n τ))
    convert this using 1
    apply Finset.sum_congr rfl; intro n _; ring

/-- **The fixed ends** (flavour P3's boundary values): the wave vanishes at both ends of the interval at every
clock reading. -/
theorem wave_ends (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ : ℝ) (hL : L ≠ 0) :
    wave S A δ v L τ 0 = 0 ∧ wave S A δ v L τ L = 0 := by
  unfold wave profile
  constructor
  · simp
  · apply Finset.sum_eq_zero; intro n _
    rw [show (n:ℝ) * π / L * L = n * π by field_simp, sin_nat_mul_pi]; ring

/-- **Every coherent preparation returns** at `T_F = 2π/ω₁` (`I-fl.md` G5: "Every free quadrature returns at
`T_F`"): the wave at `τ + 2π/ω₁` is the wave at `τ`, for every finite superposition. -/
theorem wave_return (S : Finset ℕ) (A δ : ℕ → ℝ) (v L τ ξ : ℝ) (hv : v ≠ 0) (hL : L ≠ 0) :
    wave S A δ v L (τ + 2 * π / modeFreq v L 1) ξ = wave S A δ v L τ ξ := by
  unfold wave modeQ
  apply Finset.sum_congr rfl; intro n _
  have h1 : modeFreq v L 1 ≠ 0 := by
    unfold modeFreq; simp only [Nat.cast_one, one_mul]
    exact div_ne_zero (mul_ne_zero pi_pos.ne' hv) hL
  have e : modeFreq v L n * (τ + 2 * π / modeFreq v L 1) + δ n =
      (modeFreq v L n * τ + δ n) + (n:ℝ) * (2 * π) := by
    rw [mul_add]
    have : modeFreq v L n * (2 * π / modeFreq v L 1) = (n:ℝ) * (2 * π) := by
      unfold modeFreq at h1 ⊢; simp only [Nat.cast_one, one_mul] at h1 ⊢
      field_simp
    rw [this]; ring
  rw [e, cos_add_nat_mul_two_pi]

/-- **The flavour energy by quadrature equals the sum of the modal energies** (`I-fl.md` G1, the Legendre
transform and Parseval): `E_F = (𝓘/2)(‖u̇‖² + v²‖u_ξ‖²) = Σ_n 𝓘ω_n²A_n²/2` for every finite superposition of
positive indices at every clock reading. In particular `E_F` is the same at every clock reading (persistence). -/
theorem wave_energy_modal (I v L : ℝ) (hL : 0 < L) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (A δ : ℕ → ℝ)
    (τ : ℝ) :
    waveEnergy I v L S A δ τ = ∑ n ∈ S, modeEnergy I (modeFreq v L n) (A n) := by
  have h1 : ∫ ξ in (0:ℝ)..L, waveVel S A δ v L τ ξ ^ 2 = ∑ n ∈ S, modeR A δ v L n τ ^ 2 * L := by
    unfold waveVel
    exact integral_sq_sum L S (fun n => modeR A δ v L n τ) (profile L) (profile_continuous L) (fun _ => L)
      (fun m hm n hn => profile_orth L hL (hS m hm) (hS n hn))
  have h2 : ∫ ξ in (0:ℝ)..L, waveSlope S A δ v L τ ξ ^ 2 =
      ∑ n ∈ S, modeQ A δ v L n τ ^ 2 * (L * (n * π / L) ^ 2) := by
    unfold waveSlope
    refine integral_sq_sum L S (fun n => modeQ A δ v L n τ) (slopeProfile L) (slopeProfile_continuous L)
      (fun n => L * (n * π / L) ^ 2) (fun m hm n hn => ?_)
    rw [slope_orth L hL (hS m hm) (hS n hn)]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hc1 : Continuous fun ξ => waveVel S A δ v L τ ξ ^ 2 := by
    unfold waveVel
    exact (continuous_finsetSum _ (fun n _ => continuous_const.mul (profile_continuous L n))).pow 2
  have hc2 : Continuous fun ξ => v ^ 2 * waveSlope S A δ v L τ ξ ^ 2 := by
    unfold waveSlope
    exact continuous_const.mul
      ((continuous_finsetSum _ (fun n _ => continuous_const.mul (slopeProfile_continuous L n))).pow 2)
  unfold waveEnergy
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, h1, h2]
  have key : ∀ n, modeEnergy I (modeFreq v L n) (A n) =
      I / 2 * (modeR A δ v L n τ ^ 2 + v ^ 2 * ((n * π / L) ^ 2 * modeQ A δ v L n τ ^ 2)) := by
    intro n
    unfold modeEnergy modeR modeQ
    have := sin_sq_add_cos_sq (modeFreq v L n * τ + δ n)
    rw [modeFreq_eq] at this ⊢
    linear_combination (-(I / 2 * A n ^ 2 * (v * (n * π / L)) ^ 2)) * this
  rw [Finset.sum_congr rfl (fun n _ => key n), ← Finset.mul_sum]
  have e : ∑ n ∈ S, modeR A δ v L n τ ^ 2 * L + v ^ 2 * ∑ n ∈ S, modeQ A δ v L n τ ^ 2 * (L * (n * π / L) ^ 2) =
      L * ∑ n ∈ S, (modeR A δ v L n τ ^ 2 + v ^ 2 * ((n * π / L) ^ 2 * modeQ A δ v L n τ ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  rw [e, ← mul_assoc (1 / L), one_div_mul_cancel hL.ne', one_mul]

/-- **The transform of the whole on the flavour interval** (the author's hint, "the fourier transform (or the
equivalent for the internal space)"; `I-fl.md` G1, `q_n = ⟨φ_n, u⟩`, `r_n = ⟨φ_n, u̇⟩`): projecting the wave and
its velocity on a positive profile `φ_j` returns the quadratures of mode `j` when it is occupied and zero for
every unoccupied index. -/
theorem transform (L : ℝ) (hL : 0 < L) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (A δ : ℕ → ℝ) (v τ : ℝ)
    (j : ℕ) (hj : 0 < j) :
    1 / L * ∫ ξ in (0:ℝ)..L, profile L j ξ * wave S A δ v L τ ξ =
        (if j ∈ S then modeQ A δ v L j τ else 0) ∧
      1 / L * ∫ ξ in (0:ℝ)..L, profile L j ξ * waveVel S A δ v L τ ξ =
        (if j ∈ S then modeR A δ v L j τ else 0) := by
  constructor
  · unfold wave
    rw [integral_profile_sum L hL S hS _ j hj]
    split_ifs
    · field_simp
    · ring
  · unfold waveVel
    rw [integral_profile_sum L hL S hS _ j hj]
    split_ifs
    · field_simp
    · ring

/-! ### Action shares, the worked preparation and the index alternatives -/

/-- `E = ω J` for a pure mode (`I-fl.md` G2, `J_n = E_n/ω_n`). -/
theorem energy_action (I ω A : ℝ) : modeEnergy I ω A = ω * modeAction I ω A := by
  unfold modeEnergy modeAction; ring

/-- A pure mode of frequency `ω` with amplitude `√(2c/(𝓘ω))` carries the action share `c` and the energy `ωc`. -/
theorem share_mode (I ω c : ℝ) (hI : 0 < I) (hω : 0 < ω) (hc : 0 ≤ c) :
    modeAction I ω (shareAmp I ω c) = c ∧ modeEnergy I ω (shareAmp I ω c) = ω * c := by
  have h2 : shareAmp I ω c ^ 2 = 2 * c / (I * ω) := by
    unfold shareAmp; rw [Real.sq_sqrt (by positivity)]
  have hI0 : I ≠ 0 := hI.ne'
  have hω0 : ω ≠ 0 := hω.ne'
  constructor
  · unfold modeAction; rw [h2]; field_simp
  · unfold modeEnergy; rw [h2]; field_simp

theorem modeFreq_pos (v L : ℝ) (hv : 0 < v) (hL : 0 < L) (n : ℕ) (hn : 0 < n) : 0 < modeFreq v L n := by
  unfold modeFreq
  have : (0:ℝ) < n := by exact_mod_cast hn
  positivity

/-- **Both occupied modes of the worked preparation** (`III-up.md` section III-09, the flavour row): index `1` with
action `2Q_F/3` and index `2` with action `Q_F/3` have `ω₂ = 2ω₁` and the equal modal energies
`E_{F,1} = ω₁ · 2Q_F/3 = E_{F,2} = 2ω₁ · Q_F/3`. -/
theorem example_modes (I v L QF : ℝ) (hI : 0 < I) (hv : 0 < v) (hL : 0 < L) (hQ : 0 ≤ QF) :
    modeFreq v L 2 = 2 * modeFreq v L 1 ∧
      modeAction I (modeFreq v L 1) (exampleAmp I v L QF 1) = 2 / 3 * QF ∧
      modeAction I (modeFreq v L 2) (exampleAmp I v L QF 2) = 1 / 3 * QF ∧
      modeEnergy I (modeFreq v L 1) (exampleAmp I v L QF 1) = modeFreq v L 1 * (2 / 3 * QF) ∧
      modeEnergy I (modeFreq v L 2) (exampleAmp I v L QF 2) = 2 * modeFreq v L 1 * (1 / 3 * QF) ∧
      modeEnergy I (modeFreq v L 1) (exampleAmp I v L QF 1) =
        modeEnergy I (modeFreq v L 2) (exampleAmp I v L QF 2) := by
  have h12 : modeFreq v L 2 = 2 * modeFreq v L 1 := by unfold modeFreq; push_cast; ring
  have p1 := modeFreq_pos v L hv hL 1 one_pos
  have p2 := modeFreq_pos v L hv hL 2 two_pos
  obtain ⟨a1, e1⟩ := share_mode I (modeFreq v L 1) (2 / 3 * QF) hI p1 (by positivity)
  obtain ⟨a2, e2⟩ := share_mode I (modeFreq v L 2) (1 / 3 * QF) hI p2 (by positivity)
  have x1 : exampleAmp I v L QF 1 = shareAmp I (modeFreq v L 1) (2 / 3 * QF) := by simp [exampleAmp]
  have x2 : exampleAmp I v L QF 2 = shareAmp I (modeFreq v L 2) (1 / 3 * QF) := by simp [exampleAmp]
  rw [x1, x2]
  refine ⟨h12, a1, a2, e1, by rw [e2, h12], by rw [e1, e2, h12]; ring⟩

/-- **The worked preparation as a wave on the interval.** The wave with the two occupied modes of the example
(any phases) vanishes at both ends, carries the actions `2Q_F/3 + Q_F/3 = Q_F`, and has the flavour energy
`E_F = 4ω₁Q_F/3` by quadrature at every clock reading; the transform reads modes `1` and `2` and nothing else. -/
theorem example_wave (I v L QF : ℝ) (hI : 0 < I) (hv : 0 < v) (hL : 0 < L) (hQ : 0 ≤ QF) (δ : ℕ → ℝ)
    (τ : ℝ) :
    waveEnergy I v L {1, 2} (exampleAmp I v L QF) δ τ = 4 / 3 * modeFreq v L 1 * QF ∧
      modeAction I (modeFreq v L 1) (exampleAmp I v L QF 1) +
        modeAction I (modeFreq v L 2) (exampleAmp I v L QF 2) = QF ∧
      wave {1, 2} (exampleAmp I v L QF) δ v L τ 0 = 0 ∧ wave {1, 2} (exampleAmp I v L QF) δ v L τ L = 0 ∧
      ∀ j : ℕ, 0 < j → j ≠ 1 → j ≠ 2 →
        1 / L * ∫ ξ in (0:ℝ)..L, profile L j ξ * wave {1, 2} (exampleAmp I v L QF) δ v L τ ξ = 0 := by
  obtain ⟨_, a1, a2, e1, e2, _⟩ := example_modes I v L QF hI hv hL hQ
  have hS : ∀ n ∈ ({1, 2} : Finset ℕ), 0 < n := by
    intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn; rcases hn with rfl | rfl <;> norm_num
  obtain ⟨w0, wL⟩ := wave_ends {1, 2} (exampleAmp I v L QF) δ v L τ hL.ne'
  refine ⟨?_, by rw [a1, a2]; ring, w0, wL, fun j hj h1 h2 => ?_⟩
  · rw [wave_energy_modal I v L hL {1, 2} hS, Finset.sum_pair (by norm_num), e1, e2]; ring
  · rw [(transform L hL {1, 2} hS (exampleAmp I v L QF) δ v τ j hj).1]
    simp [h1, h2]

/-- **The least flavour energy at a prescribed action** (`I-fl.md` N1: "At prescribed `Q_F > 0`, `E_F ≥ ω₁Q_F`,
with equality precisely on mode one"): for actions `J_n ≥ 0` on positive indices, `ω₁ Σ J_n ≤ Σ nω₁J_n`, with
equality exactly when every index other than `1` is empty. -/
theorem least_energy (ω₁ : ℝ) (hω : 0 < ω₁) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (J : ℕ → ℝ)
    (hJ : ∀ n ∈ S, 0 ≤ J n) :
    ω₁ * ∑ n ∈ S, J n ≤ ∑ n ∈ S, (n : ℝ) * ω₁ * J n ∧
      (ω₁ * ∑ n ∈ S, J n = ∑ n ∈ S, (n : ℝ) * ω₁ * J n ↔ ∀ n ∈ S, n ≠ 1 → J n = 0) := by
  have hd : ∑ n ∈ S, (n : ℝ) * ω₁ * J n - ω₁ * ∑ n ∈ S, J n = ∑ n ∈ S, ((n : ℝ) - 1) * ω₁ * J n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n _; ring
  have hnn : ∀ n ∈ S, 0 ≤ ((n : ℝ) - 1) * ω₁ * J n := by
    intro n hn
    have : (1:ℝ) ≤ n := by exact_mod_cast hS n hn
    have := hJ n hn
    have : 0 ≤ (n:ℝ) - 1 := by linarith
    positivity
  constructor
  · have := Finset.sum_nonneg hnn; linarith
  · constructor
    · intro h n hn hn1
      have h0 : ∑ n ∈ S, ((n : ℝ) - 1) * ω₁ * J n = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 n hn
      have hne : ((n:ℝ) - 1) * ω₁ ≠ 0 := by
        have : (n:ℝ) ≠ 1 := by exact_mod_cast hn1
        exact mul_ne_zero (sub_ne_zero.2 this) hω.ne'
      exact (mul_eq_zero.1 this).resolve_left hne
    · intro h
      have : ∑ n ∈ S, ((n : ℝ) - 1) * ω₁ * J n = 0 := by
        apply Finset.sum_eq_zero; intro n hn
        by_cases h1 : n = 1
        · subst h1; simp
        · rw [h n hn h1]; ring
      linarith

/-- The worked preparation lies `ω₁Q_F/3` above the least flavour energy of its total action: `E_F = 4ω₁Q_F/3`
against the least value `ω₁Q_F` of a pure first mode at the same `Q_F`. -/
theorem example_above_least (ω₁ QF : ℝ) :
    (1:ℝ) * ω₁ * (2 / 3 * QF) + 2 * ω₁ * (1 / 3 * QF) - ω₁ * (2 / 3 * QF + 1 / 3 * QF) = ω₁ * QF / 3 := by
  ring

/-- **Every index carries every energy and every action** (`I-fl.md` G2, equal-energy and equal-action
preparations at every index): for every positive index `n` and every `U > 0` the pure mode with
`A_n = √(2U/𝓘)/ω_n` has energy `U` (by name from the certified `Patterns.Analysis.Flavour.pure_wave_energy`), and
for every `c ≥ 0` the pure mode `shareAmp` has action `c`. Neither an energy nor an action of a pure mode selects
its index; the flavour dynamics does not select the up index (`III-up.md` section III-30). -/
theorem every_index_every_reading (I v L : ℝ) (hI : 0 < I) (hv : 0 < v) (hL : 0 < L) (n : ℕ) (hn : 0 < n) :
    (∀ U : ℝ, 0 < U → modeEnergy I (modeFreq v L n) (√(2 * U / I) / modeFreq v L n) = U) ∧
      ∀ c : ℝ, 0 ≤ c → modeAction I (modeFreq v L n) (shareAmp I (modeFreq v L n) c) = c := by
  have hω := modeFreq_pos v L hv hL n hn
  refine ⟨fun U hU => ?_, fun c hc => (share_mode I _ c hI hω hc).1⟩
  have := Patterns.Analysis.Flavour.pure_wave_energy hI hU hω
  unfold modeEnergy
  linarith [this]

/-- **The equal modal energies fix only the ratio of the indices.** With action shares `2Q_F/3` at `n_u` and
`Q_F/3` at `n_d` (`ω₁Q_F ≠ 0`), the two modal energies `n_u ω₁ · 2Q_F/3` and `n_d ω₁ · Q_F/3` are equal exactly
when `n_d = 2n_u`. The worked preparation's `(1, 2)` is one member of the family `(k, 2k)`. -/
theorem equal_energy_iff (ω₁ QF : ℝ) (h : ω₁ * QF ≠ 0) (nu nd : ℕ) :
    (nu : ℝ) * ω₁ * (2 / 3 * QF) = (nd : ℝ) * ω₁ * (1 / 3 * QF) ↔ nd = 2 * nu := by
  constructor
  · intro e
    have e2 : ω₁ * QF * (2 * (nu:ℝ) - nd) = 0 := by linarith
    have : (2 * (nu:ℝ) - nd) = 0 := (mul_eq_zero.1 e2).resolve_left h
    have : (nd:ℝ) = ((2 * nu : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro e; subst e; push_cast; ring

/-- **The dilated alternatives** `(n_u, n_d) = (k, 2k)`: equal modal energies `kω₁ · 2Q_F/3`, total
`4kω₁Q_F/3`; on the spacing `ω₁/k` they read exactly the worked preparation's energies, total `4ω₁Q_F/3`. -/
theorem dilated_example (ω₁ QF : ℝ) (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * ω₁ * (2 / 3 * QF) = ((2 * k : ℕ) : ℝ) * ω₁ * (1 / 3 * QF) ∧
      (k : ℝ) * ω₁ * (2 / 3 * QF) + ((2 * k : ℕ) : ℝ) * ω₁ * (1 / 3 * QF) = 4 / 3 * k * ω₁ * QF ∧
      (k : ℝ) * (ω₁ / k) * (2 / 3 * QF) + ((2 * k : ℕ) : ℝ) * (ω₁ / k) * (1 / 3 * QF) = 4 / 3 * ω₁ * QF := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
  push_cast; field_simp; ring

/-- **The swapped alternative** `(n_u, n_d) = (2, 1)`: modal energies `4ω₁Q_F/3` and `ω₁Q_F/3`, total
`5ω₁Q_F/3`, and the change of action `Q_F/3` from `n_d` to `n_u` costs `+ω₁Q_F/3` instead of releasing it
(`III-up.md` section III-13: "with `n_u > n_d` the same change would cost flavour energy"). -/
theorem swapped_example (ω₁ QF : ℝ) :
    (2:ℝ) * ω₁ * (2 / 3 * QF) = 4 / 3 * ω₁ * QF ∧ (1:ℝ) * ω₁ * (1 / 3 * QF) = 1 / 3 * ω₁ * QF ∧
      (2:ℝ) * ω₁ * (2 / 3 * QF) + 1 * ω₁ * (1 / 3 * QF) = 5 / 3 * ω₁ * QF ∧
      (2:ℝ) * ω₁ * (QF / 3) - 1 * ω₁ * (QF / 3) = ω₁ * QF / 3 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### The neighbouring-mode overlap of the stated drive -/

/-- `cos(πξ/L) φ_n = (φ_{n+1} + √2 sin((n − 1)πξ/L))/2` (`I-fl.md` G3: `wφ_n = (φ_{n+1} + φ_{n−1})/2`, with
`φ₀ = 0`). -/
theorem cos_mul_profile (L ξ : ℝ) (n : ℕ) :
    cos (π / L * ξ) * profile L n ξ = (profile L (n + 1) ξ + √2 * sin (((n:ℝ) - 1) * π / L * ξ)) / 2 := by
  unfold profile
  have h1 : ((n + 1 : ℕ) : ℝ) * π / L * ξ = n * π / L * ξ + π / L * ξ := by push_cast; ring
  have h2 : ((n:ℝ) - 1) * π / L * ξ = n * π / L * ξ - π / L * ξ := by ring
  rw [h1, h2, sin_add, sin_sub]; ring

/-- **The neighbouring-mode overlap** `F_mn = (δ_{m,n+1} + δ_{m,n−1})/2` of the multiplication source
`w = cos(πξ/L)`, for every pair of positive indices (`III-up.md` sections III-13 and III-29; `I-fl.md` G3). -/
theorem neighbour_overlap (L : ℝ) (hL : 0 < L) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    overlap L m n = ((if m = n + 1 then 1 else 0) + (if m + 1 = n then 1 else 0)) / 2 := by
  have hlow : ∫ ξ in (0:ℝ)..L, profile L m ξ * (√2 * sin (((n:ℝ) - 1) * π / L * ξ)) =
      if m + 1 = n then L else 0 := by
    rcases Nat.lt_or_ge 1 n with h | h
    · have e : ((n:ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      have hp := profile_orth L hL hm (show 0 < n - 1 by omega)
      have e2 : (fun ξ => profile L m ξ * (√2 * sin (((n:ℝ) - 1) * π / L * ξ))) =
          fun ξ => profile L m ξ * profile L (n - 1) ξ := by
        funext ξ; unfold profile; rw [e]
      rw [e2, hp]
      have : (m = n - 1) = (m + 1 = n) := propext ⟨fun h' => by omega, fun h' => by omega⟩
      simp only [this]
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [hm.ne']
  have e : (fun ξ => profile L m ξ * (cos (π / L * ξ) * profile L n ξ)) = fun ξ =>
      (profile L m ξ * profile L (n + 1) ξ + profile L m ξ * (√2 * sin (((n:ℝ) - 1) * π / L * ξ))) / 2 := by
    funext ξ; rw [cos_mul_profile]; ring
  have hc : Continuous fun ξ => profile L m ξ * (√2 * sin (((n:ℝ) - 1) * π / L * ξ)) := by
    unfold profile; fun_prop
  have hc0 : Continuous fun ξ => profile L m ξ * profile L (n + 1) ξ := by
    unfold profile; fun_prop
  unfold overlap
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add
    (hc0.intervalIntegrable _ _) (hc.intervalIntegrable _ _), profile_orth L hL hm (Nat.succ_pos n), hlow]
  split_ifs <;> field_simp <;> ring

/-- **The overlap on the worked preparation's indices.** The stated drive connects the two occupied indices:
`F₁₂ = F₂₁ = 1/2`; it gives no diagonal entry, `F₁₁ = F₂₂ = 0`, and no direct `1 ↔ 3` entry. -/
theorem example_overlap (L : ℝ) (hL : 0 < L) :
    overlap L 1 2 = 1 / 2 ∧ overlap L 2 1 = 1 / 2 ∧ overlap L 1 1 = 0 ∧ overlap L 2 2 = 0 ∧
      overlap L 1 3 = 0 ∧ overlap L 3 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [neighbour_overlap L hL _ _ (by norm_num) (by norm_num)] <;> norm_num

/-- **The overlap on the dilated alternatives.** For `k ≥ 2` the indices `(k, 2k)` are not neighbours, and the
stated drive does not connect them directly: `F_{k,2k} = F_{2k,k} = 0`. -/
theorem overlap_dilated (L : ℝ) (hL : 0 < L) (k : ℕ) (hk : 2 ≤ k) :
    overlap L k (2 * k) = 0 ∧ overlap L (2 * k) k = 0 := by
  constructor <;> rw [neighbour_overlap L hL _ _ (by omega) (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num

/-- **The overlap on the translated alternatives.** For every shift `s`, the indices `(1 + s, 2 + s)` are
neighbours: `F = 1/2` both ways. The direct entry of the stated drive connects only indices with gap
`|n_u − n_d| = 1`; it does not select `n_u`. -/
theorem overlap_translated (L : ℝ) (hL : 0 < L) (s : ℕ) :
    overlap L (1 + s) (2 + s) = 1 / 2 ∧ overlap L (2 + s) (1 + s) = 1 / 2 := by
  constructor <;> rw [neighbour_overlap L hL _ _ (by omega) (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num

/-- **The stated drive on a finite superposition** (`I-fl.md` G3, `C_nm = ⟨φ_n, wφ_m⟩`): the projection of
`w u = cos(πξ/L) Σ_m c_m φ_m` on `φ_n` is `Σ_m c_m F_nm`. -/
theorem drive_projection (L : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) :
    1 / L * ∫ ξ in (0:ℝ)..L, profile L n ξ * (cos (π / L * ξ) * ∑ m ∈ S, c m * profile L m ξ) =
      ∑ m ∈ S, c m * overlap L n m := by
  have e : (fun ξ => profile L n ξ * (cos (π / L * ξ) * ∑ m ∈ S, c m * profile L m ξ)) =
      fun ξ => ∑ m ∈ S, c m * (profile L n ξ * (cos (π / L * ξ) * profile L m ξ)) := by
    funext ξ; rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  have hint : ∀ m ∈ S, IntervalIntegrable (fun ξ => c m * (profile L n ξ * (cos (π / L * ξ) * profile L m ξ)))
      MeasureTheory.volume 0 L := fun m _ => by
    have : Continuous fun ξ => c m * (profile L n ξ * (cos (π / L * ξ) * profile L m ξ)) := by
      unfold profile; fun_prop
    exact this.intervalIntegrable _ _
  rw [e, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [intervalIntegral.integral_const_mul]
  unfold overlap; ring

/-- The overlap is symmetric, `F_mn = F_nm` (`I-fl.md` G3: "`C = Cᵀ`"). -/
theorem overlap_symm (L : ℝ) (m n : ℕ) : overlap L m n = overlap L n m := by
  unfold overlap
  have e : (fun ξ => profile L m ξ * (cos (π / L * ξ) * profile L n ξ)) =
      fun ξ => profile L n ξ * (cos (π / L * ξ) * profile L m ξ) := by funext ξ; ring
  rw [e]

/-- **The interaction energy as the overlap of the wave with the source** (`I-fl.md` G3,
`H_int = 𝓘ε⟨u, wu⟩/2`): for `u = Σ_n q_n φ_n` on a finite set of indices,
`(𝓘ε/2)(1/L)∫₀ᴸ u (wu) dξ = (𝓘ε/2) Σ_n Σ_m q_n q_m F_nm`. -/
theorem interaction_energy_integral (I ε L : ℝ) (S : Finset ℕ) (q : ℕ → ℝ) :
    I * ε / 2 * (1 / L * ∫ ξ in (0:ℝ)..L, (∑ n ∈ S, q n * profile L n ξ) *
        (cos (π / L * ξ) * ∑ m ∈ S, q m * profile L m ξ)) = interactionEnergy I ε L S q := by
  have e : (fun ξ => (∑ n ∈ S, q n * profile L n ξ) * (cos (π / L * ξ) * ∑ m ∈ S, q m * profile L m ξ)) =
      fun ξ => ∑ n ∈ S, q n * (profile L n ξ * (cos (π / L * ξ) * ∑ m ∈ S, q m * profile L m ξ)) := by
    funext ξ; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro n _; ring
  have hint : ∀ n ∈ S, IntervalIntegrable
      (fun ξ => q n * (profile L n ξ * (cos (π / L * ξ) * ∑ m ∈ S, q m * profile L m ξ))) MeasureTheory.volume 0 L :=
    fun n _ => by
      have : Continuous fun ξ => q n * (profile L n ξ * (cos (π / L * ξ) * ∑ m ∈ S, q m * profile L m ξ)) := by
        unfold profile; fun_prop
      exact this.intervalIntegrable _ _
  have h : ∫ ξ in (0:ℝ)..L, (∑ n ∈ S, q n * profile L n ξ) * (cos (π / L * ξ) * ∑ m ∈ S, q m * profile L m ξ) =
      ∑ n ∈ S, q n * ∫ ξ in (0:ℝ)..L, profile L n ξ * (cos (π / L * ξ) * ∑ m ∈ S, q m * profile L m ξ) := by
    rw [e, intervalIntegral.integral_finsetSum hint]
    exact Finset.sum_congr rfl (fun n _ => intervalIntegral.integral_const_mul _ _)
  have h' : ∀ n ∈ S, 1 / L * (q n * ∫ ξ in (0:ℝ)..L, profile L n ξ *
      (cos (π / L * ξ) * ∑ m ∈ S, q m * profile L m ξ)) = ∑ m ∈ S, q n * q m * overlap L n m := by
    intro n _
    rw [mul_left_comm, drive_projection L S q n, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [h, Finset.mul_sum, Finset.sum_congr rfl h']
  rfl

/-- **The generalized force of the stated drive** (`I-fl.md` G3: "Variation of `H_int` gives `𝓘εwu`, hence
`𝓘(ṙ_n + ω_n²q_n) = G_n`, `G_n = F_n − 𝓘ε(Cq)_n`"): the derivative of `H_int` along the quadrature `q_j` of an
occupied index is `𝓘ε Σ_m F_jm q_m`, so the force of the multiplication source on mode `j` is
`G_j = −𝓘ε(Cq)_j`. -/
theorem drive_force (I ε L : ℝ) (S : Finset ℕ) (q : ℕ → ℝ) (j : ℕ) (hj : j ∈ S) :
    HasDerivAt (fun x => interactionEnergy I ε L S (Function.update q j x))
      (I * ε * ∑ m ∈ S, overlap L j m * q m) (q j) := by
  have hu : ∀ n, HasDerivAt (fun x => Function.update q j x n) (if n = j then 1 else 0) (q j) := by
    intro n
    by_cases h : n = j
    · subst h
      have hf : (fun x => Function.update q n x n) = fun x => x := funext fun x => by simp
      rw [hf, ite_eq_left rfl]
      exact hasDerivAt_id' _
    · have hf : (fun x => Function.update q j x n) = fun _ => q n := funext fun x => by simp [h]
      rw [hf, ite_eq_right h]
      exact hasDerivAt_const _ _
  have hd := (HasDerivAt.fun_sum (u := S) (x := q j) (fun n _ => HasDerivAt.fun_sum (u := S) (x := q j)
    (fun m _ => ((hu n).mul (hu m)).mul_const (overlap L n m)))).const_mul (I * ε / 2)
  unfold interactionEnergy
  convert hd using 1
  rw [Function.update_eq_self]
  have h1 : ∑ n ∈ S, ∑ m ∈ S, ((if n = j then (1:ℝ) else 0) * q m + q n * (if m = j then 1 else 0)) *
      overlap L n m = ∑ m ∈ S, q m * overlap L j m + ∑ n ∈ S, q n * overlap L n j := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' S j (fun n => q m * overlap L n m), ite_eq_left hj]
    · apply Finset.sum_congr rfl; intro n _
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' S j (fun m => q n * overlap L n m), ite_eq_left hj]
  rw [h1]
  have h2 : ∑ n ∈ S, q n * overlap L n j = ∑ m ∈ S, q m * overlap L j m :=
    Finset.sum_congr rfl (fun n _ => by rw [overlap_symm])
  have h3 : ∑ m ∈ S, overlap L j m * q m = ∑ m ∈ S, q m * overlap L j m :=
    Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  rw [h2, h3]
  ring

/-- **The overlap `1/2` on its stated drive** (`I-fl.md` G3: "A first-mode displacement at rest with `f = 0` gives
`q̈₂(0) = −ε(0)q₁(0)/2`"): on a first-mode displacement (`q₂ = 0`, indices `{1, 2}` resolved) the force of the
multiplication source, `G_j = −𝓘ε(Cq)_j` (`Lemma.drive_force`), is `−𝓘εq₁/2` on mode `2` and `0` on mode `1`, and
the source's projection on mode `3` is `0`; the equation of motion `𝓘(q̈₂ + ω₂²q₂) = G₂` of `I-fl.md` G3 (the
stationarity of the action with P6's interaction, flavour P2 and P6, **UNTRACED**; the law list) then gives
`q̈₂(0) = −εq₁/2` (the last conjunct is that arithmetic). No other mode is driven directly; at higher order a finite
drive also reaches non-neighbours (`I-fl.md` G3's published endpoints). -/
theorem drive_first_mode (I ε L ω : ℝ) (hL : 0 < L) (hI : I ≠ 0) (q : ℕ → ℝ) (h2 : q 2 = 0) :
    I * ε * ∑ m ∈ ({1, 2} : Finset ℕ), overlap L 2 m * q m = I * ε * (q 1 / 2) ∧
      I * ε * ∑ m ∈ ({1, 2} : Finset ℕ), overlap L 1 m * q m = 0 ∧
      ∑ m ∈ ({1, 2} : Finset ℕ), overlap L 3 m * q m = 0 ∧
      -(I * ε * (q 1 / 2)) / I - ω ^ 2 * q 2 = -(ε * q 1 / 2) := by
  obtain ⟨h12, h21, h11, h22, _, h31⟩ := example_overlap L hL
  have h32 : overlap L 3 2 = 1 / 2 := by
    rw [neighbour_overlap L hL 3 2 (by norm_num) (by norm_num)]; norm_num
  rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num),
    h21, h22, h11, h12, h31, h32, h2]
  refine ⟨by ring, by ring, by ring, ?_⟩
  field_simp
  ring

/-- **The constant source profile** `w = 1` connects each mode only to itself, `C_mn = δ_mn` (`I-fl.md` G3: "A
constant profile connects each mode only to itself"): a different source preparation. -/
theorem constant_source (L : ℝ) (hL : 0 < L) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    1 / L * ∫ ξ in (0:ℝ)..L, profile L m ξ * (1 * profile L n ξ) = if m = n then 1 else 0 := by
  simp_rw [one_mul]
  rw [profile_orth L hL hm hn]
  split_ifs
  · field_simp
  · ring

/-! ### The driven port transfer (`I-fl.md` G4) -/

theorem cos_sin_hasDerivAt (ω t : ℝ) :
    HasDerivAt (fun s => cos (ω * s)) (-(sin (ω * t) * ω)) t ∧
      HasDerivAt (fun s => sin (ω * s)) (cos (ω * t) * ω) t := by
  constructor
  · have := ((hasDerivAt_id' t).const_mul ω).cos; convert this using 1; ring
  · have := ((hasDerivAt_id' t).const_mul ω).sin; convert this using 1; ring

/-- The closed-form port trajectory has the stated velocity (`ω ≠ 0`, `T ≠ 0`). -/
theorem port_solution_hasDerivAt (a h ω T t : ℝ) (hω : ω ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun s => portSolution a h ω T s) (portVelocity a h ω T t) t := by
  obtain ⟨hc, hs⟩ := cos_sin_hasDerivAt ω t
  have h1 := hc.const_mul a
  have h2 := ((hasDerivAt_id' t).const_mul (h / T)).mul hc
  have h3 := hs.const_mul (h / (T * ω))
  have := (h1.add h2).sub h3
  unfold portSolution portVelocity
  convert this using 1
  field_simp
  ring

/-- The port trajectory solves `𝓘(ẍ + ω²x) = f` for the stated drive (`𝓘, ω, T ≠ 0`). -/
theorem port_velocity_hasDerivAt (I a h ω T t : ℝ) (hI : I ≠ 0) (hω : ω ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun s => portVelocity a h ω T s) (portForce I ω h T t / I - ω ^ 2 * portSolution a h ω T t) t := by
  obtain ⟨hc, hs⟩ := cos_sin_hasDerivAt ω t
  have h1 := (((hasDerivAt_id' t).const_mul (h / T)).mul_const ω).const_add (a * ω)
  have := (h1.mul hs).neg
  unfold portVelocity portForce portSolution
  convert this using 1
  field_simp
  ring

theorem sin_nat_two_pi (j : ℕ) : sin ((j : ℝ) * (2 * π)) = 0 := by
  rw [show (j : ℝ) * (2 * π) = ((2 * j : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi]

/-- `∫₀^{2π} sin²(jt) dt = π` for a positive integer `j`. -/
theorem integral_sin_sq_two_pi (j : ℕ) (hj : 0 < j) :
    ∫ t in (0:ℝ)..(2 * π), sin ((j:ℝ) * t) ^ 2 = π := by
  have hω : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hd : ∀ t, HasDerivAt (fun t => t / 2 - sin ((j:ℝ) * t) * cos ((j:ℝ) * t) / (2 * j))
      (sin ((j:ℝ) * t) ^ 2) t := by
    intro t
    obtain ⟨hc, hs⟩ := cos_sin_hasDerivAt (j:ℝ) t
    have := ((hasDerivAt_id' t).div_const 2).sub ((hs.mul hc).div_const (2 * (j:ℝ)))
    convert this using 1
    have := sin_sq_add_cos_sq ((j:ℝ) * t)
    field_simp
    linear_combination this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t => sin ((j:ℝ) * t) ^ 2).intervalIntegrable _ _)]
  rw [sin_nat_two_pi]; simp

/-- `∫₀^{2π} t sin²(jt) dt = π²` for a positive integer `j` (`I-fl.md` G4: `∫ s sin²(ω_js) ds = T_F²/4`). -/
theorem integral_t_sin_sq_two_pi (j : ℕ) (hj : 0 < j) :
    ∫ t in (0:ℝ)..(2 * π), t * sin ((j:ℝ) * t) ^ 2 = π ^ 2 := by
  have hω : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hd : ∀ t, HasDerivAt (fun t => t ^ 2 / 4 - t * (sin ((j:ℝ) * t) * cos ((j:ℝ) * t)) / (2 * j) +
      sin ((j:ℝ) * t) ^ 2 / (4 * (j:ℝ) ^ 2)) (t * sin ((j:ℝ) * t) ^ 2) t := by
    intro t
    obtain ⟨hc, hs⟩ := cos_sin_hasDerivAt (j:ℝ) t
    have := ((((hasDerivAt_id' t).pow 2).div_const 4).sub
      (((hasDerivAt_id' t).mul (hs.mul hc)).div_const (2 * (j:ℝ)))).add ((hs.pow 2).div_const (4 * (j:ℝ) ^ 2))
    convert this using 1
    have h1 := sin_sq_add_cos_sq ((j:ℝ) * t)
    have key : (j:ℝ) * (j:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hω
    simp only [Pi.mul_apply, show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    linear_combination (t / 2) * h1 + (t * cos ((j:ℝ) * t) ^ 2 / 2 - t * sin ((j:ℝ) * t) ^ 2 / 2 -
      sin ((j:ℝ) * t) * cos ((j:ℝ) * t) * (j:ℝ)⁻¹ / 2) * key
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t => t * sin ((j:ℝ) * t) ^ 2).intervalIntegrable _ _)]
  rw [sin_nat_two_pi]; simp; ring

/-- **The port work** `W_j = 𝓘ω_j²(a_jh_j + h_j²/2)` over one fundamental period `T_F = 2π` at `ω = j`
(`I-fl.md` G4), by direct integration of the source power. -/
theorem port_work (I a h : ℝ) (j : ℕ) (hj : 0 < j) :
    ∫ t in (0:ℝ)..(2 * π), portForce I j h (2 * π) t * portVelocity a h j (2 * π) t =
      I * (j:ℝ) ^ 2 * (a * h + h ^ 2 / 2) := by
  have e : (fun t => portForce I j h (2 * π) t * portVelocity a h j (2 * π) t) = fun t =>
      (2 * I * (j:ℝ) ^ 2 * h / (2 * π) * a) * sin ((j:ℝ) * t) ^ 2 +
        (2 * I * (j:ℝ) ^ 2 * h / (2 * π) * (h / (2 * π))) * (t * sin ((j:ℝ) * t) ^ 2) := by
    funext t; unfold portForce portVelocity; ring
  rw [e, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t => (2 * I * (j:ℝ) ^ 2 * h / (2 * π) * a) * sin ((j:ℝ) * t) ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t => (2 * I * (j:ℝ) ^ 2 * h / (2 * π) * (h / (2 * π))) *
      (t * sin ((j:ℝ) * t) ^ 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq_two_pi j hj, integral_t_sin_sq_two_pi j hj]
  have := pi_pos.ne'
  field_simp

/-- **The driven port transfer** (`I-fl.md` G4; `III-up.md` section III-13): at `ω = j ≥ 1`, `T = 2π`, the
trajectory solves `𝓘(ẍ + ω²x) = f`, starts at `a` at rest, ends at `a + h` at rest, and the port work is
`𝓘ω²(ah + h²/2)`. -/
theorem port_transfer (I a h : ℝ) (j : ℕ) (hI : 0 < I) (hj : 0 < j) :
    (∀ t, HasDerivAt (fun s => portSolution a h j (2 * π) s) (portVelocity a h j (2 * π) t) t) ∧
      (∀ t, HasDerivAt (fun s => portVelocity a h j (2 * π) s)
        (portForce I j h (2 * π) t / I - (j:ℝ) ^ 2 * portSolution a h j (2 * π) t) t) ∧
      portSolution a h j (2 * π) 0 = a ∧ portVelocity a h j (2 * π) 0 = 0 ∧
      portSolution a h j (2 * π) (2 * π) = a + h ∧ portVelocity a h j (2 * π) (2 * π) = 0 ∧
      ∫ t in (0:ℝ)..(2 * π), portForce I j h (2 * π) t * portVelocity a h j (2 * π) t =
        I * (j:ℝ) ^ 2 * (a * h + h ^ 2 / 2) := by
  have hω : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hT : (2 * π) ≠ 0 := by positivity
  refine ⟨fun t => port_solution_hasDerivAt a h j (2 * π) t hω hT,
    fun t => port_velocity_hasDerivAt I a h j (2 * π) t hI.ne' hω hT, ?_, ?_, ?_, ?_, port_work I a h j hj⟩
  · unfold portSolution; simp
  · unfold portVelocity; simp
  · unfold portSolution
    rw [cos_nat_mul_two_pi, sin_nat_two_pi]; field_simp; ring
  · unfold portVelocity
    rw [sin_nat_two_pi]; ring

/-- **The energy account of a port** (`I-fl.md` G4, "the energy received and delivered by the source calculated
separately"): the mode's energy at rest at `a` is `𝓘ω²a²/2`, at rest at `a + h` it is `𝓘ω²(a + h)²/2`, and the
work the source does on the mode is exactly their difference. -/
theorem port_energy_account (I a h : ℝ) (j : ℕ) (hI : 0 < I) (hj : 0 < j) :
    I / 2 * (portVelocity a h j (2 * π) 0 ^ 2 + (j:ℝ) ^ 2 * portSolution a h j (2 * π) 0 ^ 2) =
        modeEnergy I j a ∧
      I / 2 * (portVelocity a h j (2 * π) (2 * π) ^ 2 + (j:ℝ) ^ 2 * portSolution a h j (2 * π) (2 * π) ^ 2) =
        modeEnergy I j (a + h) ∧
      ∫ t in (0:ℝ)..(2 * π), portForce I j h (2 * π) t * portVelocity a h j (2 * π) t =
        modeEnergy I j (a + h) - modeEnergy I j a := by
  obtain ⟨_, _, s0, v0, sT, vT, w⟩ := port_transfer I a h j hI hj
  refine ⟨?_, ?_, ?_⟩
  · rw [s0, v0]; unfold modeEnergy; ring
  · rw [sT, vT]; unfold modeEnergy; ring
  · rw [w]; unfold modeEnergy; ring

/-- **The worked port example** (`III-up.md` section III-13; the program, block 11; `I-fl.md` G4), in
`𝓘_F = ω₁ = 1`: mode `1` is carried from `√2` at rest to `0` at rest and mode `2` from `0` to `1` at rest; the
energies go from `(1, 0)` to `(0, 2)`; the actions are `1` before and `1` after (the matched action of flavour P5);
the port works are `−1` and `+2`, and the net `1` supplied by the source is the change of the flavour energy. -/
theorem port_example_wave :
    portSolution √2 (-√2) ((1:ℕ):ℝ) (2 * π) (2 * π) = 0 ∧ portVelocity √2 (-√2) ((1:ℕ):ℝ) (2 * π) (2 * π) = 0 ∧
      portSolution 0 1 ((2:ℕ):ℝ) (2 * π) (2 * π) = 1 ∧ portVelocity 0 1 ((2:ℕ):ℝ) (2 * π) (2 * π) = 0 ∧
      modeEnergy 1 1 √2 = 1 ∧ modeEnergy 1 2 0 = 0 ∧ modeEnergy 1 1 0 = 0 ∧ modeEnergy 1 2 1 = 2 ∧
      modeAction 1 1 √2 = 1 ∧ modeAction 1 2 1 = 1 ∧
      ∫ t in (0:ℝ)..(2 * π), portForce 1 ((1:ℕ):ℝ) (-√2) (2 * π) t * portVelocity √2 (-√2) ((1:ℕ):ℝ) (2 * π) t = -1 ∧
      ∫ t in (0:ℝ)..(2 * π), portForce 1 ((2:ℕ):ℝ) 1 (2 * π) t * portVelocity 0 1 ((2:ℕ):ℝ) (2 * π) t = 2 ∧
      (modeEnergy 1 1 0 + modeEnergy 1 2 1) - (modeEnergy 1 1 √2 + modeEnergy 1 2 0) = (-1) + 2 := by
  obtain ⟨_, _, _, _, s1, v1, w1⟩ := port_transfer 1 √2 (-√2) 1 one_pos one_pos
  obtain ⟨_, _, _, _, s2, v2, w2⟩ := port_transfer 1 0 1 2 one_pos two_pos
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : √2 ^ 2 = 2 := by rw [sq, h2]
  refine ⟨by rw [s1]; ring, v1, by rw [s2]; ring, v2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold modeEnergy; rw [hs]; norm_num
  · unfold modeEnergy; norm_num
  · unfold modeEnergy; norm_num
  · unfold modeEnergy; norm_num
  · unfold modeAction; rw [hs]; norm_num
  · unfold modeAction; norm_num
  · rw [w1]; push_cast; rw [neg_sq, hs, mul_neg, h2]; norm_num
  · rw [w2]; push_cast; norm_num
  · unfold modeEnergy; rw [hs]; norm_num

/-- **An unaddressed mode evolves freely** (`I-fl.md` G4: "An initially occupied unaddressed mode returns to its
initial quadratures"): with `h = 0` the drive vanishes and the trajectory is `a cos(ωt)`, back at `a` at rest after
`T = 2π` for `ω = j`. -/
theorem unaddressed_mode (I a : ℝ) (j : ℕ) (t : ℝ) :
    portForce I j 0 (2 * π) t = 0 ∧ portSolution a 0 j (2 * π) t = a * cos ((j:ℝ) * t) ∧
      portSolution a 0 j (2 * π) (2 * π) = a := by
  unfold portForce portSolution
  refine ⟨by ring, by ring, ?_⟩
  rw [cos_nat_mul_two_pi]; ring

/-! ### The registered port readout (`I-fl.md` G4, the constructive readout) -/

/-- **The onset power of a registered port** `f = F₀φ_j` on an occupied mode `j` is `⟨f, u̇⟩ = F₀ r_j`
(`I-fl.md` G4: "apply `f = F₀φ_j` and read the instantaneous power at onset. The work identity gives
`r_j(0) = Ė_F(0⁺)/F₀`"). -/
theorem port_onset_power (L : ℝ) (hL : 0 < L) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (A δ : ℕ → ℝ)
    (v τ F₀ : ℝ) (j : ℕ) (hj : 0 < j) (hjS : j ∈ S) :
    1 / L * ∫ ξ in (0:ℝ)..L, (F₀ * profile L j ξ) * waveVel S A δ v L τ ξ = F₀ * modeR A δ v L j τ := by
  have e : (fun ξ => (F₀ * profile L j ξ) * waveVel S A δ v L τ ξ) =
      fun ξ => F₀ * (profile L j ξ * waveVel S A δ v L τ ξ) := by funext ξ; ring
  rw [e, intervalIntegral.integral_const_mul, mul_left_comm, (transform L hL S hS A δ v τ j hj).2, ite_eq_left hjS]

/-- **The two-reading inverse of the port** (`I-fl.md` G4: "On a separately prepared copy let the wave run freely
for `π/(2ω_j)` before probing. Then `r_j = −ω_jq_j(0)`. Two readings recover both initial quadratures"): the
velocity quadrature a quarter cycle later is `−ω_j q_j(0)`, and the two quadratures at `0` give the modal energy
`(𝓘/2)(r_j² + ω_j²q_j²) = 𝓘ω_j²A_j²/2`; an index is occupied exactly when that energy is positive. -/
theorem port_readout_inverse (I : ℝ) (A δ : ℕ → ℝ) (v L : ℝ) (j : ℕ) (hω : modeFreq v L j ≠ 0) :
    modeR A δ v L j (π / (2 * modeFreq v L j)) = -(modeFreq v L j * modeQ A δ v L j 0) ∧
      I / 2 * (modeR A δ v L j 0 ^ 2 + modeFreq v L j ^ 2 * modeQ A δ v L j 0 ^ 2) =
        modeEnergy I (modeFreq v L j) (A j) := by
  constructor
  · unfold modeR modeQ
    rw [show modeFreq v L j * (π / (2 * modeFreq v L j)) + δ j = δ j + π / 2 by field_simp; ring,
      sin_add_pi_div_two]
    simp; ring
  · unfold modeR modeQ modeEnergy
    have := sin_sq_add_cos_sq (modeFreq v L j * 0 + δ j)
    linear_combination (I / 2 * A j ^ 2 * modeFreq v L j ^ 2) * this

/-! ### The fixed-end spectrum: the indices are the positive integers -/

/-- **The fixed-end spectrum** for profiles given only on `[0, L]` (`I-fl.md` G1, `−X″ = k²X` with both ends
fixed): every nonzero solution is `c sin(nπx/L)` with `n ≥ 1` and `λ = (nπ/L)²`. By name from the pilot's
closure `Pilot.Closed.dirichlet_spectrum_interval_goal_closed` (provisional at the pilot's audit status), stated at
its type here. -/
theorem fixed_end_spectrum (L lam : ℝ) (hL : 0 < L) (X X' : ℝ → ℝ)
    (hX : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt X (X' x) (Set.Icc 0 L) x)
    (hX' : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt X' (-lam * X x) (Set.Icc 0 L) x)
    (h0 : X 0 = 0) (hL0 : X L = 0) (hne : ∃ x ∈ Set.Icc 0 L, X x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ lam = (n * π / L) ^ 2 ∧ ∃ c : ℝ, ∀ x ∈ Set.Icc 0 L, X x = c * Real.sin (n * π / L * x) :=
  Pilot.Closed.dirichlet_spectrum_interval_goal_closed L lam hL X X' hX hX' h0 hL0 hne

/-- Every positive index is in the spectrum: `φ_n` vanishes at both ends and `φ_n″ = −(nπ/L)²φ_n`. -/
theorem profile_mode (L : ℝ) (hL : L ≠ 0) (n : ℕ) (ξ : ℝ) :
    profile L n 0 = 0 ∧ profile L n L = 0 ∧ HasDerivAt (fun x => profile L n x) (slopeProfile L n ξ) ξ ∧
      HasDerivAt (fun x => slopeProfile L n x) (-((n * π / L) ^ 2 * profile L n ξ)) ξ := by
  refine ⟨by unfold profile; simp, ?_, profile_hasDerivAt L n ξ, slopeProfile_hasDerivAt L n ξ⟩
  unfold profile
  rw [show (n:ℝ) * π / L * L = n * π by field_simp, sin_nat_mul_pi]; ring

/-! ### The prepared indices and their tags: counts -/

/-- **Six names for six designated indices** (`I-fl.md` N1, "Physical species count"; `III-up.md` section
III-30): for every set of six indices there are `6! = 720` bijections from six names to it. -/
theorem bijections_six (S : Finset ℕ) (hS : S.card = 6) : Fintype.card (Fin 6 ≃ S) = 720 := by
  have e : Fin 6 ≃ S := Fintype.equivOfCardEq (by simp [hS])
  rw [Fintype.card_equiv e, Fintype.card_fin]
  rfl

/-- **Within independent electric signs** (`I-fl.md` N1: "If independent electric signs partition both into
matching groups of three, `3!3! = 36` within-sign assignments remain"): with the names and the indices each split
into two groups of three, the bijections that send each group to its matching group number `36`. -/
theorem bijections_within_signs :
    Fintype.card {σ : Equiv.Perm (Fin 3 ⊕ Fin 3) // ∀ x, (σ x).isLeft = x.isLeft} = 36 := by
  have hinj : Function.Injective (Equiv.Perm.sumCongrHom (Fin 3) (Fin 3)) :=
    Equiv.Perm.sumCongrHom_injective
  have e : {σ : Equiv.Perm (Fin 3 ⊕ Fin 3) // ∀ x, (σ x).isLeft = x.isLeft} ≃
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) := by
    refine (Equiv.subtypeEquivRight ?_).trans ((Equiv.ofInjective _ hinj).symm)
    intro σ
    constructor
    · intro h
      apply Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      rintro _ ⟨x, rfl⟩
      have hx := h (Sum.inl x)
      rcases hσ : σ (Sum.inl x) with y | y
      · exact ⟨y, rfl⟩
      · rw [hσ] at hx; simp at hx
    · rintro ⟨⟨a, b⟩, rfl⟩ x
      rcases x with x | x <;> rfl
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- **The sine spectrum has six-index sets beyond every bound** (`I-fl.md` N1: "The sine spectrum itself has
infinitely many six-index subsets"): for every `N` there are six positive indices all above `N`. -/
theorem six_sets_unbounded (N : ℕ) : ∃ S : Finset ℕ, S.card = 6 ∧ ∀ n ∈ S, N < n ∧ 0 < n := by
  refine ⟨Finset.Ioc N (N + 6), by simp, fun n hn => ?_⟩
  rw [Finset.mem_Ioc] at hn
  exact ⟨hn.1, by omega⟩

/-- **A relabelling keeps the designated indices.** For every assignment `ι` of six names to indices and every
permutation `σ` of the names, `ι ∘ σ` has the same set of indices, and is injective when `ι` is: a reading of the
occupied indices alone leaves every one of the `720` relabellings in place. The tag is not a flavour reading. -/
theorem relabel_keeps_indices (ι : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 6)) :
    Set.range (ι ∘ σ) = Set.range ι ∧ (Function.Injective ι → Function.Injective (ι ∘ σ)) :=
  ⟨by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ], fun h => h.comp σ.injective⟩

/-! ### The separate timing domain: the four neutral-meson beats, at their own strength -/

/-- **The exact surviving spacing set** on the timing domain (manuscript section 2.3, "The match"; `P_REPORT.md`
section 7, items 1 and 2): `Ω_F` passes the four windows exactly when it lies in
`[5.284, 508.7/96] ∪ ⋃_{k≥2} [5.284/k, 5.302/k]` rad ns⁻¹. By name from the certified
`Patterns.Finite.Flavour.four_window_set`; the disconnected set itself, not its upper bound. -/
theorem exact_timing_set (ω : ℝ) :
    Patterns.Finite.Flavour.passes ω ↔
      ω ∈ Set.Icc (5284 / 1000 : ℝ) (5087 / 960 : ℝ) ∨
        ∃ k : ℕ, 2 ≤ k ∧ ω ∈ Set.Icc ((5284 / 1000 : ℝ) / k) ((5302 / 1000 : ℝ) / k) :=
  Patterns.Finite.Flavour.four_window_set ω

/-- The exact maximum of the surviving set, `5087/960`, passes, and every passing spacing lies below it (certified
`Patterns.Finite.Flavour.exact_maximum`); the witness gaps `(1, 2, 96, 3358)` at `Ω = 5.290` put each rate in its
window (certified `four_gap_witness`). -/
theorem timing_set_maximum :
    (Patterns.Finite.Flavour.passes (5087 / 960) ∧ ∀ ω, Patterns.Finite.Flavour.passes ω → ω ≤ 5087 / 960) ∧
      ∀ i : Fin 4, (Patterns.Finite.Flavour.witnessGap i : ℝ) * (529 / 100 : ℝ) ∈ Patterns.Finite.Flavour.window i :=
  ⟨Patterns.Finite.Flavour.exact_maximum, Patterns.Finite.Flavour.four_gap_witness⟩

/-- **The alias moves on the timing domain** (manuscript section 2.3; `Pilot.P.ManualFlavour`): dilation by two
keeps every beat rate and doubles every gap; the common translation keeps every gap and the spacing, on every alias
point. The set of points that pass the four windows is nonempty (certified `Pilot.P.ManualFlavour.alias_nonempty`).
That the dilated and translated partners of a passing point still pass is the pilot's
`Pilot.P.ManualFlavour.fits_dilate2` and `fits_translate1`; the pilot's "not yet fixed" theorems
`Pilot.Unfixed.FlavourAlias.spacing`, `gap`, `mode_m`, `mode_n` and its fixing theorems
`Pilot.Fixes.FlavourAlias.gaps`, `spacing` rest on them. All of these assume the pilot's agreement predicate and are
carried at their pilot status (provisional) by name; a Lemma here assumes no agreement predicate. -/
theorem alias_moves (p : Pilot.P.ManualFlavour.AliasPoint) (i : Fin 4) :
    Pilot.P.ManualFlavour.rate (Pilot.P.ManualFlavour.dilate2 p) i = Pilot.P.ManualFlavour.rate p i ∧
      Pilot.P.ManualFlavour.gap (Pilot.P.ManualFlavour.dilate2 p) i = 2 * Pilot.P.ManualFlavour.gap p i ∧
      Pilot.P.ManualFlavour.gap (Pilot.P.ManualFlavour.translate1 p) i = Pilot.P.ManualFlavour.gap p i ∧
      (Pilot.P.ManualFlavour.translate1 p).Ω = p.Ω ∧ ∃ q, Pilot.Fits.FlavourAlias q :=
  ⟨Pilot.P.ManualFlavour.rate_dilate2 p i, Pilot.P.ManualFlavour.gap_dilate2 p i,
    Pilot.P.ManualFlavour.gap_translate1 p i, rfl, Pilot.P.ManualFlavour.alias_nonempty⟩

/-- **The worked preparation's beat has the same aliases.** The two occupied indices `(1, 2)` have gap `1`; every
translation `(1 + s, 2 + s)` keeps that gap, and the dilation `(k, 2k)` at spacing `Ω/k` keeps the beat rate
`1 · Ω` (certified `Patterns.Finite.Flavour.dilation_preserves_rates`, `translation_preserves_gap`); the two-line
comparison on lines `1` and `2` reads `sin²(Ωτ/2)` (certified `Patterns.Analysis.Flavour.two_line_fringe`). No
beat reading of the worked preparation fixes `n_u = 1`. -/
theorem example_beat_alias (Ω τ : ℝ) (s k : ℕ) (hk : 1 ≤ k) :
    (((2 + s : ℕ) : ℤ) - ((1 + s : ℕ) : ℤ) = 1) ∧
      (((2 * k : ℕ) : ℤ) - ((k : ℕ) : ℤ) = ((k * 1 : ℕ) : ℤ)) ∧
      ((k * 1 : ℕ) : ℝ) * (Ω / k) = ((1 : ℕ) : ℝ) * Ω ∧
      Patterns.Analysis.Flavour.portIntensity Ω {1, 1 + 1} (Patterns.Analysis.Flavour.balancedSource 1)
        (Patterns.Analysis.Flavour.balancedDetector 1) τ = Real.sin (((1 : ℕ) : ℝ) * Ω * τ / 2) ^ 2 := by
  refine ⟨by push_cast; ring, by push_cast; ring, Patterns.Finite.Flavour.dilation_preserves_rates Ω 1 k hk,
    Patterns.Analysis.Flavour.two_line_fringe Ω 1 one_pos τ⟩

/-! ### Why the free flavour equations supply no closing `G_F` (`I-fl.md` N1) -/

/-- **Amplitude scaling** sends `E` and `J` to `λ²E` and `λ²J` (`I-fl.md` N1: "Scaling `(q, r) ↦ λ(q, r)`
preserves every homogeneous wave and boundary equation. It sends each `E_n, J_n` to `λ²E_n, λ²J_n`"). -/
theorem amplitude_scaling (I ω A r : ℝ) :
    modeEnergy I ω (r * A) = r ^ 2 * modeEnergy I ω A ∧ modeAction I ω (r * A) = r ^ 2 * modeAction I ω A := by
  unfold modeEnergy modeAction; constructor <;> ring

/-- **No least positive action**: every occupied mode with positive action has a solved partner carrying half of
it (`I-fl.md` N1: "An occupied first mode can carry less action than any proposed positive floor"). -/
theorem no_least_action (I ω A : ℝ) (h : 0 < modeAction I ω A) :
    0 < modeAction I ω (A / √2) ∧ modeAction I ω (A / √2) = modeAction I ω A / 2 := by
  have e : modeAction I ω (A / √2) = modeAction I ω A / 2 := by
    unfold modeAction
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  exact ⟨by rw [e]; linarith, e⟩

/-- **The one-mode test** (`I-fl.md` N1: "For any trial action `s > 0`, choose `A₁ = √(s/(𝓘ω₁))`. The wave
returns, and `J₁ = s/2`. The independent action phase `e^{2πiJ₁/s}`, if imposed as a test, equals `−1`"). -/
theorem half_action_mode (I ω s : ℝ) (hI : 0 < I) (hω : 0 < ω) (hs : 0 < s) :
    modeAction I ω (√(s / (I * ω))) = s / 2 ∧
      Complex.exp (2 * π * Complex.I * (((s / 2) / s : ℝ) : ℂ)) = -1 := by
  constructor
  · unfold modeAction
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  · rw [show ((s / 2) / s : ℝ) = 1 / 2 by field_simp]
    rw [show 2 * (π : ℂ) * Complex.I * (((1 / 2 : ℝ)) : ℂ) = π * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I

/-- **The form of a closing**: a comparison phase `e^{2πix/s}` returns exactly when `x/s` is an integer. -/
theorem closing_form (x s : ℝ) (hs : s ≠ 0) :
    Complex.exp (2 * π * Complex.I * ((x / s : ℝ) : ℂ)) = 1 ↔ ∃ m : ℤ, x = m * s := by
  rw [Complex.exp_eq_one_iff]
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) Complex.I_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : ((x / s : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi; rw [hm]; ring
    have h2 : x / s = (m : ℝ) := by exact_mod_cast h1
    field_simp at h2; linarith
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [show ((m * s / s : ℝ)) = (m : ℝ) by field_simp]
    push_cast; ring

/-- **The two candidate cycles** (`I-fl.md` N1: a common-phase rotation of every oscillator gives `Σ J_n = Q_F`;
time evolution over `T_F` traverses orbit `n` exactly `n` times and gives `Σ nJ_n = E_F/ω₁`): on every finite
superposition, `Σ_n E_n = ω₁ Σ_n n J_n`. On the worked preparation the two cycles read `Q_F` and `4Q_F/3`. -/
theorem candidate_cycles (I v L : ℝ) (S : Finset ℕ) (A : ℕ → ℝ) :
    ∑ n ∈ S, modeEnergy I (modeFreq v L n) (A n) =
      modeFreq v L 1 * ∑ n ∈ S, (n : ℝ) * modeAction I (modeFreq v L n) (A n) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [energy_action]
  unfold modeFreq modeAction; push_cast; ring

/-- **The clock registration** (`III-up.md` section III-09, "Internal clocks": "The canonical momentum is unchanged,
so every action-type reading is unchanged: ... the flavour `J_n` ... Energies and frequencies scale by `f_a`"): on
the laboratory clock `dτ_F = f dT` a mode has storage coefficient `𝓘/f` and frequency `fω`; its action is the same
and its energy is `f` times its energy on the flavour clock. -/
theorem clock_registration (I ω A f : ℝ) (hf : f ≠ 0) :
    modeAction (I / f) (f * ω) A = modeAction I ω A ∧ modeEnergy (I / f) (f * ω) A = f * modeEnergy I ω A := by
  unfold modeAction modeEnergy
  constructor
  · field_simp
  · field_simp

/-- **What a tagged flavour readout would test** (`III-up.md` section III-09, the table of reference wholes, the
column "Flavour action shares `(n_u, n_d)`", on UP-N1's indices `(1, 2)`): the flavour energies
`E_F = ω₁Q_F(c_u + 2c_d)` of the reference shares are `4/3` for `p` and `p̄` `(2/3, 1/3)`, `5/3` for `n`
`(1/3, 2/3)`, `3/2` for `π^±` `(1/2, 1/2)` and `1` for `Δ⁺⁺` `(1, 0)`, in units `ω₁Q_F`; only the share list
with no action at index `2` reaches the least value `1` (`Lemma.least_energy`). -/
theorem reference_flavour_energies :
    (1:ℝ) * (2 / 3) + 2 * (1 / 3) = 4 / 3 ∧ (1:ℝ) * (1 / 3) + 2 * (2 / 3) = 5 / 3 ∧
      (1:ℝ) * (1 / 2) + 2 * (1 / 2) = 3 / 2 ∧ (1:ℝ) * 1 + 2 * 0 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end Lemma

/-! ## Closures: each concludes its frozen target by name

Each closure below has no hypothesis. Its physical reading, that the Form is the flavour wave of the prepared whole
and that its readings are the whole's flavour readings, is conditional on the claim's atoms (flavour P1-P6, UP-N1,
the beat interpretation and the carried clock, as claims.json assigns them per claim); that condition belongs to the
physical identification, and the mathematics holds without it. -/

namespace Closed

/-- **The worked preparation's shares (claim III-09-FL).** Indices `n_u = 1`, `n_d = 2` with action shares `2/3`
and `1/3` of `Q_F`: equal modal energies `ω₁ · 2Q_F/3 = 2ω₁ · Q_F/3`, total `4ω₁Q_F/3`, for every `ω₁, Q_F`.
`III-up.md` section III-09, the flavour row. The same numbers are those of the two occupied modes of the flavour
wave on the interval by quadrature at every clock reading (`Lemma.example_wave`, `Lemma.example_modes`). DERIVED on
the flavour Form; physical reading conditional on flavour P1-P3 (UNTRACED); the labels `n_u`, `n_d` are UP-N1's
(UNTRACED). Equal modal energies fix only `n_d = 2n_u` (`Lemma.equal_energy_iff`, `Lemma.dilated_example`). -/
theorem example_shares_closed : Quarks.Up.Targets.Flavour.example_shares_goal := by
  intro ω₁ QF; constructor <;> ring

/-- **The flavour energy of the `d → u` change (claim III-13-FL).** Moving action `Q_F/3` from `n_d` to `n_u`
changes the flavour energy by `(n_u − n_d)ω₁Q_F/3`: on UP-N1's `(1, 2)` the release `−ω₁Q_F/3`, and the change
releases energy exactly when `n_u < n_d`, for every pair of indices (`ω₁Q_F > 0`). `III-up.md` section III-13. The
swapped choice `(2, 1)` costs `+ω₁Q_F/3` (`Lemma.swapped_example`). DERIVED on the flavour Form; the sign rests on
UP-N1's `n_u < n_d` (UNTRACED). The physical sign is stopped at `G_F` and an independently registered flavour tag
(`III-up.md` D5; `Leaf.flavour_closing`, `Leaf.independent_tag`); the physical transition is stopped at III-13's end
state ("no two-particle coupling supplies the source profile, signed spin response, branch support and reciprocal
external impulse, and no charge-changing electric map is supplied"; `III-up.md` D8; gap QS-05-D11). -/
theorem transition_energy_closed : Quarks.Up.Targets.Flavour.transition_energy_goal := by
  intro ω₁ QF hpos nu nd
  dsimp only
  have e : (nu:ℝ) * ω₁ * (QF / 3) - (nd:ℝ) * ω₁ * (QF / 3) = ((nu:ℝ) - nd) * (ω₁ * QF) / 3 := by ring
  rw [e]
  constructor
  · intro h1 h2; subst h1; subst h2; push_cast; ring
  · constructor
    · intro h
      have hlt : (nu:ℝ) - nd < 0 := by
        by_contra hc
        have hc' : 0 ≤ (nu:ℝ) - nd := not_lt.mp hc
        have : 0 ≤ ((nu:ℝ) - nd) * (ω₁ * QF) / 3 := div_nonneg (mul_nonneg hc' hpos.le) (by norm_num)
        linarith
      have : (nu:ℝ) < nd := by linarith
      exact_mod_cast this
    · intro h
      have h' : (nu:ℝ) < nd := by exact_mod_cast h
      have : ((nu:ℝ) - nd) * (ω₁ * QF) < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
      linarith

/-- **The neighbouring-mode overlap (claim III-13-OVERLAP).** For the multiplication source `w = cos(πξ/L)`,
`F_mn = (δ_{m,n+1} + δ_{m,n−1})/2` on every pair of positive indices. `III-up.md` sections III-13 and III-29;
`I-fl.md` G3. Proved in this step from mathlib (`Lemma.neighbour_overlap`); the same statement is certified
upstream as `Patterns.Analysis.Spectra.flavour_multiplication_matrix`, a module outside QS-05's reuse list. On the
worked preparation `F₁₂ = F₂₁ = 1/2` (`Lemma.example_overlap`). On its stated drive, the multiplication interaction
`H_int = (𝓘ε/2)⟨u, wu⟩ = (𝓘ε/2)Σ q_nq_mF_nm` (`Lemma.interaction_energy_integral`), the force on mode `j` is
`G_j = −𝓘ε(Cq)_j` (`Lemma.drive_force`, the derivative of `H_int`), `−𝓘εq₁/2` on mode `2` and `0` on mode `1` for a
first-mode displacement (`Lemma.drive_first_mode`); with `I-fl.md` G3's equation of motion `𝓘(q̈_n + ω_n²q_n) = G_n`
(the stationarity of the action with P6's interaction, a row of the law list, not formalized) mode `2` starts with
`q̈₂(0) = −εq₁/2`. On the dilated alternatives `(k, 2k)`, `k ≥ 2`, the entry is `0` (`Lemma.overlap_dilated`); on
every translation `(1 + s, 2 + s)` it is `1/2` (`Lemma.overlap_translated`). DERIVED on the flavour Form; physical reading conditional on flavour P1 and P6
(UNTRACED), and on II-wF's source profile as a source preparation. -/
theorem neighbour_overlap_closed : Quarks.Up.Targets.Flavour.neighbour_overlap_goal :=
  fun L hL m n hm hn => Lemma.neighbour_overlap L hL m n hm hn

/-- **The driven port transfer (claim III-13-PORT).** For `ω = j ≥ 1` and `T = 2π` the drive
`f = −2𝓘ωh sin(ωt)/T` carries mode `j` from `a` at rest to `a + h` at rest; the closed form solves `𝓘(ẍ + ω²x) = f`;
the port work is `𝓘ω²(ah + h²/2)`, the change of the mode's energy (`Lemma.port_energy_account`). `III-up.md`
section III-13; `I-fl.md` G4. DERIVED on the flavour Form; physical reading conditional on flavour P2 and the
supplied additive port P6 (UNTRACED). -/
theorem port_transfer_closed : Quarks.Up.Targets.Flavour.port_transfer_goal := by
  intro I a h j hI hj
  exact Lemma.port_transfer I a h j hI hj

/-- **The worked port numbers (claim III-13-PORT-NUM).** In `𝓘_F = ω₁ = 1`: mode 1 with `a = √2`, `h = −√2` has
work `−1`; mode 2 with `a = 0`, `h = 1` has work `+2`; the source supplies `1` net. `III-up.md` section III-13; the
program, block 11. The trajectories, energies `(1, 0) → (0, 2)`, the matched action `1 → 1` and the integrals of the
source power are `Lemma.port_example_wave`. DERIVED; physical reading conditional on the matched-action preparation
P5 and the port P6 (UNTRACED). -/
theorem port_example_closed : Quarks.Up.Targets.Flavour.port_example_goal := by
  unfold Quarks.Up.Targets.Flavour.port_example_goal
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by norm_num, by ring, by norm_num⟩
  rw [neg_sq, hs, mul_neg, h2]; norm_num

/-- **A pure mode keeps its energy (claim FL-PURE).** `x = A cos(ωτ + φ)` holds `E = 𝓘ω²A²/2` at every clock
reading, with both quadratures kept. Manuscript section 2.3; `III-up.md` section III-09. On a whole wave the energy by
quadrature is the same at every clock reading (`Lemma.wave_energy_modal`), and at a displacement zero the velocity
quadrature carries the reading (`Lemma.port_readout_inverse`). DERIVED on flavour P2-P3 (UNTRACED). -/
theorem pure_mode_closed : Quarks.Up.Targets.Flavour.pure_mode_goal := by
  intro I ω A φ τ
  unfold modeEnergy
  have := sin_sq_add_cos_sq (ω * τ + φ)
  linear_combination (I / 2 * A ^ 2 * ω ^ 2) * this

/-- **Six indices for six names (claim III-30-BIJ).** `|Perm(Fin 6)| = 6! = 720`. `III-up.md` section III-30;
`I-fl.md` N1. For every set of six designated indices there are `720` bijections from six names to it
(`Lemma.bijections_six`); with independent electric signs `36` (`Lemma.bijections_within_signs`); every relabelling
keeps the designated indices (`Lemma.relabel_keeps_indices`); six-index sets exist beyond every bound
(`Lemma.six_sets_unbounded`); every index carries every energy and every action (`Lemma.every_index_every_reading`).
The flavour dynamics does not select the up index: the selection is stopped at `G_F` and at an independently
registered flavour tag (`III-up.md` D5). Physical reading of a singly occupied index as a candidate type: flavour P4
(UNTRACED). -/
theorem bijection_count_closed : Quarks.Up.Targets.Flavour.bijection_count_goal := by
  unfold Quarks.Up.Targets.Flavour.bijection_count_goal
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

/-- **The alias set on the timing domain (claim FL-ALIAS).** Multiplying a gap by `k` and dividing the spacing by
`k` keeps the rate, and shifting both indices of a pair keeps the gap. Manuscript section 2.3, "The match". By name
from the certified `Patterns.Finite.Flavour.dilation_preserves_rates` and `translation_preserves_gap`. The exact
surviving spacing set (not its upper bound) is `Lemma.exact_timing_set`, its maximum and witness
`Lemma.timing_set_maximum`, the pilot's alias moves `Lemma.alias_moves`; the worked preparation's own beat has the
same aliases (`Lemma.example_beat_alias`). DERIVED arithmetic; the reading of a published neutral-meson rate as the
beat `dΩ_F` is the comparison beat interpretation (IMPORT), on the carried-clock branch (UNTRACED), on the timing
domain of the four neutral-meson systems only. -/
theorem alias_closed : Quarks.Up.Targets.Flavour.alias_goal := by
  refine ⟨fun Ω d k hk => ?_, fun m n s => ?_⟩
  · rw [Nat.mul_comm]
    exact Patterns.Finite.Flavour.dilation_preserves_rates Ω d k hk
  · push_cast
    exact Patterns.Finite.Flavour.translation_preserves_gap n m s

end Closed

/-! ## The two stops -/

namespace Leaf

/-- **Leaf of kind R (open), the stop of flavour admission: `G_F`.** `III-up.md` section III-14 (the flavour row:
"**Stopped at** `G_F`"), Appendix D, D5 ("The physical comparison that selects complete flavour preparations");
`I-fl.md` N1 ("The missing physical step is an action-phase comparison that picks out complete flavour
preparations among those solutions"; "Which cycle carries a physical comparison for a complete flavour wave, on
which domain it must close, and what measurement fixes a corresponding scale are undetermined"; end state:
"Complete flavour packets are **stopped at** [the physical comparison and domain determining `G_F(s)`]"). The
missing comparison, in the wave's own variables, the solutions `(S, A, δ)` (a finite set `S` of positive indices,
the amplitudes `A_n` and the phases `δ_n`, so both quadratures and every relative phase, `I-fl.md` G1 and G5): an
action unit `s_F > 0` and, on the solutions that are complete flavour packets (`complete`, the domain
`W_{F,adm} = {s ∈ W_{F,solutions} : G_F(s)}`), the reading compared around the comparison cycle (`cycle`) returns,
`e^{2πi·cycle(S, A, δ)/s_F} = 1`, equivalently `cycle/s_F ∈ ℤ` (`Lemma.closing_form`). Its three unknowns are what is
not yet understood: the domain of complete flavour packets, including whether it depends on the relative phases;
the cycle, among the two the source names, each a function of the solution (a common-phase rotation,
`Σ J_n = Q_F` with `J_n = modeAction 𝓘 ω_n A_n`; time evolution over `T_F`, `Σ nJ_n = E_F/ω₁`,
`Lemma.candidate_cycles`; on the worked preparation `Q_F` and `4Q_F/3`), or a reading that depends on the relative
phases ("Energy shares omit information accessible in the relative phase", `I-fl.md` G5); and the unit `s_F` with an
independent calibration (no flavour unit is supplied, and none is borrowed from another space: `III-up.md` section
III-14, "Transformation of the units"). The reason the free flavour equations supply none is derived: amplitude
scaling keeps the Form and scales `E` and `J` by `λ²` (`Lemma.amplitude_scaling`, `Lemma.no_least_action`), and for
every trial action `s > 0` a solved returning mode carries `J₁ = s/2` with phase `e^{2πiJ₁/s} = −1`
(`Lemma.half_action_mode`). The same three results are the basis of a further result the sources state: **MS A1 is
unavailable for flavour** (`III-up.md` section III-14, the flavour row; `I-fl.md` N1: "MS A1 is unavailable for
flavour, so the observer-scoped minimum-step theorem of MS §5.6, which assumes A1–A7, is unavailable on this
space"). It decides which index is up (with the tag below), the admission of complete flavour packets and the
physical sign of the flavour energy change in `d → u` (`III-up.md` D5). The observations that would bear on it: a
tagged flavour readout on complete preparations (`III-up.md` D5), and `I-fl.md` Appendix D, row N1: "Measure action
or an equivalent calibrated step on independently prepared wholes, including what happens under continuous
amplitude variation." Nothing in this step assumes it. -/
def flavour_closing (complete : Finset ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop)
    (cycle : Finset ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (sF : ℝ) : Prop :=
  0 < sF ∧ ∀ (S : Finset ℕ) (A δ : ℕ → ℝ), complete S A δ →
    Complex.exp (2 * π * Complex.I * ((cycle S A δ / sF : ℝ) : ℂ)) = 1

/-- **Leaf of kind R (open), the stop of independent identification: an independently registered flavour tag.**
`III-up.md` Appendix D, D5 ("a tagged flavour readout"), Appendix C, the isospin row ("A tagged flavour readout
distinguishing the index from the electric sign"), section III-30 ("Six indices for six external names leave `720`
bijections before a tag is supplied"); `I-fl.md` G4 ("These experiments specify what a registered source and
receiver would have to implement. No primary measurement supplied those ports for a tagged quark or neutrino") and
N1. The missing relationship, in the wave's variables: on an independently tagged whole whose flavour wave is the
finite superposition `(S, A, δ)` on `[0, L]`, the rate `P` that a laboratory instrument reads at the laboratory
clock reading `T` is the onset power of the registered port `f = F₀φ_j` applied at `T` to a fresh copy of the
repeatable preparation, one copy per reading (`I-fl.md` G4: "On a repeatable preparation, apply `f = F₀φ_j` and read
the instantaneous power at onset"; "On a separately prepared copy ..."),
`P(T) = g · ⟨F₀φ_j, u̇(f_F T + τ_off)⟩` with `u̇` the free wave of that copy, with the gain `g`, the flavour clock
registration `dτ_F = f_F dT` of `III-up.md` section III-09 and the epoch offset `τ_off`. (A port held on drives its
mode, and its later power is no longer that of the free wave.) The onset power itself is derived
(`Lemma.port_onset_power`: `F₀ r_j`), and two readings a quarter cycle apart, on two copies, recover both quadratures
and the modal energy of index `j` (`Lemma.port_readout_inverse`), so the occupied index set of the tagged whole is
read without the tag; on UP-N1's
indices the tagged readout would test the predicted share lists of `III-up.md` section III-09
(`Lemma.reference_flavour_energies`; every index carries every energy and every action,
`Lemma.every_index_every_reading`, so only the indexed reading identifies). What is not yet understood: the physical
coupling that makes a laboratory interaction address the internal flavour profiles, and the registration of `g`,
`f_F`, `τ_off` and the selection of tagged wholes; no derivation or apparatus supplies it. Nothing in this step
assumes it. -/
def independent_tag (P : ℝ → ℝ) (g fF τoff F₀ : ℝ) (S : Finset ℕ) (A δ : ℕ → ℝ) (v L : ℝ) (j : ℕ) : Prop :=
  ∀ T : ℝ, P T = g * (1 / L * ∫ ξ in (0:ℝ)..L, (F₀ * profile L j ξ) * waveVel S A δ v L (fF * T + τoff) ξ)

end Leaf

end

end Quarks.Up.Flavour
