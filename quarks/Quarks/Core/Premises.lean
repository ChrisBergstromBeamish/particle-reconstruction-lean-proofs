import Mathlib
import Quarks.Core.Types

/-!
# Quarks.Core.Premises (QS-02B, statement phase): the premise atoms `Quarks.Core.H`

One proposition per individual source atom of the register in `QS-01_plan.md` section 4 ("Premise and
law register used by the cards"), each with its rule-7 label, its register code and its source. An atom is a
statement about explicit arguments, in the form the pilot used for its H leaves (`Pilot.P.ManualLeaves`,
`Pilot.R.Leaves`): it says exactly what the source premise says about the quantities a closure names. No
atom is assumed here; a closure may assume only the atoms that `quarks/reports/claims.json` assigns to its
claim (QS-01_plan.md section 6, roles `Closed` and `ForAll`).

**Labels.** Every physical selection of a Form is UNTRACED (the author's review list); the received
calibrations, apparatus reductions, local special relativity and the inherited energy and momentum laws
are IMPORT; the reported whole charges and the covered baryon-count observations are OBSERVED as
reported. A label written here is the source's own (`III-up.md` section 3 and its law list; for an atom
of another flavour, that appendix's section 3). Where two appendices label one premise differently, the
atom carries the up appendix's label and the other label is recorded in `claims.json` (`label_notes`).

**What a Form atom states.** The Form of each space (its domain, measure, action and boundary) is carried
by the definitions of `Quarks.Core.Types`; an atom states the part of the selection that a closure can
assume about named quantities: a positive length or coefficient, a boundary value, an identification of a
reading. Each docstring says which part.

**Conditions named COND** (II-unification, the Part II handover, the author's held OP-G premises) are
carried by name in `claims.json` and in the docstrings of the targets that use them. They add no
mathematical content, so they are not atoms; the inputs they qualify are atoms (for example `BN_E15`,
`RP_P2`).
-/

namespace Quarks.Core.H

noncomputable section

open Real Quarks.Core.Types

/-! ## EL: the electric space -/

/-- **UNTRACED, code EL.** Electric P1, OPL-0374: the fixed-end interval `K_Q = [0, L]`, `ds² = dξ²`,
`dμ = dξ`, with a supplied clock `τ_Q`. The atom states that the interval has two distinct ends, `0 < L`.
(`I-q.md` section 3; `III-up.md` section 3.) -/
def EL_P1 (L : ℝ) : Prop := 0 < L

/-- **UNTRACED, code EL.** Electric P2, OPL-0375: values in the oriented Euclidean plane, `(Ru)·w = ε(u, w)`.
The atom states that the orientation used by every signed reading is `ε` (not `−ε`). (`I-q.md` section 3.) -/
def EL_P2 (orient : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop := orient = Electric.eps

/-- **UNTRACED, code EL.** Electric P3, OPL-0146: the positive isotropic quadratic action Q-02, with storage
coefficient `α` and internal speed `v`. Its form is carried by the free modal solution `Electric.Xc`; the
atom states its positive coefficients. (`I-q.md` section 3.) -/
def EL_P3 (α v : ℝ) : Prop := 0 < α ∧ 0 < v

/-- **UNTRACED, code EL.** Electric P4, OPL-0147: both end values zero (the isolated branch). The atom states
it for the wave `u(τ, ξ)` at every clock reading. (`I-q.md` section 3.) -/
def EL_P4 (L : ℝ) (u : ℝ → ℝ → ℝ × ℝ) : Prop := ∀ τ, u τ 0 = (0, 0) ∧ u τ L = (0, 0)

/-- **UNTRACED, code EL.** Electric P5, OPL-0148: the measured charge is `q = κ J_Q`, `κ > 0`, with a signed
reference. (`I-q.md` section 3; manuscript section 2.1.) -/
def EL_P5 (q κ J : ℝ) : Prop := 0 < κ ∧ q = κ * J

/-- **UNTRACED, code EL.** Electric P6, OPL-0149: fixed-end states of finite energy with prepared displacement
and velocity. In modal form the energy series `Σ_n ω_n² (a₁² + a₂² + d₁² + d₂²)` converges (the domain of
`Patterns.Analysis.Targets.signed_cosine_readout_finite_energy_goal`). (`I-q.md` section 3.) -/
def EL_P6 (v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) : Prop :=
  Summable (fun n : ℕ => Electric.om v L n ^ 2 * (a₁ n ^ 2 + a₂ n ^ 2 + d₁ n ^ 2 + d₂ n ^ 2))

/-- **UNTRACED, code EL.** CU-P11, OPL-0237/0239: every complete electric wave implements the signed
action-phase return in one `s_*`: a wave that is a complete product (`complete`) with total circulation `J`
has return multiplier `e^{2πiJ/s} = 1`. (`I-q.md` section 3; `III-up.md` sections III-14 and 3.) -/
def CU_P11 (complete : Prop) (J s : ℝ) : Prop := complete → Electric.returnMultiplier J s = 1

/-- **IMPORT, code EL.** CU-P02/P13, OPL-0238/0468: the instrument reductions, the calibration
`s_* = h/(2π)` and the measured increment `e = κ_Q s_*`, an evaluation, named separately from the electric
premises. (`I-q.md` section 3; `III-up.md` section 3.) -/
def CU_P02_P13 (sQ h e κQ : ℝ) : Prop := sQ = h / (2 * π) ∧ e = κQ * sQ

/-! ## CO: the colour loop -/

/-- **UNTRACED, code CO.** CC-P01, OPL-0376: the marked circle `ds² = a²dθ²` of radius `a`, unit-normalized
arclength, real wave with negative return. The atom states `0 < a` and `w(θ + 2π) = −w(θ)`.
(`I-col.md` section 3.) -/
def CC_P01 (a : ℝ) (w : ℝ → ℝ) : Prop := 0 < a ∧ ∀ θ, w (θ + 2 * π) = -w θ

/-- **UNTRACED, code CO.** CC-P02, OPL-0160: the uniform quadratic action `S_C` with `M, ν > 0` on the local
clock. Its form is carried by `Colour.lineE`, `Colour.lineJ`; the atom states its positive coefficients.
(`I-col.md` section 3.) -/
def CC_P02 (M ν : ℝ) : Prop := 0 < M ∧ 0 < ν

/-- **UNTRACED, code CO.** CC-P03, OPL-0161: compare matching copies at registered times by signed isometries,
conjugate pairing and normalized measure. The atom states the conjugate pairing of two colour waves on their
bands, `D(a, b) = M Σ_m ω_m² ā_m b_m` with `ω_m = ν|m|` (`III-antimatter.md` III-AM, the colour row, which
writes `D_C(a, b) = M_C Σ_m ω_m² ā_m b_m`). (`I-col.md` section 3.) -/
def CC_P03 (Dpair : (ℤ → ℂ) → (ℤ → ℂ) → ℂ) (M ν : ℝ) (S : Finset ℤ) : Prop :=
  ∀ a b, Dpair a b = ∑ m ∈ S, ((M * (ν * |Colour.band m|) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (a m) * b m

/-- **UNTRACED, code CO.** CC-P04, OPL-0162: the colour reading of a whole is the directional reading,
`R_C(h) = J_C[s_C(h)]`, with the marked reflection `𝒫_C w(θ) = w(−θ)` as candidate physical reversal
(`III-antimatter.md` III-AM equation (16)). (`I-col.md` section 3.) -/
def CC_P04 (R JC : ℝ) (reversal : (ℝ → ℝ) → ℝ → ℝ) : Prop := R = JC ∧ ∀ w θ, reversal w θ = w (-θ)

/-- **UNTRACED, code CO.** CC-P05, OPL-0163-0164: the trial unit `J_* = Mν/8` and the trial count
`J_C/J_*` (`III-up.md` section III-14, "Transformation of the units"). (`I-col.md` section 3.) -/
def CC_P05 (Jstar M ν : ℝ) : Prop := Jstar = M * ν / 8

/-! ## FL: the flavour interval -/

/-- **UNTRACED, code FL.** Flavour P1, OPL-0377: `K_F = [0, L]`, `ds² = dξ²`, `dμ = dξ/L`, scalar values and a
declared local clock; `L > 0`. (`I-fl.md` section 3.) -/
def FL_P1 (L : ℝ) : Prop := 0 < L

/-- **UNTRACED, code FL.** Flavour P2, OPL-0170: stationarity of the positive-coefficient quadratic wave
action; `v > 0`, `𝓘 > 0`. (`I-fl.md` section 3.) -/
def FL_P2 (I v : ℝ) : Prop := 0 < I ∧ 0 < v

/-- **UNTRACED, code FL.** Flavour P3, OPL-0171: both displacement traces vanish (finite-energy data, free
evolution in isolation). The atom states the boundary values. (`I-fl.md` section 3.) -/
def FL_P3 (L : ℝ) (x : ℝ → ℝ → ℝ) : Prop := ∀ τ, x τ 0 = 0 ∧ x τ L = 0

/-- **UNTRACED, code FL.** Flavour P4, OPL-0172: a nonzero singly occupied sector `n` represents a candidate
physical type. (`I-fl.md` section 3.) -/
def FL_P4 {T : Type} (typeOf : ℕ → Option T) : Prop := ∀ n, 0 < n → (typeOf n).isSome

/-- **UNTRACED, code FL.** Flavour P5, OPL-0173: prepare `E_n/ω_n = J_* > 0` in the matched comparison (the
pure endpoints of the port example in `III-up.md` section III-13). (`I-fl.md` section 3.) -/
def FL_P5 (E ω Jstar : ℝ) : Prop := E / ω = Jstar ∧ 0 < Jstar

/-- **UNTRACED, code FL.** Flavour P6, OPL-0174: a supplied additive drive, `𝓘(ẍ_j + ω_j² x_j) = f_j`.
(`I-fl.md` section 3; `III-top.md` section 3.) -/
def FL_P6 (I : ℝ) (ω : ℕ → ℝ) (x f : ℕ → ℝ → ℝ) : Prop :=
  ∀ j τ, I * (deriv (deriv (x j)) τ + ω j ^ 2 * x j τ) = f j τ

/-- **IMPORT, code FL.** The comparison beat interpretation (the pilot's `P5.H_flavour_beat`, which
`P_REPORT.md` section 5 files under MX-P05, port `Fport`): a published neutral-meson rate is the beat `d Ω_F`
of two modes at gap `d` (manuscript section 2.3). `I-fl.md` section 3 uses the IDs MX-P05 and MX-P06 for the
moving-store premises of MX; the atom is the pilot's, under its own name. -/
def FL_beat (rate d Ω : ℝ) : Prop := rate = d * Ω

/-- **UNTRACED, code FL.** The carried-clock branch (the pilot's `P5.H_flavour_clock`, filed in `P_REPORT.md`
section 5 under MX-P06, `Fcarry`): the beat rate read on the clock of the body that carries the flavour store
equals the flavour-clock rate. -/
def FL_carried_clock (ωbody ωF : ℝ) : Prop := ωbody = ωF

/-! ## SP: the spin space -/

/-- **UNTRACED, code SP.** Spin A1, OPL-0373/0378: `K_sp = SU(2)`, the unit round metric and the normalized
Haar measure. The atom states the unit radius; the round geometry and its measure are carried by
`Quarks.Core.Types.Spin` (the spectrum `ω_ℓ = Ω √(ℓ(ℓ + 2))` is mathematics on A1 and A3, the definition
`Spin.freq`, and no atom asserts it). (`I-sp.md` section 3; manuscript section 2.4.) -/
def SP_A1 (radius : ℝ) : Prop := radius = 1

/-- **UNTRACED, code SP.** Spin A2, OPL-0379: right return `e^{−iξ}` for the occupied branch, the winding
`k = 1`. (`I-sp.md` section 3.) -/
def SP_A2 (k : ℤ) : Prop := k = 1

/-- **UNTRACED, code SP.** Spin A3, OPL-0178: the stated short-range energy, its exact continuum limit and
quadratic proper-time storage with `I, Ω > 0`. The atom states the positive coefficients. (`I-sp.md`
section 3.) -/
def SP_A3 (I Ω : ℝ) : Prop := 0 < I ∧ 0 < Ω

/-- **UNTRACED, code SP.** Spin M1, OPL-0177: a laboratory turn acts by `T_gΦ(U) = Φ(g⁻¹U)` on the registered
rest axes; on the lowest doublet a turn by `θ` about the registered axis acts as `Spin.turn θ`.
(`I-sp.md` section 3.) -/
def SP_M1 (turnPhys : ℝ → Spin.Doublet → Spin.Doublet) : Prop := ∀ θ b, turnPhys θ b = Spin.turn θ b

/-- **UNTRACED, code SP.** C-LIFT, OPL-0031: a complete packet has a global phase comparison with curvature
`𝖦_Q/s_*`, `s_* > 0`: a complete packet (`complete`) has positive action `Q` and phase return
`e^{2πiQ/s} = 1`. (`I-sp.md` section 3; GT.) -/
def C_LIFT (complete : Prop) (Q s : ℝ) : Prop :=
  complete → 0 < Q ∧ Complex.exp (2 * π * Complex.I * ((Q / s : ℝ) : ℂ)) = 1

/-- **UNTRACED, code SP.** C-DOMAIN, OPL-0032: apply C-LIFT to every admitted complete finite family and its
projective lines, with one `s` for the family. (`I-sp.md` section 3; GT.) -/
def C_DOMAIN {ι : Type} (complete : ι → Prop) (Q : ι → ℝ) (s : ℝ) : Prop :=
  ∀ i, complete i → 0 < Q i ∧ Complex.exp (2 * π * Complex.I * ((Q i / s : ℝ) : ℂ)) = 1

/-- **IMPORT, code SP.** CAL, OPL-0405/0382: the spin action unit as received, `s_S = ħ` in SI (numerical
calibration in laboratory units). (`I-sp.md` section 3.) -/
def SP_CAL (sS hbar : ℝ) : Prop := sS = hbar

/-! ## IN: the inertia circle and the centre -/

/-- **UNTRACED, code IN.** IP1, OPL-0380: `K_I = S¹`, `ds² = a²dθ²`, `dμ = dθ/(2π)`, a real wave; `a > 0`.
(`I-in.md` section 3.) -/
def IP1 (a : ℝ) : Prop := 0 < a

/-- **UNTRACED, code IN.** IP2, OPL-0194: positive quadratic coefficients and `δS_* = 0`; `κ, v > 0`.
(`I-in.md` section 3.) -/
def IP2 (κ v : ℝ) : Prop := 0 < κ ∧ 0 < v

/-- **IMPORT, code IN.** The IP3 clock, OPL-0195, from local special relativity: `dτ = k dt`,
`k² = 1 − |V|²/C²` on a flat timelike centre. (`I-in.md` section 3.) -/
def IP3_clock (k V C : ℝ) : Prop := 0 < C ∧ |V| < C ∧ k = Inertia.clockRate V C

/-- **UNTRACED, code IN.** The IP3 coupling, OPL-0195: the physical selection `L = kL_*(u, u_t/k)` on one
whole circle, with all centre dependence in `k`: at fixed wave data the centre Lagrangian is
`k L₀(ẏ/k)`. (`I-in.md` section 3.) -/
def IP3_coupling (L₀ Lc : ℝ → ℝ) (ydot : ℝ) : Prop := ∀ k, 0 < k → Lc k = Inertia.ownClockAction L₀ ydot k

/-- **UNTRACED, code IN.** IP4, OPL-0196: the physical domain `∫u dμ = ∫π dμ = 0` (finite energy, selected
harmonic for the worked wave). (`I-in.md` section 3.) -/
def IP4 (u p : ℝ → ℝ) : Prop := (∫ θ in (0:ℝ)..(2 * π), u θ) = 0 ∧ (∫ θ in (0:ℝ)..(2 * π), p θ) = 0

/-- **UNTRACED, code IN.** WM ownership: the rest energy a centre measurement reads at fixed velocity is the
sum of the carried stores, each once, with ownership indicators `χ_a ∈ {0, 1}` (`III-up.md` sections
III-09 and III-10). -/
def WM_ownership {ι : Type} [Fintype ι] (E₀ : ℝ) (χ e : ι → ℝ) : Prop :=
  (∀ i, χ i = 0 ∨ χ i = 1) ∧ E₀ = ∑ i, χ i * e i

/-- **IMPORT, code IN.** WM MS-P3, the local boost `H = γD` of RP premise 2 (local special relativity at one
place) (manuscript section 3.3). -/
def MS_P3 (H D V C : ℝ) : Prop := H = D / Inertia.clockRate V C

/-- **IMPORT, code IN** (held by the author; used where named for a moving whole, each step conditional on
it by name). RP premise 2, OPL-0009/0010, local special relativity at one place: a moving store of rest
energy `D` and speed `V` has energy `H = D/k` and momentum `P = D V/(C² k)` (`III-up.md` sections III-09,
III-13 and 3). OP-G2 is not yet written. -/
def RP_P2 (H P D V C : ℝ) : Prop :=
  0 < C ∧ |V| < C ∧ H = D / Inertia.clockRate V C ∧ P = D * V / (C ^ 2 * Inertia.clockRate V C)

/-- **UNTRACED, code IN.** OPL-0190, the own-clock centre variation of every carried store: each carried store
`i` contributes `−k e_i` to the centre action at clock rate `k` (`III-down.md` DN-P25; `III-top.md`
section 3). -/
def OPL_0190 {ι : Type} [Fintype ι] (Lc : ℝ → ℝ) (carried e : ι → ℝ) : Prop :=
  ∀ k, 0 < k → Lc k = ∑ i, carried i * Inertia.Port.ownClockTerm k (e i)

/-! ## GC: the gravitational-coupling receiver -/

/-- **IMPORT, code GC.** GP1's metric-clock interpretation: the clock rate of a frame at `X` is the supplied
profile `N`. (The specific profile `N = cosh(kx)` is UNTRACED and is a preparation.) (`I-gc.md`
section 3.) -/
def GP1_interpretation (f N : ℝ → ℝ) : Prop := f = N

/-- **UNTRACED, code GC.** GP2: the periodic geometry with directional comparison and susceptibility,
`f = 1 + λ 𝒯_ee > 0`. (`I-gc.md` section 3; manuscript section 2.6.) -/
def GP2 (lam Tee : ℝ) : Prop := 0 < 1 + lam * Tee

/-- **UNTRACED, code GC.** GP3: the stationary quadratic action with fixed total storage; `κ, ν > 0`. Its form
is carried by `GravCoupling.receiverEnergy`. (`I-gc.md` section 3.) -/
def GP3 (κ ν : ℝ) : Prop := 0 < κ ∧ 0 < ν

/-- **UNTRACED, code GC.** GP4: return, zero means and prescribed drive; the atom states the zero means of the
receiver wave and its momentum. (`I-gc.md` section 3.) -/
def GP4 (u p : ℝ → ℝ) : Prop := (∫ θ in (0:ℝ)..(2 * π), u θ) = 0 ∧ (∫ θ in (0:ℝ)..(2 * π), p θ) = 0

/-- **UNTRACED, code GC.** GP5: rotor dynamics with a fixed source axis and positional support: over the stroke
the source tide and the receiver's position stay fixed while the actuator prescribes the axis. (The work
balance is DERIVED on GP2, GP3 and GP5, `Quarks.Up.Targets.GravCoupling.actuator_work_goal`.) (`I-gc.md`
section 3.) -/
def GP5 (Tsrc : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (X : ℝ → Fin 3 → ℝ) : Prop :=
  (∀ s, Tsrc s = Tsrc 0) ∧ ∀ s, X s = X 0

/-- **UNTRACED, code GC.** GP6: the stroke preparation in its own units, `n = ν = κ = 1`, `z(0) = 1`,
`z'(0) = 0`, `f(s) = 5/4 + s/2` on `0 ≤ s ≤ 1` (`III-up.md` section III-10). -/
def GP6 (f : ℝ → ℝ) (z₀ p₀ : ℝ) : Prop := (∀ s, f s = GravCoupling.strokeCoeff s) ∧ z₀ = 1 ∧ p₀ = 0

/-- **IMPORT, code GC** (held by the author; OP-G3 not yet written). RP premise 3, the gravitational
work-clock relation: the energy in the reference frame `A` is the held energy times the clock rate,
`H_A = f H_held` (`OP-02.md` section 3, OPL-0011). -/
def RP_P3 (HA Hheld f : ℝ) : Prop := HA = f * Hheld

/-- **IMPORT, code GC** (held by the author; OP-G5 not yet written). RP premise 5, the held clock and ruler
conversion: `dτ = f dt`, `dℓ = dr/f` (`OP-02.md` section 3, OPL-0011). -/
def RP_P5 (dτ dt dℓ dr f : ℝ) : Prop := dτ = f * dt ∧ dℓ = dr / f

/-- **UNTRACED, code GC.** OPL-0265: the gravitational-coupling receiver is carried by the moving whole, on
its centre clock (`III-top.md` section 3). -/
def OPL_0265 (receiverClock centreClock : ℝ → ℝ) : Prop := receiverClock = centreClock

/-! ## EC: the charge-coupling receiver -/

/-- **UNTRACED, code EC.** EQP1, OPL-0138: one clock and energy/charge comparison for the two prepared waves.
(`I-ec.md` section 3.) -/
def EQP1 (clockQ clockE : ℝ → ℝ) : Prop := clockQ = clockE

/-- **UNTRACED, code EC.** EQP2, OPL-0139: the circle with normalized measure, real mean-zero Cauchy data and
positive `R_E, c_E, κ_E`. (`I-ec.md` section 3.) -/
def EQP2 (R c κ : ℝ) : Prop := 0 < R ∧ 0 < c ∧ 0 < κ

/-- **UNTRACED, code EC.** EQP3, OPL-0140: the registered profiles and the readout
`r = (cos ηz, sin ηz)`. (`I-ec.md` section 3.) -/
def EQP3 (r : ℝ × ℝ) (η z : ℝ) : Prop := r = (cos (η * z), sin (η * z))

/-- **UNTRACED, code EC.** EQP4, OPL-0141: `U = g q_Q q_s λ C sin(ηz) = Ω J_Q`, with `Ω` uniform on the
interval. (`I-ec.md` section 3.) -/
def EQP4 (U g qQ qs lam C η z : ℝ) : Prop := U = g * qQ * qs * lam * C * sin (η * z)

/-- **UNTRACED, code EC.** EQP5, OPL-0142: fixed `q_s`, imposed `λ(t)`, an external controller and fixed
clamps. (`I-ec.md` section 3.) -/
def EQP5 (qs lam lamImposed : ℝ → ℝ) : Prop := (∀ t, qs t = qs 0) ∧ lam = lamImposed

/-- **UNTRACED, code EC.** EQP6, OPL-0143: the model-unit preparation, `η = ω = κ_E = 1` and
`g q_Q q_s C = √3/8` at `J_Q = s_*` (`III-up.md` section III-11). (`I-ec.md` section 3.) -/
def EQP6 (η ω κE B : ℝ) : Prop := η = 1 ∧ ω = 1 ∧ κE = 1 ∧ B = √3 / 8

/-- **IMPORT, code EC.** Classical canonical evolution as a physical prescription for the chosen action
(Hamilton's equations from `∂H/∂p` and `∂H/∂z`). (`I-ec.md` section 3; `III-charm.md` section 3.) -/
def EC_canonical (dHdp dHdz : ℝ → ℝ → ℝ → ℝ) (z p : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt z (dHdp t (z t) (p t)) t ∧ HasDerivAt p (-dHdz t (z t) (p t)) t

/-! ## TAB: the classified table and the counted observations -/

/-- **OBSERVED as reported, code TAB.** BNC-E01, the reported whole charges of the 41 roster wholes: the charge
reading `Q = q/e` of each tagged whole is the reported value (`III-hadrons.md`, "Frozen roster"). -/
def BNC_E01_charges (Qread : Common.Whole → ℤ) (Qrep : Common.Whole → ℤ) : Prop := Qread = Qrep

/-- **IMPORT, code TAB.** BNC-E01's classifications `2I₃, B, S, C, B'` of the 41 roster wholes, with their
qualifications (`III-hadrons.md`, "Frozen roster"). -/
def BNC_E01_class (cls rep : Common.Whole → ℤ × ℤ × ℤ × ℤ × ℤ) : Prop := cls = rep

/-- **IMPORT, comparison only, code TAB.** BN-E15's additive dictionary, OPL-0583/0584: an up-type component
reads `(Q, B) = (2/3, 1/3)`, a down-type component `(−1/3, 1/3)`, their reversals the opposite readings
(`III-up.md` sections III-14 and III-21). A calculation on the dictionary names it as input. -/
def BN_E15 (qu bu qd bd : ℚ) : Prop := qu = 2 / 3 ∧ bu = 1 / 3 ∧ qd = -1 / 3 ∧ bd = 1 / 3

/-- **OBSERVED, code TAB.** BN-P05 with L2, the author's approved baryon anchor (`msg_667`): no observed reaction
or decay has changed total `B`; on a covered event the counts in and out are equal. -/
def BN_P05 (covered : Prop) (Bin Bout : ℤ) : Prop := covered → Bin = Bout

/-- **UNTRACED, code TAB.** OPL-0102, the extension of BN-P05 to every admitted complete outcome. -/
def OPL_0102 (admitted : Prop) (Bin Bout : ℤ) : Prop := admitted → Bin = Bout

/-- **UNTRACED, code TAB.** OPL-0100: signed whole tagging, `e = q_p > 0`, and addition of the signed tags over
disjoint participants (`III-strange.md`, `III-bottom.md`, `III-top.md` section 3). -/
def OPL_0100 {ι : Type} (tag : ι → ℤ) (parts : Finset ι) (total : ℤ) : Prop := total = ∑ i ∈ parts, tag i

/-- **UNTRACED, code TAB.** OPL-0104: the extension of the covered electric balances to every supported
branch (`III-strange.md` section 3). -/
def OPL_0104 (supported : Prop) (Qin Qout : ℤ) : Prop := supported → Qin = Qout

/-- **UNTRACED, code TAB.** OPL-0105: the extension of the channel-specific flavour balances to every supported
branch of that channel (`III-strange.md` section 3). -/
def OPL_0105 (supportedChannel : Prop) (Hin Hout : ℤ) : Prop := supportedChannel → Hin = Hout

/-- **IMPORT, code TAB.** Charge balance on every physical event, OPL-0240, the inherited law, used only as a
branch test (`III-up.md` section 3, law list). -/
def OPL_0240 (event : Prop) (Qin Qout : ℤ) : Prop := event → Qin = Qout

/-- **IMPORT (evaluations), code TAB.** The measured rest-energy ordering: every whole with `B ≠ 0` in the
classified table has rest energy at least `E_p` (`III-up.md` section III-17; eligibility traced through
the rest-energy-ratio row of section III-21). -/
def TAB_ordering {ι : Type} (B : ι → ℤ) (E : ι → ℝ) (Ep : ℝ) : Prop := ∀ i, B i ≠ 0 → Ep ≤ E i

/-! ## UP: the up preparation's new premises -/

/-- **UNTRACED, code UP.** UP-N1, the label pairing (`III-up.md` section 5, A1): electric mode `n` is paired
with colour band `m = n − 1/2` (band index `n − 1`); the up-labelled shares with flavour index `n_u = 1`,
the down-labelled one with `n_d = 2`; a quark line is a positive line of trial count `1/3` and an antiquark
line its reflection, of trial count `−1/3`. -/
def UP_N1 (bandOf : ℕ → ℤ) (indexOf : Bool → ℕ) (quarkTrial antiquarkTrial : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → bandOf n = (n : ℤ) - 1) ∧ indexOf true = 1 ∧ indexOf false = 2 ∧ quarkTrial = 1 / 3 ∧
    antiquarkTrial = -quarkTrial

/-- **UNTRACED, code UP.** UP-N2, the proton's spin store as a CE packet (`III-up.md` section 5, A2): the spin
store of a tagged proton is an elementary packet of the `k = 1` doublet (`isPacket`) with `Q_s = s_*`. -/
def UP_N2 (isPacket : Prop) (Qs s : ℝ) : Prop := isPacket ∧ Qs = s

/-! ## REV: the reversal premises of AS -/

/-- **IMPORT, code REV.** AS-P02: BNC-P01/P03 and BNC-E01 give `Q = q/e`, `e = q_p > 0`. -/
def AS_P02 (Q q e qp : ℝ) : Prop := e = qp ∧ 0 < qp ∧ Q = q / e

/-- **UNTRACED, code REV.** AS-P03: electric P1-P6 as AS uses them, an oriented two-component wave on a
fixed-end interval with isotropic quadratic dynamics and `q = κJ`, `κ > 0`. -/
def AS_P03 (L α v κ q J : ℝ) : Prop := 0 < L ∧ 0 < α ∧ 0 < v ∧ 0 < κ ∧ q = κ * J

/-- **UNTRACED, code REV.** AS-P04: colour CC-P01-P04 as AS uses them, a real wave with sign return on a marked
circle, whose two directional energies give a candidate colour reading. -/
def AS_P04 (M ν : ℝ) (w : ℝ → ℝ) : Prop := 0 < M ∧ 0 < ν ∧ ∀ θ, w (θ + 2 * π) = -w θ

/-- **UNTRACED, code REV.** AS-P05: flavour P1-P4 and P6 as AS uses them, a real fixed-end interval with
occupied-mode type. -/
def AS_P05 (L I v : ℝ) : Prop := 0 < L ∧ 0 < I ∧ 0 < v

/-- **UNTRACED, code REV.** AS-P06: spin M1 and A1-A4 as AS uses them, the solved lowest positive-action doublet
with `k = 1`. -/
def AS_P06 (k : ℤ) (Ω : ℝ) : Prop := k = 1 ∧ 0 < Ω

/-- **UNTRACED, code REV.** AS-P07: inertia IP1-IP4 as AS uses them, a periodic real wave with positive
quadratic energy and the proper-time coupling to its centre. -/
def AS_P07 (a κ v : ℝ) : Prop := 0 < a ∧ 0 < κ ∧ 0 < v

/-- **UNTRACED, code REV.** AS-P08: gravitational coupling GP2-GP4 as AS uses them, a periodic real wave
responding to a supplied tide through a uniform internal metric coefficient. -/
def AS_P08 (lam Tee κ ν : ℝ) : Prop := 0 < 1 + lam * Tee ∧ 0 < κ ∧ 0 < ν

/-- **UNTRACED, code REV.** AS-P09: charge coupling EQP1-EQP5 as AS uses them, a receiver coupled to the
canonical total electric circulation, `U = Ω J_Q`. -/
def AS_P09 (U Ω J : ℝ) : Prop := U = Ω * J

/-- **UNTRACED, code REV.** AS-P11, its modal assignment: equation (1) represents the classified readings by
five designated charge-mode circulations, `J_n = J_* r_n` for `1 ≤ n ≤ 5`, with zero net higher
circulation (`U-III.md`; AS section 11). -/
def AS_P11_modes (J : ℕ → ℝ) (Jstar : ℝ) (r : Fin 5 → ℤ) : Prop :=
  (∀ i : Fin 5, J ((i : ℕ) + 1) = Jstar * r i) ∧ HasSum (fun n => J (n + 6)) 0

/-- **UNTRACED, code REV.** AS-P11, its antiparticle identification: the physical antiparticle of a tagged whole
is its reflected wave, `X̄_n = D X_n` for every mode (`III-up.md` section III-32; AS section 11). -/
def AS_P11_partner (X Xbar : ℕ → ℝ × ℝ) : Prop := ∀ n, Xbar n = Electric.reflect (X n)

/-! ## EV: the events -/

/-- **UNTRACED, code EV** (the agreed claim I03-TIME at its end state, with OPL-0005 an UNTRACED selection).
The complete correlated configuration is updated at one common time `T_*`: every changing part `i`
changes at `T_*` (`I-03.md`, I03-TIME; `III-up.md` section III-15). -/
def I03_TIME {ι : Type} (T : ι → ℝ) (Tstar : ℝ) : Prop := ∀ i, T i = Tstar

/-- **UNTRACED, code EV** (the agreed claim I03-SPACE at its end state, with OPL-0007 an UNTRACED selection).
Seven separately typed maps carry one shared permitted outcome: the label read on every internal space is
the same (`I-03.md`, I03-SPACE; `III-up.md` section III-15). -/
def I03_MAPS {Λ : Type} (label : Fin 7 → Λ) : Prop := ∀ a b, label a = label b

/-- **UNTRACED, code EV** (OPL-0007's clause, with OPL-0005: identity on genuinely unaffected inputs). A typed
map whose input is not affected by the event is the identity on that space (`I-sp.md` section 3, row
OPL-0005/0007; `OP-02.md` section 3, "C-TIME, separate maps, identity on unaffected spaces and complete joint
support"; `III-up.md` section III-15, "identity, as uncoupled spectators"). -/
def I03_identity {X : Type} (map : X → X) (affected : Prop) : Prop := ¬affected → map = id

/-- **UNTRACED, code EV.** COL-P08-P16, the CE worked preparation: the analyser's overlap action accumulates at
`W = Γ(9Q_s/2 + n·S)`, and the branch shares are `p_± = 1/2 ± n·S/Q_s` (`III-up.md` section III-15). -/
def CE_worked (W Γ Qs nS pPlus pMinus : ℝ) : Prop :=
  W = Γ * (9 / 2 * Qs + nS) ∧ pPlus = 1 / 2 + nS / Qs ∧ pMinus = 1 / 2 - nS / Qs

/-- **IMPORT, code EV.** OPL-0003, RP section 2: the complete closed energy is conserved in one observer's units
(OP-02's derived domains preserved). -/
def OPL_0003 (closed : Prop) (Ein Eout : ℝ) : Prop := closed → Ein = Eout

/-- **IMPORT, code EV.** OPL-0004, RP section 2: the summed linear momentum of a closed system is conserved. -/
def OPL_0004 (closed : Prop) (Pin Pout : Fin 3 → ℝ) : Prop := closed → Pin = Pout

/-- **UNTRACED, code EV.** DY T3: a constant conditional opportunity rate `r` and a constant split share `p` per
opportunity on the parent's clock, so that `S(u + du) − S(u) = −S(u) r p du + o(du)` (`III-up.md`
section III-20). -/
def DY_T3 (S : ℝ → ℝ) (r p : ℝ) : Prop :=
  0 ≤ r ∧ 0 ≤ p ∧ p ≤ 1 ∧ S 0 = 1 ∧ ∀ u, HasDerivAt S (-(r * p) * S u) u

/-- **UNTRACED, code EV.** DY's opportunity and channel measures for a surviving parent on its own clock, with
an opportunity rate `r(u)` and a split share `p(u)` (`III-strange.md`, `III-charm.md`, `III-top.md`
section 3). -/
def DY_measures (S r p : ℝ → ℝ) : Prop :=
  S 0 = 1 ∧ ∀ u, 0 ≤ r u ∧ 0 ≤ p u ∧ p u ≤ 1 ∧ HasDerivAt S (-(r u * p u) * S u) u

/-! ## HIST: the historical reductions (`P_REPORT.md` sections 1, 5 and 7) -/

/-- **IMPORT, code HIST.** Stokes drag with the slip correction, the oil-drop reduction of Millikan 1913:
`q = b d/E (1/t_g + 1/t_F)` (`P_REPORT.md` section 5, `P5.H_oil_reduction`). -/
def HIST_oil (q b d E tg tF : ℝ) : Prop := q = b * d / E * (1 / tg + 1 / tF)

/-- **UNTRACED, code HIST.** The primitive-step identification: the oil-drop step is the primitive charge,
`Δ = κ_Q s_Q` (`P_REPORT.md` section 5, `P5.H_primitive_step`; CU-P01/P12). -/
def HIST_step (Δ κQ sQ : ℝ) : Prop := Δ = κQ * sQ

/-- **IMPORT, code HIST.** The stopping-potential work relation of Millikan 1916, `dV/dν = 2π/κ_Q`
(`P_REPORT.md` section 5, `P5.H_photoelectric`; CU-P02/P13). -/
def HIST_photo (S κQ : ℝ) : Prop := S = 2 * π / κQ

/-- **IMPORT, code HIST.** The inverse-square torsion reduction of Cavendish 1798, `K_tor Δθ = G ΔS`
(OPL-0286; `P_REPORT.md` section 5, `P5.H_torsion_law`). Its connection to the overlaps is OP-G1, held. -/
def HIST_torsion (K dθ G dS : ℝ) : Prop := K * dθ = G * dS

/-! ## ROW: atoms of one flavour's own section 3 -/

/-- **UNTRACED, code ROW, flavour Down.** H-ADD, DN-P17: two-type additive shares one unit apart: `q_u = q_d + 1`,
and a whole of `N` shares with `k` lower-type shares has charge `(N − k) q_u + k q_d` (`III-down.md`
section 3; manuscript section 2.1). -/
def H_ADD (N : ℕ) (qu qd : ℝ) (Q : ℕ → ℝ) : Prop :=
  qu = qd + 1 ∧ ∀ k : ℕ, k ≤ N → Q k = ((N : ℝ) - k) * qu + k * qd

/-- **UNTRACED, code ROW, flavour Down.** Family exhaustiveness: the four `Δ` states exhaust the family, one per
number `k = 0, …, N` of lower-type shares (`III-down.md` section III-21 and Appendix A-P17). -/
def DN_exhaust (N members : ℕ) : Prop := members = N + 1

/-- **UNTRACED, code ROW, flavour Down.** DN-P20: the neutron's spin packet is CE's elementary input (`isPacket`)
with `Q_s = s_*` (`III-down.md` section 3; labelled "Preparation" there). -/
def DN_P20 (isPacket : Prop) (Qs s : ℝ) : Prop := isPacket ∧ Qs = s

/-- **UNTRACED, code ROW, flavour Down.** LT-J, the total angular-momentum balance of DY section 11 as a universal
law: on an event the vector totals in and out are equal (`III-down.md` section 3, law list). -/
def LT_J (event : Prop) (Lin Lout : Fin 3 → ℝ) : Prop := event → Lin = Lout

/-- **UNTRACED, code ROW, flavour Strange.** The strange reversal branch uses `𝒫_F : ξ ↦ L_F − ξ` on the flavour
interval, which multiplies the modal coordinate `z_n` by `(−1)^{n+1}` (`III-antimatter.md` III-AM, the
Flavour row and the sentence after (16)). -/
def STR_reversal (flavourMap : ℕ → ℂ → ℂ) : Prop := ∀ n z, flavourMap n z = (-1 : ℂ) ^ (n + 1) * z

/-- **UNTRACED, code ROW, flavour Charm.** The charm reversal branch uses the colour factor `−𝒫_C` and the
flavour factor `𝒫_F` (`III-antimatter.md` III-AM, the sentence after (16)). -/
def CH_reversal (colourMap : (ℝ → ℝ) → ℝ → ℝ) (flavourMap : ℕ → ℂ → ℂ) : Prop :=
  (∀ w θ, colourMap w θ = -w (-θ)) ∧ ∀ n z, flavourMap n z = (-1 : ℂ) ^ (n + 1) * z

end

end Quarks.Core.H
