import Mathlib

/-!
# Quarks.Core.Types (QS-02B, statement phase)

The separate state types and readings of the seven internal spaces, one namespace per space, and the
common names that belong to no space. Each space owns its wave, measure, clock, units and action
(`QS-01_plan.md` section 6, "Physical boundary"; the author's decoupling instruction, `msg_660`,
OPL-0021, HINT). No definition here uses a second space's types; a reading passes from one space to
another only through a registered port (`Electric.Port` to the charge-coupling receiver, `Inertia.Port`
to the gravitational-coupling release; contract `ports`).

Every definition is mathematics: the Form's waves and readings as the source writes them. The physical
selections that make a Form the physical wave of a whole (electric P1-P6, CC-P01-P05, flavour P1-P6,
spin A1-A3 and M1, IP1-IP4, GP2-GP6, EQP1-EQP6) are premise atoms in `Quarks.Core.H`, each with its
rule-7 label; nothing here assumes them.

Where a definition repeats a certified upstream definition, it repeats it body for body, so that a
later unit can identify the two by `rfl`: the electric modal formulas follow
`Patterns.Analysis.Spectra` (`om`, `Xc`, `Vc`, `wave`, `waveDot`, `weightedCirculation`,
`periodAverage`, `modalJ`) and `Patterns.Analysis.Electric.eps`.

Sources: `III-up.md` sections III-01, III-09 to III-14, III-22 and III-29; `III-patterns_manuscript.md`
sections 2.1 to 2.7.
-/

namespace Quarks.Core.Types

noncomputable section

open Real

namespace Common

/-- The real numerals that the definitions of this module write (a technical device, no physics). Lean
proves each numeral's `Nat.AtLeastTwo` side condition once per module and reuses that proof in every later
definition; defining the numerals here first makes those shared proofs belong to the common names, so that
no space's definition reaches another space's namespace through them (the guard's G8). -/
def numerals : List ℝ := [2, 3, 4, 5, 6, 8, 9, 24]

end Common

/-! ## Electric charge: the fixed-end interval `K_Q = [0, L]` with values in an oriented plane -/

namespace Electric

/-- The orientation form of the value plane, `ε(x, y) = x₁y₂ − x₂y₁` (electric P2; `I-q`, OPL-0375). -/
def eps (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- The squared Euclidean norm of a value-plane vector. -/
def nsq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- The active value-plane reflection `D(x₁, x₂) = (x₁, −x₂)` (`III-up.md` section III-22, AS section 10;
`III-antimatter.md` III-AM equation (15) at `θ = 0`). -/
def reflect (x : ℝ × ℝ) : ℝ × ℝ := (x.1, -x.2)

/-- `ω_n = nπv/L`, the angular frequency of the `n`-th fixed-end mode. -/
noncomputable def om (v L : ℝ) (n : ℕ) : ℝ := n * π * v / L

/-- One component of the modal coordinate in free evolution, `X_n(τ) = a_n cos ω_nτ + d_n sin ω_nτ`. -/
noncomputable def Xc (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  a n * cos (om v L n * τ) + d n * sin (om v L n * τ)

/-- Its time derivative. -/
noncomputable def Vc (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  om v L n * (-(a n) * sin (om v L n * τ) + d n * cos (om v L n * τ))

/-- One component of the wave `u(τ, ξ) = Σ_{n∈S} f_n(ξ) X_n(τ)`, `f_n = sin(nπξ/L)`. -/
noncomputable def wave (S : Finset ℕ) (a d : ℕ → ℝ) (v L : ℝ) (τ ξ : ℝ) : ℝ :=
  ∑ n ∈ S, sin (n * π / L * ξ) * Xc a d v L n τ

/-- The same component of `u̇`. -/
noncomputable def waveDot (S : Finset ℕ) (a d : ℕ → ℝ) (v L : ℝ) (τ ξ : ℝ) : ℝ :=
  ∑ n ∈ S, sin (n * π / L * ξ) * Vc a d v L n τ

/-- The cosine-moment reading `J[w_k](τ) = α ∫₀ᴸ cos(2kπξ/L) ε(u, u̇) dξ` of the circulation density
(`III-up.md` section III-09, "The Fourier transform of the whole on the electric interval"). -/
noncomputable def weightedCirculation (S : Finset ℕ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (α v L : ℝ) (k : ℕ)
    (τ : ℝ) : ℝ :=
  α * ∫ ξ in (0:ℝ)..L, cos (2 * k * π * ξ / L) *
    (wave S a₁ d₁ v L τ ξ * waveDot S a₂ d₂ v L τ ξ - wave S a₂ d₂ v L τ ξ * waveDot S a₁ d₁ v L τ ξ)

/-- The average over one full fundamental period `T₁ = 2π/ω₁`. -/
noncomputable def periodAverage (v L : ℝ) (F : ℝ → ℝ) : ℝ :=
  om v L 1 / (2 * π) * ∫ τ in (0:ℝ)..(2 * π / om v L 1), F τ

/-- The modal circulation `J_n = μ ε(X_n, Ẋ_n)`, `μ = αL/2`, at the clock reading `0`. -/
noncomputable def modalJ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (α v L : ℝ) (n : ℕ) : ℝ :=
  α * L / 2 * (Xc a₁ d₁ v L n 0 * Vc a₂ d₂ v L n 0 - Xc a₂ d₂ v L n 0 * Vc a₁ d₁ v L n 0)

/-- The circulation density `ρ_J(ξ, τ) = α ε(u, u̇)` of a finite superposition. -/
noncomputable def density (S : Finset ℕ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (α v L : ℝ) (ξ τ : ℝ) : ℝ :=
  α * (wave S a₁ d₁ v L τ ξ * waveDot S a₂ d₂ v L τ ξ - wave S a₂ d₂ v L τ ξ * waveDot S a₁ d₁ v L τ ξ)

/-- The circulation of one mode from its value-plane coordinate and velocity, `J = μ ε(X, Ẋ)`. -/
def modeJ (μ : ℝ) (X V : ℝ × ℝ) : ℝ := μ * eps X V

/-- The energy of one mode, `E = (μ/2)(|Ẋ|² + ω²|X|²)`. -/
def modeE (μ ω : ℝ) (X V : ℝ × ℝ) : ℝ := μ / 2 * (nsq V + ω ^ 2 * nsq X)

/-- The sense of a circular component carrying circulation `J`: `+1` for `J ≥ 0`, `−1` otherwise
(the program of `III-up.md` section III-18, `circ`). -/
noncomputable def sense (J : ℝ) : ℝ := if 0 ≤ J then 1 else -1

/-- A circular component in mode `n` carrying circulation `J`, in the model units of `III-up.md`
section III-18 (`L = π`, `v = μ = s_* = 1`, `ω_n = n`): radius `√(|J|/n)`, sense `sense J`, phase `φ`.
Its value-plane coordinate at the clock reading `τ`. -/
noncomputable def circX (n : ℕ) (J φ τ : ℝ) : ℝ × ℝ :=
  (√(|J| / n) * cos (n * τ + φ), sense J * √(|J| / n) * sin (n * τ + φ))

/-- The velocity of `circX`. -/
noncomputable def circV (n : ℕ) (J φ τ : ℝ) : ℝ × ℝ :=
  (-(√(|J| / n) * n * sin (n * τ + φ)), sense J * √(|J| / n) * n * cos (n * τ + φ))

/-- A linearly polarized component in mode `n` with ordinary action `I` along the value-plane angle `ax`,
in the same model units (radius `√(2I/n)`). -/
noncomputable def lineX (n : ℕ) (I φ ax τ : ℝ) : ℝ × ℝ :=
  (√(2 * I / n) * cos (n * τ + φ) * cos ax, √(2 * I / n) * cos (n * τ + φ) * sin ax)

/-- The velocity of `lineX`. -/
noncomputable def lineV (n : ℕ) (I φ ax τ : ℝ) : ℝ × ℝ :=
  (-(√(2 * I / n) * n * sin (n * τ + φ)) * cos ax, -(√(2 * I / n) * n * sin (n * τ + φ)) * sin ax)

/-- The sum of two value-plane vectors (the superposition of two components in one mode). -/
def vadd (x y : ℝ × ℝ) : ℝ × ℝ := (x.1 + y.1, x.2 + y.2)

/-- The return multiplier `e^{2πiJ/s}` of a whole turn of a wave with total circulation `J` against the
action `s` (`III-up.md` section III-14; manuscript section 2.1, equation (2)). -/
noncomputable def returnMultiplier (J s : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * ((J / s : ℝ) : ℂ))

/-- The sine-mode quadrature data of a circular component in mode `n` (sense `σ`, radius `r`, phase `φ`)
for the two value-plane components, in the form of `Xc`: `X₁ = r cos(ωτ + φ)`, `X₂ = σ r sin(ωτ + φ)`.
Returns `(a₁, a₂, d₁, d₂)` at that mode. -/
noncomputable def circData (σ r φ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (r * cos φ, σ * r * sin φ, -(r * sin φ), σ * r * cos φ)

/-- The quadrature data of a finite list of circular components, one per mode, as functions of the mode
index: component `(n, J, φ)` contributes the circle of circulation `J` in mode `n` (model units of
`III-up.md` section III-18, radius `√(|J|/n)`). Modes not in the list carry zero. -/
noncomputable def prepData (P : List (ℕ × ℝ × ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun n => ((P.filter (fun c => c.1 = n)).map
      (fun c => (circData (sense c.2.1) (√(|c.2.1| / n)) c.2.2).1)).sum,
   fun n => ((P.filter (fun c => c.1 = n)).map
      (fun c => (circData (sense c.2.1) (√(|c.2.1| / n)) c.2.2).2.1)).sum,
   fun n => ((P.filter (fun c => c.1 = n)).map
      (fun c => (circData (sense c.2.1) (√(|c.2.1| / n)) c.2.2).2.2.1)).sum,
   fun n => ((P.filter (fun c => c.1 = n)).map
      (fun c => (circData (sense c.2.1) (√(|c.2.1| / n)) c.2.2).2.2.2)).sum)

/-- The registered sine-profile probe `F = f₀ e_a sin(nπξ/L)` on value axis `a` has work rate
`f₀ L Ẋ_{n,a}/2` (`III-up.md` section III-09, "The resolving operation"). -/
def probeRate (f₀ L Vna : ℝ) : ℝ := f₀ * L * Vna / 2

/-! ### The ports of the electric space -/
namespace Port

/-- The signed reading the charge-coupling receiver takes as its typed input: the total canonical
circulation `J_Q` of the electric wave (contract `ports`; `III-up.md` section III-11). -/
abbrev SignedReading : Type := ℝ

/-- The total circulation of a finite list of modal circulations, `J_Q = Σ_n J_n`. -/
def total (S : Finset ℕ) (J : ℕ → ℝ) : SignedReading := ∑ n ∈ S, J n

/-- The common planar rotation by `Φ` that the reciprocal response applies to every electric mode
(`III-up.md` section III-11, `Ẋ_n = Ω R X_n`, `Ṗ_n = Ω R P_n`). -/
noncomputable def rotate (Φ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cos Φ * x.1 - sin Φ * x.2, sin Φ * x.1 + cos Φ * x.2)

/-- The canonical circulation of one mode, `ε(X_n, P_n)`, as the receiver step reads it. -/
def circulation (X P : ℝ × ℝ) : SignedReading := X.1 * P.2 - X.2 * P.1

end Port

end Electric

/-! ## Colour: the marked loop with sign return, half-integral bands -/

namespace Colour

/-- The band value `m = b + 1/2` of the band index `b ∈ ℤ` (half-integral bands, `m ∈ ℤ + 1/2`;
`b ≥ 0` is the positive direction). -/
noncomputable def band (b : ℤ) : ℝ := b + 1 / 2

/-- The energy of one directed line, `E_m = M (ν m)² |a_m|²` (`III-up.md` section III-18, block 7). -/
noncomputable def lineE (M ν : ℝ) (b : ℤ) (a : ℂ) : ℝ := M * (ν * band b) ^ 2 * ‖a‖ ^ 2

/-- The signed directional reading of one directed line, `J_m = M ν m |m| |a_m|²`, positive for the
positive direction and `E_m/ν` in magnitude. -/
noncomputable def lineJ (M ν : ℝ) (b : ℤ) (a : ℂ) : ℝ := M * ν * band b * |band b| * ‖a‖ ^ 2

/-- The energy `E_C` of a finite set of lines. -/
noncomputable def waveE (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ b ∈ S, lineE M ν b (a b)

/-- The signed reading `J_C` of a finite set of lines. -/
noncomputable def waveJ (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ b ∈ S, lineJ M ν b (a b)

/-- The trial unit `J_* = Mν/8` (CC-P05, `III-up.md` section III-14). -/
def trialUnit (M ν : ℝ) : ℝ := M * ν / 8

/-- The marked reflection on bands, `m ↦ −m`, that is `b ↦ −b − 1`. -/
def reflectBand (b : ℤ) : ℤ := -b - 1

/-- The marked reflection on coefficients, `a_m ↦ a_{−m}`. -/
def reflectCoeff (a : ℤ → ℂ) : ℤ → ℂ := fun b => a (reflectBand b)

end Colour

/-! ## Flavour: the real fixed-end scalar interval -/

namespace Flavour

/-- The standing profile `φ_n = √2 sin(nπξ/L)`. -/
noncomputable def profile (L : ℝ) (n : ℕ) (ξ : ℝ) : ℝ := √2 * sin (n * π / L * ξ)

/-- The energy of mode `n` with amplitude `A`, `E_n = 𝓘 ω_n² A²/2`. -/
noncomputable def modeEnergy (I ω A : ℝ) : ℝ := I * ω ^ 2 * A ^ 2 / 2

/-- The drive of the additive port that carries mode `j` from rest at amplitude `a` to rest at `a + h` over
`T` (`III-up.md` section III-13; I-fl G4): `f_j(t) = −2𝓘ω h sin(ωt)/T`. -/
noncomputable def portForce (I ω h T t : ℝ) : ℝ := -2 * I * ω * h * sin (ω * t) / T

/-- The closed-form solution of `𝓘(ẍ + ω²x) = f` for that drive from `x(0) = a`, `ẋ(0) = 0`. -/
noncomputable def portSolution (a h ω T t : ℝ) : ℝ :=
  a * cos (ω * t) + h / T * t * cos (ω * t) - h / (T * ω) * sin (ω * t)

/-- Its velocity, `−(aω + (h/T) t ω) sin(ωt)` (for `ω ≠ 0`). -/
noncomputable def portVelocity (a h ω T t : ℝ) : ℝ :=
  -((a * ω + h / T * t * ω) * sin (ω * t))

end Flavour

/-! ## Spin: the round three-sphere and its lowest doublet -/

namespace Spin

/-- The coefficient pair `b ∈ ℂ²` of the lowest `k = 1` doublet. -/
abbrev Doublet : Type := Fin 2 → ℂ

/-- The spin action reading `Q_s = |b|²`. -/
noncomputable def action (b : Doublet) : ℝ := Complex.normSq (b 0) + Complex.normSq (b 1)

/-- `S_z = (|b₀|² − |b₁|²)/2`, the axial component of `S = b†σb/2`. -/
noncomputable def Sz (b : Doublet) : ℝ := (Complex.normSq (b 0) - Complex.normSq (b 1)) / 2

/-- `S_x = Re(b̄₀ b₁)`. -/
noncomputable def Sx (b : Doublet) : ℝ := ((starRingEnd ℂ) (b 0) * b 1).re

/-- `S_y = Im(b̄₀ b₁)`. -/
noncomputable def Sy (b : Doublet) : ℝ := ((starRingEnd ℂ) (b 0) * b 1).im

/-- The frequency of degree `ℓ`, `ω_ℓ = Ω √(ℓ(ℓ + 2))` (manuscript section 2.4). -/
noncomputable def freq (Ω : ℝ) (ℓ : ℕ) : ℝ := Ω * √((ℓ : ℝ) * (ℓ + 2))

/-- The lift of a turn by `θ` about the registered axis to the doublet, `b ↦ (e^{−iθ/2} b₀, e^{iθ/2} b₁)`. -/
noncomputable def turn (θ : ℝ) (b : Doublet) : Doublet :=
  ![Complex.exp (-(θ / 2 : ℝ) * Complex.I) * b 0, Complex.exp ((θ / 2 : ℝ) * Complex.I) * b 1]

/-- The constructive-port share of an equal-arm comparison at turn `θ`, `cos²(θ/4)` (manuscript 2.4). -/
noncomputable def portShare (θ : ℝ) : ℝ := cos (θ / 4) ^ 2

/-- The scaled doublet `c · b`. -/
def scale (c : ℂ) (b : Doublet) : Doublet := fun i => c * b i

/-- The equivariant conjugate-doublet map `iσ_y K`: `b ↦ (b̄₁, −b̄₀)` (`III-up.md` section III-22). -/
noncomputable def conjDoublet (b : Doublet) : Doublet := ![(starRingEnd ℂ) (b 1), -(starRingEnd ℂ) (b 0)]

end Spin

/-! ## Inertia: the circle wave and its centre on the own clock -/

namespace Inertia

/-- The energy of a circle mode of degree `n`, amplitude `A`, `E = κ A² n² ν²/2` (manuscript 2.5). -/
noncomputable def modeEnergy (κ A ν : ℝ) (n : ℕ) : ℝ := κ * A ^ 2 * (n : ℝ) ^ 2 * ν ^ 2 / 2

/-- The clock rate of a centre moving at speed `V` against the clock-comparison speed `C`,
`k = √(1 − V²/C²)` (the IP3 clock, an IMPORT from local special relativity, is the premise atom; this is
the formula). -/
noncomputable def clockRate (V C : ℝ) : ℝ := √(1 - V ^ 2 / C ^ 2)

/-- The centre momentum `P = E₀ V/(C² k)` of a carried total `E₀` (`III-up.md` section III-09). -/
noncomputable def centreMomentum (E₀ V C : ℝ) : ℝ := E₀ * V / (C ^ 2 * clockRate V C)

/-- The centre energy `H = E₀/k`. -/
noncomputable def centreEnergy (E₀ V C : ℝ) : ℝ := E₀ / clockRate V C

/-- The own-clock action of a store with rest Lagrangian `L₀` at clock rate `k` and fixed `ẏ`:
`k L₀(ẏ/k)` (IP3 coupling). -/
noncomputable def ownClockAction (L₀ : ℝ → ℝ) (ydot k : ℝ) : ℝ := k * L₀ (ydot / k)

/-! ### The ports of the inertia space -/
namespace Port

/-- The carried total `E₀` of the identified carried stores, the input of the release (contract `ports`). -/
abbrev CarriedTotal : Type := ℝ

/-- The own-clock term `−k E₀` of the centre action at clock rate `k` (`III-up.md` section III-10). -/
def ownClockTerm (k : ℝ) (E₀ : CarriedTotal) : ℝ := -(k * E₀)

/-- The inertial coefficient `E₀/C²`. -/
noncomputable def inertialCoefficient (E₀ : CarriedTotal) (C : ℝ) : ℝ := E₀ / C ^ 2

end Port

end Inertia

/-! ## Gravitational coupling: the held tidal receiver -/

namespace GravCoupling

/-- The projected tide `𝒯_ee = eᵀ𝒯e` along the registered axis `e`. -/
def tideAlong (T : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, e i * T i j * e j

/-- The receiver energy `E_G = K + (κν²/2) f D` with `f = 1 + λ 𝒯_ee` (`III-up.md` section III-10),
`K` the kinetic part `∫ π²/(2κ)`. -/
def receiverEnergy (K κ ν lam D Tee : ℝ) : ℝ := K + κ * ν ^ 2 / 2 * (1 + lam * Tee) * D

/-- The tidal reading `𝒬^{ij} = (κν²λ/2) D e^i e^j`. -/
def tidalReading (κ ν lam D : ℝ) (e : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => κ * ν ^ 2 * lam / 2 * D * e i * e j

/-- The tide along `(cos θ, sin θ)` in a principal plane, `𝒯₁ cos²θ + 𝒯₂ sin²θ`. -/
noncomputable def planeTide (T₁ T₂ θ : ℝ) : ℝ := T₁ * cos θ ^ 2 + T₂ * sin θ ^ 2

/-- The stroke coefficient of GP6, `f(s) = 5/4 + s/2`. -/
noncomputable def strokeCoeff (s : ℝ) : ℝ := 5 / 4 + s / 2

end GravCoupling

/-! ## Charge coupling: the registered receiver -/

namespace ChargeCoupling

open Quarks.Core.Types.Electric.Port

/-- The interaction `U = K J_Q sin(ηz)` of EQP4, with `K = g κ_Q q_s λ C`. -/
noncomputable def interaction (K : ℝ) (J : SignedReading) (η z : ℝ) : ℝ := K * J * sin (η * z)

/-- The phase rate `Ω = ∂U/∂J_Q = K sin(ηz)`. -/
noncomputable def phaseRate (K η z : ℝ) : ℝ := K * sin (η * z)

/-- The receiver force `F_z = −K J_Q η cos(ηz)`. -/
noncomputable def force (K : ℝ) (J : SignedReading) (η z : ℝ) : ℝ := -(K * J * η * cos (η * z))

end ChargeCoupling

/-! ## Common names that belong to no space -/

namespace Common

/-- The 41 named wholes of the frozen roster (BN section 9, BNC-E01; `III-hadrons.md`, "Frozen roster"),
by their roster keys and member letters in the printed member order: `H01a` is `p`, `H01b` is `n`, `H14`
is `p̄`, `H15a, H15b, H15c` are `π⁺, π⁰, π⁻`, `H06a` to `H06d` are `Δ⁺⁺, Δ⁺, Δ⁰, Δ⁻`, and so on. The keys
name observed wholes; no whole is constructed as a track of its own. -/
inductive Whole
  | H01a | H01b | H02 | H03a | H03b | H03c | H04a | H04b | H05 | H06a | H06b | H06c | H06d
  | H07 | H08 | H09 | H10 | H11 | H12 | H13 | H14 | H15a | H15b | H15c | H16a | H16b | H17a | H17b
  | H18 | H19a | H19b | H20 | H21a | H21b | H22 | H23 | H24a | H24b | H25 | H26 | H27
  deriving DecidableEq, Fintype

end Common

end

end Quarks.Core.Types
