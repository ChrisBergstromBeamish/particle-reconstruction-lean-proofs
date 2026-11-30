import Mathlib
import Quarks.Core.Types

/-!
# Quarks.Up.Targets.GravCoupling (QS-02B): the frozen gravitational-coupling statements

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-08 concludes each
by name. Mathematics on the receiver Form (`Quarks.Core.Types.GravCoupling`), DERIVED on the UNTRACED
GP2-GP6; the release statements take the carried total through the inertia port (`Inertia.Port`) and are
conditional, where `claims.json` says so, on the IP3 coupling, WM ownership and RP premise 2 (and RP
premises 3 and 5 for a physical clock and ruler).

Comparison (IMPORT, comparison only): general relativity's premises A2 and A6, the universality of free fall
(RP section 5). The monopole release here is derived for every store on the own-clock coupling; the
additional term `δa = −c²λ_G s_G ∇𝒯_ee` is set by `λ_G`, and general relativity's premise corresponds to
`λ_G = 0`, which no conservation argument supplies (`III-up.md` section III-10).
-/

namespace Quarks.Up.Targets.GravCoupling

open Real Set Quarks.Core.Types.GravCoupling Quarks.Core.Types.Inertia.Port

/-- **The tidal reading.** The slope of the receiver energy along a change `δ𝒯` of the tide is
`δE_G = 𝒬^{ij} δ𝒯_ij` with `𝒬^{ij} = (κν²λ/2) D e^i e^j`. `III-up.md` section III-10, "Receiver energy and
its two coefficients". -/
def tidal_reading_goal : Prop :=
  ∀ (K κ ν lam D : ℝ) (e : Fin 3 → ℝ) (T δT : Matrix (Fin 3) (Fin 3) ℝ),
    HasDerivAt (fun x : ℝ => receiverEnergy K κ ν lam D (tideAlong (T + x • δT) e))
      (∑ i, ∑ j, tidalReading κ ν lam D e i j * δT i j) 0

/-- **The changed-tide response.** At `𝒯 = 0` the interaction vanishes while its slope does not: for
`κ, ν > 0`, `λD ≠ 0` and a registered axis `e ≠ 0`, `𝒬 ≠ 0`. `III-up.md` section III-10. -/
def changed_tide_goal : Prop :=
  ∀ (κ ν lam D : ℝ) (e : Fin 3 → ℝ), 0 < κ → 0 < ν → lam * D ≠ 0 → e ≠ 0 → tidalReading κ ν lam D e ≠ 0

/-- **Coordinate change versus physical tilt.** A passive rotation of the basis (`e ↦ Re`, `𝒯 ↦ R𝒯Rᵀ`,
`RᵀR = 1`) leaves `𝒯_ee` unchanged. `III-up.md` section III-10. -/
def passive_rotation_goal : Prop :=
  ∀ (R T : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → ℝ), R.transpose * R = 1 →
    tideAlong (R * T * R.transpose) (R.mulVec e) = tideAlong T e

/-- **The physical tilt and its torque.** In the principal plane `∂_θ𝒯_ee = (𝒯₂ − 𝒯₁) sin 2θ` and the torque
`τ_θ = −∂_θU_G = −(κν²λD/2)(𝒯₂ − 𝒯₁) sin 2θ`. `III-up.md` section III-10. -/
def physical_tilt_goal : Prop :=
  ∀ (T₁ T₂ θ κ ν lam D : ℝ),
    HasDerivAt (fun θ => planeTide T₁ T₂ θ) ((T₂ - T₁) * sin (2 * θ)) θ ∧
      HasDerivAt (fun θ => -(κ * ν ^ 2 * lam / 2 * D * planeTide T₁ T₂ θ))
        (-(κ * ν ^ 2 * lam * D / 2) * (T₂ - T₁) * sin (2 * θ)) θ

/-- **The GP6 stroke work.** The solution of `z'' + (5/4 + s/2)z = 0`, `z(0) = 1`, `z'(0) = 0` on `[0, 1]` has
`(z, z')₁ = (0.374772244260, −1.153976177487)` and actuator work `E_G(1) − 5/8 = 0.163727964788`, each to
within `5·10⁻¹³`. `III-up.md` section III-10, "Work of a finite stroke". The same statement as
`Patterns.Analysis.Targets.tidal_stroke_goal`, closed provisionally by
`Pilot.Closed.tidal_stroke_goal_closed`. -/
def tidal_stroke_goal : Prop :=
  ∀ z p : ℝ → ℝ, z 0 = 1 → p 0 = 0 →
    (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (p s) (Icc 0 1) s) →
    (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt p (-(5 / 4 + s / 2) * z s) (Icc 0 1) s) →
    |z 1 - 374772244260 / 10 ^ 12| ≤ 5 / 10 ^ 13 ∧
    |p 1 - (-1153976177487) / 10 ^ 12| ≤ 5 / 10 ^ 13 ∧
    |((p 1 ^ 2 + (5 / 4 + 1 / 2) * z 1 ^ 2) / 2 - 5 / 8) - 163727964788 / 10 ^ 12| ≤ 5 / 10 ^ 13

/-- **The actuator work balance (DERIVED on GP2, GP3 and GP5).** For a mode `z' = p`, `p' = −f(s) z` driven
through `f`, the receiver energy `E_G = (p² + f z²)/2` changes at the rate `f'(s) z²/2`: the actuator that
prescribes `f` supplies the work, the interaction energy being already inside `E_G`; for GP6's
`f = 5/4 + s/2` the rate is `z²/4`. `III-up.md` section III-10, "Work of a finite stroke". -/
def actuator_work_goal : Prop :=
  ∀ (f f' z p : ℝ → ℝ), (∀ s, HasDerivAt f (f' s) s) → (∀ s, HasDerivAt z (p s) s) →
    (∀ s, HasDerivAt p (-(f s * z s)) s) →
    ∀ s, HasDerivAt (fun s => (p s ^ 2 + f s * z s ^ 2) / 2) (f' s * z s ^ 2 / 2) s

/-- **The worked squared-frequency ratio.** `f(1)/f(0) = (7/4)/(5/4) = 7/5` between `30°` and `60°`. Manuscript
section 2.6; plan card QS-08. -/
def frequency_ratio_goal : Prop := strokeCoeff 1 / strokeCoeff 0 = 7 / 5

/-- **The monopole release.** For a whole whose carried stores total `E₀ ≠ 0` on the own-clock coupling, the
monopole force `−E₀∇ln N` over the inertia `E₀/C²` is `−C²∇ln N`, whatever `E₀` and however it is divided
among the stores. `III-up.md` section III-10, "Release of the whole" and "What the up shares
contribute" (i). -/
def monopole_release_goal : Prop :=
  ∀ (E₀ : CarriedTotal) (C gradLnN : ℝ), E₀ ≠ 0 → C ≠ 0 →
    -(E₀ * gradLnN) / inertialCoefficient E₀ C = -(C ^ 2 * gradLnN)

/-- **The composition-dependent term.** The tidal gradient `−∇U_G = −(κν²λ/2)D∇𝒯_ee` over the inertia
`E₀/C²` is `δa = −C²λ s_G ∇𝒯_ee` with `s_G = κν²D/(2E₀)`. `III-up.md` section III-10. -/
def tidal_release_goal : Prop :=
  ∀ (E₀ : CarriedTotal) (C κ ν lam D gradTee : ℝ), E₀ ≠ 0 → C ≠ 0 →
    -(κ * ν ^ 2 * lam / 2 * D * gradTee) / inertialCoefficient E₀ C =
      -(C ^ 2 * lam * (κ * ν ^ 2 * D / (2 * E₀)) * gradTee)

/-- **The own-clock motion at every velocity, with no body at rest.** On the timelike branch of a supplied
stationary comparison with clock profile `N` and ruler coefficient `h`, the own-clock term `−kE₀` with
`k = √(N² − hV²/C²)` gives the canonical momentum `∂_V(−kE₀) = E₀hV/(C²k)` and the generalized force
`∂_x(−kE₀) = −(E₀/k)(N ∂N − ∂h V²/(2C²))`, so `dP/dT = −E₀ ∂k` carries `E₀` on both sides at every velocity;
at an instant with `V = 0` (`k = N`) the motion is `h V̇ = −C² N ∂N`, whatever `E₀ ≠ 0`, whose local form is
`−C²∇ln N`. Written along one coordinate of the direction of motion (one diagonal component of the ruler
metric `h_ij`). `III-up.md` section III-10, "At every velocity, with no body at rest". The support force is
the reading a frame held at that place would make; no body or frame is held at rest here.

Comparison (IMPORT, comparison only): general relativity takes the universality of free fall as a premise
(A2, A6, RP section 5); here the monopole motion is derived on the own-clock coupling for every store at every
velocity. -/
def own_clock_motion_goal : Prop :=
  ∀ (E₀ C : ℝ) (N h : ℝ → ℝ) (dN dh x V : ℝ), 0 < C → HasDerivAt N dN x → HasDerivAt h dh x →
    0 < N x ^ 2 - h x * V ^ 2 / C ^ 2 →
    let k : ℝ → ℝ → ℝ := fun y W => √(N y ^ 2 - h y * W ^ 2 / C ^ 2)
    HasDerivAt (fun W => -(k x W * E₀)) (E₀ * h x * V / (C ^ 2 * k x V)) V ∧
      HasDerivAt (fun y => -(k y V * E₀)) (-(E₀ / k x V) * (N x * dN - dh * V ^ 2 / (2 * C ^ 2))) x ∧
      (V = 0 → 0 < N x → E₀ ≠ 0 → ∀ Vdot : ℝ,
        (E₀ * h x * Vdot / (C ^ 2 * N x) = -(E₀ * dN) ↔ h x * Vdot = -(C ^ 2 * N x * dN)))

/-- **At every velocity.** In `dP_i/dT = −E₀ ∂_i k` both sides carry the factor `E₀`, so it cancels from the
monopole motion at every velocity: for `E₀ ≠ 0`, `E₀ ṗ = −E₀ ∂k` exactly when `ṗ = −∂k`. `III-up.md`
section III-10, "At every velocity, with no body at rest". -/
def velocity_cancellation_goal : Prop :=
  ∀ (E₀ : CarriedTotal) (pdot gradk : ℝ), E₀ ≠ 0 → (E₀ * pdot = -(E₀ * gradk) ↔ pdot = -gradk)

end Quarks.Up.Targets.GravCoupling
