import Pilot.R.Algebra2
import InternalWaveSpeed.OnFile

/-!
# Dilation of each registered free Form

HINT, msg_860: "Yeah, what sets the length and frequency of an internal wave? My
intuition is that the wave is vibrating at a speed of C, but this is just a guess."
A size and speed change together at fixed frequency. At a *fixed speed* the
frequency instead changes inversely with size. Both comparisons use the same index,
seam, dimensionless shape and frozen tidal input. Spin uses Ω or the SIZE-S ruler.
-/

namespace MinimumScale.Forms

open InternalWaveSpeed

/-- The rescaled dispersion on every mode of all seven free Forms. -/
theorem dispersion_iff (i : Mode) (v r ω : ℝ) {lengthFactor speedFactor : ℝ}
    (hL : 0 < lengthFactor) (hV : 0 < speedFactor) :
    Dispersion i (speedFactor * v) (lengthFactor * r) (speedFactor / lengthFactor * ω) ↔
      Dispersion i v r ω := by
  unfold Dispersion
  apply and_congr_right
  intro _
  rw [mul_pow, mul_pow, mul_pow, div_pow]
  have he : speedFactor ^ 2 * v ^ 2 * i.eigenvalue / (lengthFactor ^ 2 * r ^ 2) =
      (speedFactor ^ 2 / lengthFactor ^ 2) * (v ^ 2 * i.eigenvalue / r ^ 2) := by ring
  rw [he]
  exact mul_right_inj' (by positivity)

/-- At unchanged ω, every positive common size/speed multiple is another solution. -/
theorem form_symmetry (i : Mode) (v r ω : ℝ) {d : ℝ} (hd : 0 < d) :
    Dispersion i (d * v) (d * r) ω ↔ Dispersion i v r ω := by
  simpa [div_self hd.ne'] using dispersion_iff i v r ω hd hd

/-- Coordinate form for any registered interval shape in fractional position,
or an angular shape written in arclength. It includes the scaled endpoints/seam. -/
theorem shape_symmetry {V : Type*} [SMul ℝ V] (shape : ℝ → V) (r x amp : ℝ)
    {d : ℝ} (hd : 0 < d) :
    amp • shape ((d * x) / (d * r)) = amp • shape (x / r) := by
  rw [mul_div_mul_left _ _ hd.ne']

/-- In the normalized modal basis the storage coefficient and raw amplitude may
be rescaled together. This gives the full wave at equal clock phase, both real
quadratures and the complex positive spin branch (its convention omits 1/2). -/
theorem amplitude_symmetry (M ω : ℝ) (a : ℂ) {d : ℝ} (hd : 0 < d) :
    M / d ^ 2 * ω * ‖d • a‖ ^ 2 = M * ω * ‖a‖ ^ 2 ∧
    M / d ^ 2 * ω ^ 2 * ‖d • a‖ ^ 2 = M * ω ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_pow]
  constructor <;> field_simp

/-- Q.SCALE.family.general evaluated at L' = dL, v' = dv, α' = α/(d u²).
The Cauchy amplitudes multiply by u. At u = 1 this is exactly α' = α/d. -/
theorem electric_symmetry {L v α κ s d u : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hα : 0 < α) (hκ : 0 < κ) (hs : 0 < s)
    (hd : 0 < d) (hu : 0 < u) (a b p q : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    let a' := fun k => u * a k
    let b' := fun k => u * b k
    let p' := fun k => u * p k
    let q' := fun k => u * q k
    let α' := α / (d * u ^ 2)
    Patterns.Analysis.Spectra.Xc a' p' (d * v) (d * L) n t =
      u * Patterns.Analysis.Spectra.Xc a p v L n t ∧
    Patterns.Analysis.Spectra.Xc b' q' (d * v) (d * L) n t =
      u * Patterns.Analysis.Spectra.Xc b q v L n t ∧
    Pilot.R.Elec.Jn α' (d * v) (d * L) a' b' p' q' n t = Pilot.R.Elec.Jn α v L a b p q n t ∧
    Pilot.R.Elec.In α' (d * v) (d * L) a' b' p' q' n t = Pilot.R.Elec.In α v L a b p q n t ∧
    Pilot.R.Elec.En α' (d * v) (d * L) a' b' p' q' n t = Pilot.R.Elec.En α v L a b p q n t := by
  have h := (Pilot.Closed.Q_SCALE_family_general L v α κ s d d (1 / (d * u ^ 2)) 1 1
    hL hv hα hκ hs hd hd (by positivity) zero_lt_one zero_lt_one).1 a b p q n t
  have hroot : Real.sqrt (1 / (1 / (d * u ^ 2) * d)) = u := by
    rw [show 1 / (1 / (d * u ^ 2) * d) = u ^ 2 by field_simp, Real.sqrt_sq hu.le]
  have ha : 1 / (d * u ^ 2) * α = α / (d * u ^ 2) := by ring
  simp only [hroot, ha, div_self hd.ne', one_mul, mul_one] at h
  exact ⟨h.1, h.2.1, h.2.2 t⟩

/-- The stronger fixed-C partner on the frozen reading predicate. The same
Millikan action coordinate, every row, store floor and speed reading survive. -/
theorem observation_partner {d : Quarks.Core.Evidence.Data} {θ : Quarks.Core.Evidence.Theta}
    {K : Quarks.Core.Types.Common.Whole → Quarks.Core.Evidence.Store → ℝ}
    (hRows : Quarks.Core.Evidence.Agrees d θ) (hSpeed : CommonSpeed θ)
    (hFloor : Floors K θ) (hK : ∀ w s, 0 ≤ K w s) :
    ∃ φ, Quarks.Core.Evidence.Agrees d φ ∧ CommonSpeed φ ∧ Floors K φ ∧
      φ.c .C = θ.c .C ∧ φ.c .sQ = θ.c .sQ ∧
      ∀ s, Real.exp (logSize θ s) < Real.exp (logSize φ s) := by
  obtain ⟨φ, hAgree, hCommon, hFloors, hc, _, _, _, hlen⟩ :=
    size_partner hRows hSpeed hFloor hK
  have ho := (hRows (.anchor .oil)).trans (hAgree (.anchor .oil)).symm
  have hv := (hRows (.anchor .voltage)).trans (hAgree (.anchor .voltage)).symm
  have hsq : φ.c .sQ = θ.c .sQ := by
    change Quarks.Core.Evidence.Obs.anchor .oil θ = Quarks.Core.Evidence.Obs.anchor .oil φ at ho
    change Quarks.Core.Evidence.Obs.anchor .voltage θ = Quarks.Core.Evidence.Obs.anchor .voltage φ at hv
    rw [anchor_readings, anchor_readings] at ho hv
    linarith
  exact ⟨φ, hAgree, hCommon, hFloors, hc, hsq, hlen⟩

end MinimumScale.Forms
