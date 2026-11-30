import Quarks.Up.Targets.Spin
import Quarks.Core.Premises
import Patterns.Analysis.Spin
import Patterns.Analysis.Spectra
import Pilot.R.SpinChart
import Pilot.R.SpinScalar
import Pilot.MA.Closures
import Pilot.MF.Splits

/-!
# The spin wave of the prepared whole (QS-06)

**HINT.** Chris, 16 November 2026, msg_112, OPL-0108, also located at BN-E15. No ruling ID was
supplied. Word for word, as `III-up.md` ("The question and the author's setup") gives it:

> This is an important point... Only afterwards do we look at it and ask whether it looks like three smaller patterns inside
> I don't think it has the three patterns, just what is observed. That said, you might see the patterns if you take the fourier transform (or the equivalent for the internal space).  The stability comes from the small amount of admissable possibilities that are passed from granularity to collapse.

III-09 prepares one tagged proton at one place in a flat local laboratory. On its own spin clock
the positive-frequency, degree-one wave on the unit round three-sphere has right winding one.
The two antiholomorphic coordinates carry one coefficient pair for the entire wave (I-sp G1,
III-09, III-22 and Appendix C). The harmonic transform of the whole's spin wave therefore has one
doublet, and no separate spin component labelled up (`Lemma.whole_wave_no_separate_up_spin`).
The action-normalized profile below is multiplied by `exp(-iωτ)/√(Iω)` for the displacement at
time `τ`.

The physical selections A1, A2, A3 and M1 are UNTRACED, and so is the free positive-frequency
preparation (I-sp §3, OPL-0179, A4), on which the action and energy readings `Q = b†b` and
`E = ω₁Q` rest. The complete-packet comparison uses C-LIFT on C-DOMAIN (UNTRACED). Its phase
arithmetic is derived on a projective line. The five whole-spin rows are OBSERVED as reported and
evaluated (III-22, the decisive distinction). The baryon-count classification is IMPORT.
The coefficient calculations use the spin action unit and the spin clock throughout.
-/

namespace Quarks.Up.Spin

noncomputable section

open Real Quarks.Core.Types.Spin Quarks.Core.Types.Common Quarks.Core.Evidence

/-- Normalized spatial profile of the action coefficients on the round unit sphere (I-sp G1). -/
def lowestProfile (b z : Doublet) : ℂ :=
  (√2 : ℝ) * (starRingEnd ℂ (z 0) * b 0 + starRingEnd ℂ (z 1) * b 1)

/-- The holomorphic terms of a degree-one harmonic before imposing the right character. -/
def linearPart (a z : Doublet) : ℂ := z 0 * a 0 + z 1 * a 1

/-- The equatorial phase around one projective line of a fixed-action family (I-sp, GT). -/
def equatorPhase (c : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * (c : ℂ))

namespace Lemma

/-- Each profile has the right character. Scaling its argument conjugates the multiplier. -/
theorem profile_right (b z : Doublet) (u : ℂ) :
    lowestProfile b (scale u z) = starRingEnd ℂ u * lowestProfile b z := by
  simp only [lowestProfile, scale, map_mul]
  ring

/-- Evaluation at the two unit coordinate vectors recovers both coefficients. -/
theorem profile_unique (b c : Doublet)
    (h : ∀ z : Doublet, action z = 1 → lowestProfile b z = lowestProfile c z) : b = c := by
  have h0 := h ![1, 0] (by simp [action])
  have h1 := h ![0, 1] (by simp [action])
  have hn : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  simp [lowestProfile, hn] at h0 h1
  funext i
  fin_cases i <;> assumption

/-- On degree one the quarter turn alone removes both holomorphic terms on the sphere: the
right character `exp(-iξ)` at `ξ = π/2` multiplies the antiholomorphic part by `-i` and the
holomorphic part by `+i` (I-sp G1, "The specific right character reduces four modes to two"). -/
theorem linear_part_vanishes (a b : Doublet)
    (h : ∀ z : Doublet, action z = 1 →
      linearPart a (scale Complex.I z) + lowestProfile b (scale Complex.I z) =
        -Complex.I * (linearPart a z + lowestProfile b z)) :
    ∀ z : Doublet, action z = 1 → linearPart a z = 0 := by
  intro z hz
  have hz' := h z hz
  rw [profile_right, Complex.conj_I,
    show linearPart a (scale Complex.I z) = Complex.I * linearPart a z by
      unfold linearPart scale
      ring] at hz'
  have hprod : (2 * Complex.I) * linearPart a z = 0 := by linear_combination hz'
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

/-- On degree one the quarter turn alone removes both holomorphic terms. The entire
right-character wave therefore has exactly one pair on the sphere (I-sp G1). -/
theorem one_coefficient_pair (a b : Doublet)
    (h : ∀ z : Doublet, action z = 1 →
      linearPart a (scale Complex.I z) + lowestProfile b (scale Complex.I z) =
        -Complex.I * (linearPart a z + lowestProfile b z)) :
    ∃! c : Doublet, ∀ z : Doublet, action z = 1 →
      linearPart a z + lowestProfile b z = lowestProfile c z := by
  have vanish := linear_part_vanishes a b h
  refine ⟨b, fun z hz => by rw [vanish z hz, zero_add], ?_⟩
  intro c hc
  apply profile_unique
  intro z hz
  simpa [vanish z hz] using (hc z hz).symm

/-- Coherent superposition adds the two coefficients before any quadratic reading. -/
theorem profile_add (b c z : Doublet) :
    lowestProfile (b + c) z = lowestProfile b z + lowestProfile c z := by
  simp only [lowestProfile, Pi.add_apply]
  ring

/-- The cross term comes from the inner product of the two coefficients on this same wave. -/
theorem action_add (b c : Doublet) :
    action (b + c) = action b + action c + 2 *
      ((starRingEnd ℂ (b 0) * c 0).re + (starRingEnd ℂ (b 1) * c 1).re) := by
  simp only [action, Pi.add_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- On the normalized lowest axial harmonic the squared gradient integrates to three.
The pilot computes the raw degree-one integral at bidegree (0,1). The integrand is the one the
pilot's MA goal writes out (I-sp S309-315: the round-metric `|∇|²` of the raw monomial, with the
`dη` term, the `α` term over `cos²η` and the `β` term over `sin²η`); it is supplied there, not
computed from the harmonic by differentiation in Lean. The independent numeric routes check it
(`numeric_check.py`, and the review's finite differences of the wave itself, 3 within 1e-10). -/
theorem axial_gradient :
    2 * (2 * ∫ η in (0 : ℝ)..(π / 2),
      (Real.sin η ^ 2 + 1) * Real.sin η * Real.cos η) = 3 := by
  have h : 2 * ∫ η in (0 : ℝ)..(π / 2),
      ((0 * sin η ^ 0 * cos η ^ 2 - 1 * sin η ^ 1 * cos η ^ 0) ^ 2 +
        (1 : ℝ) ^ 2 * sin η ^ 0 * cos η ^ 0 +
        (0 : ℝ) ^ 2 * sin η ^ 0 * cos η ^ 2) * sin η * cos η =
      1 * 3 * (1 * 1) / 2 := Pilot.Closed.spin_axis_witness_goal_closed 0 1
  norm_num at h
  linarith

/-- All four readings scale by the squared amplitude under a real coherent subdivision. -/
theorem scale_readings (r : ℝ) (b : Doublet) :
    action (scale r b) = r ^ 2 * action b ∧
    Sx (scale r b) = r ^ 2 * Sx b ∧ Sy (scale r b) = r ^ 2 * Sy b ∧
    Sz (scale r b) = r ^ 2 * Sz b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [action, scale, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  · simp [Sx, scale, Complex.mul_re]
    ring
  · simp [Sy, scale, Complex.mul_im]
    ring
  · simp only [Sz, scale, Complex.normSq_mul, Complex.normSq_ofReal]
    ring

/-- Three coherent thirds sum to the original profile. Summing their separate quadratic
readings gives one third of each whole reading, including both transverse components. -/
theorem coherent_thirds (b : Doublet) :
    let u := scale (1 / 3) b
    u + u + u = b ∧ 3 * action u = action b / 3 ∧ 3 * Sx u = Sx b / 3 ∧
      3 * Sy u = Sy b / 3 ∧ 3 * Sz u = Sz b / 3 := by
  dsimp only
  have ⟨hQ, hx, hy, hz⟩ := scale_readings (1 / 3) b
  push_cast at hQ hx hy hz
  refine ⟨?_, by rw [hQ]; ring, by rw [hx]; ring, by rw [hy]; ring, by rw [hz]; ring⟩
  funext i
  simp only [Pi.add_apply, scale]
  ring

/-- The interference term restores the other two thirds of the action and the axial spin. -/
theorem thirds_cross_terms (b : Doublet) :
    let u := scale (1 / 3) b
    action (u + u + u) - 3 * action u = 2 * action b / 3 ∧
      Sz (u + u + u) - 3 * Sz u = 2 * Sz b / 3 := by
  obtain ⟨hs, hQ, _, _, hz⟩ := coherent_thirds b
  dsimp only
  rw [hs, hQ, hz]
  constructor <;> ring

/-- Even positive coherent subdivisions of the same axial whole disagree on the spin of
the first labelled summand. This includes III-09's axial packet at every positive action. -/
theorem positive_subdivisions (b : Doublet) (hz : Sz b ≠ 0) :
    ¬ ∃ read : Doublet → ℝ, ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 1 →
      read (scale x b + scale y b + scale z b) = Sz (scale x b) := by
  rintro ⟨read, h⟩
  have join (x y z : ℝ) (hs : x + y + z = 1) : scale x b + scale y b + scale z b = b := by
    funext i
    simp only [Pi.add_apply, scale, ← add_mul]
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, hs, Complex.ofReal_one, one_mul]
  have at_weight (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz' : 0 < z) (hs : x + y + z = 1) :
      read b = x ^ 2 * Sz b := by
    simpa only [join x y z hs, (scale_readings x b).2.2.2] using h x y z hx hy hz' hs
  have thirds := at_weight (1/3) (1/3) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have halves := at_weight (1/2) (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hz (by linarith)

/-- At every fixed whole pair, two possible first summands carry opposite axial readings.
The compensating coefficient keeps the entire pair fixed for any third summand. Consequently
no function of the whole's coefficient pair can read a separate spin for the part labelled up.
The same statement for every function of the whole spin wave on the sphere is
`whole_wave_no_separate_up_spin`. -/
theorem no_separate_up_spin (b : Doublet) :
    ¬ ∃ read : Doublet → ℝ, ∀ u v w : Doublet, u + v + w = b →
      read (u + v + w) = Sz u := by
  rintro ⟨read, h⟩
  have at_piece (u w : Doublet) : read b = Sz u := by
    have hj : u + (b - u - w) + w = b := by abel
    simpa only [hj] using h u (b - u - w) w hj
  have plus := at_piece ![1, 0] ![0, 1]
  have minus := at_piece ![0, 1] ![1, 0]
  norm_num [Sz] at plus minus
  linarith

/-- **The card's result, on the wave.** Let a degree-one wave on the unit three-sphere,
`linearPart a + lowestProfile b` (all four degree-one terms), have the right character under the
quarter turn. Then (1) its coefficient pair is exactly `b`: a pair `c` reproduces the wave on the
sphere if and only if `c = b`; (2) no function `G` of the whole wave on the sphere returns the
axial spin `S_z u` of a labelled summand for every three-term decomposition `u + v + w` of that
pair; (3) when `S_z b ≠ 0`, no `G` does so even over the positive coherent subdivisions
`x b + y b + z b` alone. The whole has one coefficient pair, and so no separate up spin reading
(`III-up.md` III-09, III-22 and Appendix C; card QS-06). -/
theorem whole_wave_no_separate_up_spin (a b : Doublet)
    (h : ∀ z : Doublet, action z = 1 →
      linearPart a (scale Complex.I z) + lowestProfile b (scale Complex.I z) =
        -Complex.I * (linearPart a z + lowestProfile b z)) :
    (∀ c : Doublet, (∀ z : Doublet, action z = 1 →
        linearPart a z + lowestProfile b z = lowestProfile c z) ↔ c = b) ∧
    (¬ ∃ G : ({z : Doublet // action z = 1} → ℂ) → ℝ, ∀ u v w : Doublet, u + v + w = b →
        G (fun z => linearPart a z.val + lowestProfile b z.val) = Sz u) ∧
    (Sz b ≠ 0 → ¬ ∃ G : ({z : Doublet // action z = 1} → ℂ) → ℝ, ∀ x y w : ℝ,
        0 < x → 0 < y → 0 < w → x + y + w = 1 →
        G (fun z => linearPart a z.val + lowestProfile b z.val) = Sz (scale x b)) := by
  have vanish := linear_part_vanishes a b h
  refine ⟨fun c => ⟨fun hc => ?_, fun hc => ?_⟩, ?_, ?_⟩
  · apply profile_unique
    intro z hz
    simpa [vanish z hz] using (hc z hz).symm
  · subst hc
    intro z hz
    rw [vanish z hz, zero_add]
  · rintro ⟨G, hG⟩
    exact no_separate_up_spin b
      ⟨fun _ => G (fun z => linearPart a z.val + lowestProfile b z.val),
        fun u v w huvw => hG u v w huvw⟩
  · intro hz
    rintro ⟨G, hG⟩
    exact positive_subdivisions b hz
      ⟨fun _ => G (fun z => linearPart a z.val + lowestProfile b z.val),
        fun x y w hx hy hw hs => hG x y w hx hy hw hs⟩

/-- The magnitude follows from the four real quadratures of a single doublet. -/
theorem spin_length (b : Doublet) :
    Sx b ^ 2 + Sy b ^ 2 + Sz b ^ 2 = (action b / 2) ^ 2 := by
  simp only [Sx, Sy, Sz, action, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- For the spin line, the curvature density computed from the connection `-iu†du` of the
north and south chart vectors `u_N`, `u_S` by differentiation is `(Q/2) sin θ` in both charts
(I-sp S302-307; the repaired `Pilot.R.SpinChart`, first two conjuncts of `S_CHART_curv`), its
integral over the line is `2πQ`, and dividing by `s` and exponentiating gives
`equatorPhase (Q/s)`. -/
theorem phase_from_curvature (Q s : ℝ) (hQ : 0 < Q) :
    (∀ θ φ : ℝ, (Q : ℂ) * (deriv (fun t => Pilot.R.SC.connφ Pilot.R.SC.uN t φ) θ -
        deriv (fun t => Pilot.R.SC.connθ Pilot.R.SC.uN θ t) φ) = ((Q / 2 * Real.sin θ : ℝ) : ℂ)) ∧
    (∀ θ φ : ℝ, (Q : ℂ) * (deriv (fun t => Pilot.R.SC.connφ Pilot.R.SC.uS t φ) θ -
        deriv (fun t => Pilot.R.SC.connθ Pilot.R.SC.uS θ t) φ) = ((Q / 2 * Real.sin θ : ℝ) : ℂ)) ∧
    Complex.exp ((((∫ _ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π, Q / 2 * sin θ) / s : ℝ) : ℂ) *
      Complex.I) = equatorPhase (Q / s) := by
  obtain ⟨hN, hS, hI⟩ := Pilot.Closed.S_CHART_curv Q hQ
  refine ⟨hN, hS, ?_⟩
  rw [hI]
  unfold equatorPhase
  congr 1
  push_cast
  ring

/-- Periodicity on a line at unit action scale, with the positive integer as witness. -/
theorem positive_index (c : ℝ) (hc : 0 < c) :
    equatorPhase c = 1 ↔ ∃ n : ℕ+, c = (n : ℝ) := by
  have h := Patterns.Analysis.Spin.complete_action_return c 1 (by norm_num) hc
  rw [div_one] at h
  have phase : equatorPhase c = Complex.exp (((2 * π * c : ℝ) : ℂ) * Complex.I) := by
    unfold equatorPhase
    congr 1
    push_cast
    ring
  rw [phase, h]
  constructor
  · rintro ⟨n, hn, heq⟩
    exact ⟨⟨n, hn⟩, by simpa using heq⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n.val, n.property, by simp⟩

/-- Each projective line uses the displayed equatorial comparison. Both mathematical inputs
of the pilot split are proved here for that comparison only, from `positive_index`, so on this
instance the split returns `positive_index` rescaled by `s`. The pilot's M leaves
`ppl_integrality` and `ppl_tensor_power` for the geometric lift (`PhaseLiftWithPrescribedCurvature`:
Chern-Weil on `ℂP¹`, the bundle `O(n)`) stay open in `Pilot.MF` and are not needed here, because the
frozen `C_LIFT` atom states the equatorial return itself. Its distinct physical H leaf
`Pilot.Leaf.ppl_C_LIFT_C_DOMAIN` identifies the laboratory comparison on the admitted
family (GT, OPL-0031/0032). The split itself supplies no physical identification. -/
theorem packet_return (Q s : ℝ) (hs : 0 < s) :
    (0 < Q ∧ equatorPhase (Q / s) = 1) ↔ ∃ n : ℕ, 0 < n ∧ Q = n * s := by
  let line := fun (_ : ℕ) (c : ℝ) => equatorPhase c = 1
  have integrality : Pilot.Leaf.ppl_integrality line := fun _ _ c hc => (positive_index c hc).1
  have powers : Pilot.Leaf.ppl_tensor_power line := fun _ _ n =>
    (positive_index n (by exact_mod_cast n.property)).2 ⟨n, rfl⟩
  have split := Pilot.Split.projective_phase_lift_goal_split line integrality powers 2 (by decide)
  constructor
  · rintro ⟨hQ, hp⟩
    obtain ⟨n, hn⟩ := (split Q s hQ hs).1 hp
    exact ⟨n.val, n.property, hn⟩
  · rintro ⟨n, hn, rfl⟩
    have hpos : 0 < (n : ℝ) * s := mul_pos (by exact_mod_cast hn) hs
    exact ⟨hpos, (split _ s hpos hs).2 ⟨⟨n, hn⟩, rfl⟩⟩

/-- The spin action unit itself passes, and bounds every positive passing action from below. -/
theorem least_packet_action (s : ℝ) (hs : 0 < s) :
    IsLeast {Q : ℝ | 0 < Q ∧ equatorPhase (Q / s) = 1} s := by
  refine ⟨(packet_return s s hs).2 ⟨1, by decide, by simp⟩, ?_⟩
  intro Q h
  obtain ⟨n, hn, rfl⟩ := (packet_return Q s hs).1 h
  have hindex : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa using mul_le_mul_of_nonneg_right hindex hs.le

/-- The two named source predicates expressed in integer units. Each implication is
restricted to the preparations marked complete by the supplied predicate. -/
theorem complete_domain_iff {ι : Type} (family : ι → Prop) (Q : ι → ℝ) (s : ℝ) (hs : 0 < s) :
    (Quarks.Core.H.C_DOMAIN family Q s ↔ ∀ i, family i → ∃ n : ℕ, 0 < n ∧ Q i = n * s) ∧
    ∀ i, Quarks.Core.H.C_LIFT (family i) (Q i) s ↔ (family i → ∃ n : ℕ, 0 < n ∧ Q i = n * s) := by
  simp only [Quarks.Core.H.C_DOMAIN, Quarks.Core.H.C_LIFT, ← packet_return _ s hs, equatorPhase]
  simp

/-- The exact fractional and integral examples in III-14. -/
theorem phase_examples :
    equatorPhase (1/3) ≠ 1 ∧ equatorPhase (1/2) ≠ 1 ∧ equatorPhase 1 = 1 ∧ equatorPhase 2 = 1 := by
  have small (c : ℝ) (hc : 0 < c) (hlt : c < 1) : equatorPhase c ≠ 1 := by
    intro h
    obtain ⟨n, rfl⟩ := (positive_index c hc).1 h
    have : (1 : ℝ) ≤ n.val := by exact_mod_cast n.property
    exact (not_lt_of_ge this) hlt
  exact ⟨small _ (by norm_num) (by norm_num), small _ (by norm_num) (by norm_num),
    (positive_index 1 (by norm_num)).2 ⟨1, by norm_num⟩,
    (positive_index 2 (by norm_num)).2 ⟨2, by norm_num⟩⟩

/-- The three unit phases of block 8 sum to zero as complex amplitudes. -/
theorem three_phases_cancel :
    1 + Complex.exp (2 * π / 3 * Complex.I) + Complex.exp (4 * π / 3 * Complex.I) = 0 := by
  let x : ℂ := 2 * π / 3 * Complex.I
  have hx : Complex.exp x ≠ 1 := by
    have he : Complex.exp x = equatorPhase (1/3) := by
      unfold equatorPhase
      congr 1
      dsimp [x]
      push_cast
      ring
    rw [he]
    exact phase_examples.1
  have cube : Complex.exp x ^ 3 = 1 := by
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_two_pi_mul_I using 2
    dsimp [x]
    ring
  have square : Complex.exp (4 * π / 3 * Complex.I) = Complex.exp x ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    dsimp [x]
    ring
  rw [square]
  change 1 + Complex.exp x + Complex.exp x ^ 2 = 0
  apply (mul_eq_zero.mp (show (Complex.exp x - 1) * (1 + Complex.exp x + Complex.exp x ^ 2) = 0 by
    linear_combination cube)).resolve_left (sub_ne_zero.mpr hx)

/-- The physically registered equal-arm port on a turn relative to the other arm (M1). -/
theorem fringe (θ : ℝ) :
    Complex.normSq ((1 + Complex.exp (-Complex.I * (θ : ℂ) / 2)) / 2) = portShare θ :=
  Patterns.Analysis.Spin.doublet_fringe θ

/-- The unit-one and degree-three frequencies, on the same spin clock. -/
theorem frequencies (Ω : ℝ) : freq Ω 1 = Ω * √3 ∧ freq Ω 3 = Ω * √15 := by
  norm_num [freq]

/-- The axial packet's action and energy from its two wave integrals. N integrates the
squared mode on the Haar chart (`spin_highest_norm`, proved) and D is the squared round gradient
of `axial_gradient`. The amplitude A normalizes the displacement to the specified action in the
spin store. The action `IωA²N` and the energy `(I/2)A²(ω²N + Ω²D)` are the S274 functionals
`Q = -I Im⟨Φ, ∂_τΦ⟩` and `E = (I/2)(‖∂_τΦ‖² + Ω²‖∇Φ‖²)` evaluated by hand on the
positive-frequency wave `Φ(τ) = A e^{-iωτ} Y_{0,1}` (OPL-0179, UNTRACED): the time derivative
and the reduction to N and D are written out, not obtained by applying `Pilot.R.SS.Qsp` and
`Esp` in Lean (gap QS-06-D4). The numeric routes evaluate both functionals on the wave itself. -/
theorem axial_wave_stores (I Ω s : ℝ) (hI : 0 < I) (hΩ : 0 < Ω) (hs : 0 ≤ s) :
    let ω := freq Ω 1
    let A := √(s / (I * ω))
    let N := Patterns.Analysis.Spin.hopfIntegral (fun η α β =>
      Complex.normSq (Patterns.Analysis.Spin.highestMonomial 0 1 η α β))
    let D := 2 * (2 * ∫ η in (0 : ℝ)..(π / 2), (sin η ^ 2 + 1) * sin η * cos η)
    I * ω * A ^ 2 * N = s ∧ I / 2 * A ^ 2 * (ω ^ 2 * N + Ω ^ 2 * D) = ω * s := by
  dsimp only
  rw [Patterns.Analysis.Spin.spin_highest_norm 0 1, axial_gradient, (frequencies Ω).1]
  have hω : 0 < Ω * √3 := mul_pos hΩ (Real.sqrt_pos.2 (by norm_num))
  have hsq : Ω ^ 2 * 3 = (Ω * √3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq, Real.sq_sqrt (div_nonneg hs (mul_pos hI hω).le)]
  constructor
  · field_simp [hI.ne', hω.ne']
  · field_simp [hI.ne', hω.ne']
    ring

/-- Degree three and degree one at the same positive scale, with the same action s.
The difference concerns the spin store of each wave (III-19). -/
theorem degree_three_stores (Ω s : ℝ) (hΩ : 0 < Ω) :
    freq Ω 3 / freq Ω 1 = √5 ∧
      freq Ω 3 * s - freq Ω 1 * s = (√15 - √3) * Ω * s := by
  rw [(frequencies Ω).1, (frequencies Ω).2]
  constructor
  · rw [div_eq_iff (mul_pos hΩ (Real.sqrt_pos.2 (by norm_num))).ne',
      show √(15 : ℝ) = √5 * √3 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
    ring
  · ring

/-- The bounded rotation-invariant pion store on the group, with the chart wave equation
and the two time derivatives written explicitly (I-sp S320, III-20). -/
theorem scalar_readings {G : Type} [Group G] (chart : ℝ → ℝ → ℝ → G)
    (φ v acc : ℝ → G → ℂ) (I Ω : ℝ)
    (hv : ∀ τ U, HasDerivAt (fun t => φ t U) (v τ U) τ)
    (ha : ∀ τ U, HasDerivAt (fun t => v t U) (acc τ U) τ)
    (heq : ∀ τ η α β, η ∈ Set.Ioo 0 (π / 2) → acc τ (chart η α β) =
      (↑(Ω ^ 2) : ℂ) * Pilot.R.SS.lapHopf (fun e a b => φ τ (chart e a b)) η α β)
    (hinv : ∀ τ (g U : G), φ τ (g⁻¹ * U) = φ τ U)
    (hb : ∃ B, ∀ τ U, ‖φ τ U‖ ≤ B) :
    (∀ τ U, φ τ U = φ τ 1) ∧ (∀ τ U, acc τ U = 0) ∧ (∀ τ U, v τ U = 0) ∧
    (∀ τ, Pilot.R.SS.Qsp chart φ v I τ = 0) ∧ (∀ τ, Pilot.R.SS.Esp chart φ v I Ω τ = 0) ∧
    ∀ τ (g : ℝ → G), Pilot.R.SS.Saxis chart φ I τ g = 0 := by
  obtain ⟨hc, hdd, hd, hq, he, hspin, _⟩ :=
    Pilot.Closed.S_CHART_scalar G chart φ v acc I Ω ⟨hv, ha, heq, hinv, hb⟩
  exact ⟨hc, hdd, hd, hq, he, hspin⟩

/-- **The parent has no spin packet** (`III-up.md` III-20; I-sp S320: "No `n ≥ 1` in (7)
realizes it"). On the bounded rotation-invariant scalar branch the spin action `Qsp` is zero at
every epoch. Hence it equals no complete-packet action `n s` with `n ≥ 1` and `s > 0`, and it fails
the complete-packet test of III-14 (`0 < Q` with phase return) for every positive spin unit. -/
theorem scalar_no_spin_packet {G : Type} [Group G] (chart : ℝ → ℝ → ℝ → G)
    (φ v acc : ℝ → G → ℂ) (I Ω : ℝ)
    (hv : ∀ τ U, HasDerivAt (fun t => φ t U) (v τ U) τ)
    (ha : ∀ τ U, HasDerivAt (fun t => v t U) (acc τ U) τ)
    (heq : ∀ τ η α β, η ∈ Set.Ioo 0 (π / 2) → acc τ (chart η α β) =
      (↑(Ω ^ 2) : ℂ) * Pilot.R.SS.lapHopf (fun e a b => φ τ (chart e a b)) η α β)
    (hinv : ∀ τ (g U : G), φ τ (g⁻¹ * U) = φ τ U)
    (hb : ∃ B, ∀ τ U, ‖φ τ U‖ ≤ B) :
    (∀ τ (n : ℕ) (s : ℝ), 0 < n → 0 < s → Pilot.R.SS.Qsp chart φ v I τ ≠ n * s) ∧
    ∀ τ (s : ℝ), 0 < s →
      ¬ (0 < Pilot.R.SS.Qsp chart φ v I τ ∧
        equatorPhase (Pilot.R.SS.Qsp chart φ v I τ / s) = 1) := by
  have hq := (scalar_readings chart φ v acc I Ω hv ha heq hinv hb).2.2.2.1
  refine ⟨fun τ n s hn hs => ?_, fun τ s _ => ?_⟩
  · rw [hq τ]
    exact (mul_pos (by exact_mod_cast hn) hs).ne
  · rw [hq τ]
    rintro ⟨h0, -⟩
    exact lt_irrefl 0 h0

/-- In one scalar time coordinate, bounded affine motion has zero velocity and constant
displacement at every real epoch, including negative epochs. -/
theorem scalar_constant (a v : ℝ → ℝ) (hv : ∀ t, HasDerivAt a (v t) t)
    (ha : ∀ t, HasDerivAt v 0 t) (hb : ∃ B : ℝ, ∀ t, |a t| ≤ B) :
    ∀ t, v t = 0 ∧ a t = a 0 := by
  obtain ⟨B, hB⟩ := hb
  have hzero (t : ℝ) : v t = 0 := by
    apply Complex.ofReal_eq_zero.mp
    apply Patterns.Analysis.Spin.bounded_scalar_velocity
      (φ := fun u => (a u : ℂ)) (φ' := fun u => (v u : ℂ))
    · exact fun u => (hv u).ofReal_comp
    · exact fun u => by simpa using (ha u).ofReal_comp
    · exact ⟨B, fun u => by simpa using hB u⟩
  intro t
  have h := Patterns.Analysis.Spectra.const_of_deriv_zero_on (a := min 0 t) (b := max 0 t)
    hv (fun x _ => hzero x)
  exact ⟨hzero t, (h t ⟨min_le_right .., le_max_right ..⟩).trans
    (h 0 ⟨min_le_left .., le_max_left ..⟩).symm⟩

/-- For bidegree (p,q), the winding is q-p. The sector floor and parity follow together. -/
theorem sector_floor_parity (p q : ℕ) :
    p + q = (q - p) + (p - q) + 2 * min p q ∧
      ((p : ℤ) + q) ≡ ((q : ℤ) - p) [ZMOD 2] := by
  constructor
  · omega
  · change ((p : ℤ) + q) % 2 = ((q : ℤ) - p) % 2
    omega

/-- The proposed degree-three Δ⁺⁺ sector passes the classified parity check.
The frozen measured roster supplies no magnitude for this whole (III-33). -/
theorem degree_three_parity :
    (-1 : ℤ) ^ 3 = (-1 : ℤ) ^ (Row.rosterB .H06a).natAbs ∧
      Row.measuredTwiceSpin .H06a = none := by decide

end Lemma

namespace Closed

theorem doublet_closed : Quarks.Up.Targets.Spin.doublet_goal := by
  intro s Ω hs
  dsimp only
  simp [action, Sz, Sx, Sy, Complex.normSq_ofReal, Real.mul_self_sqrt hs,
    (Lemma.frequencies Ω).1, mul_comm Ω]

theorem coherent_shares_closed : Quarks.Up.Targets.Spin.coherent_shares_goal := by
  constructor
  · intro b
    obtain ⟨_, hQ, _, _, hz⟩ := Lemma.coherent_thirds b
    exact ⟨hQ, hz⟩
  · simp [Lemma.three_phases_cancel, action]

theorem turn_closed : Quarks.Up.Targets.Spin.turn_goal := by
  refine ⟨?_, ?_, Patterns.Analysis.Spin.doublet_fringe_values⟩
  · intro b
    funext i
    fin_cases i <;> simp [turn, scale, show 2 * π / 2 = π by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
  · intro b
    funext i
    fin_cases i <;> simp [turn, show 4 * π / 2 = 2 * π by ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I]

theorem complete_packet_closed : Quarks.Up.Targets.Spin.complete_packet_goal :=
  ⟨Lemma.packet_return, Lemma.phase_examples⟩

theorem scalar_store_closed : Quarks.Up.Targets.Spin.scalar_store_goal :=
  fun a v hv ha hb t => (Lemma.scalar_constant a v hv ha hb t).1

theorem degree_three_closed : Quarks.Up.Targets.Spin.degree_three_goal := by
  constructor
  · intro Ω
    rw [(Lemma.frequencies Ω).1, (Lemma.frequencies Ω).2]
    have h : √(15 : ℝ) = √5 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h]
    constructor <;> ring
  · have h₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h₁₅ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
    have bounds₃ : (1.73205080 : ℝ) < √3 ∧ √3 < 1.73205082 := by
      constructor <;> nlinarith [Real.sqrt_nonneg 3]
    have bounds₁₅ : (3.87298334 : ℝ) < √15 ∧ √15 < 3.87298335 := by
      constructor <;> nlinarith [Real.sqrt_nonneg 15]
    rw [abs_lt]
    constructor <;> linarith [bounds₃.1, bounds₃.2, bounds₁₅.1, bounds₁₅.2]

theorem measured_parity_closed : Quarks.Up.Targets.Spin.measured_parity_goal := by
  refine ⟨?_, ?_, ?_⟩
  · intro w j h
    cases w <;> simp_all [Row.measuredTwiceSpin, Row.rosterB]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> decide
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> decide

end Closed

end

end Quarks.Up.Spin
