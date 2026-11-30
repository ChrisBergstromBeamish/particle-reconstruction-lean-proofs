import InternalWaveSpeed.OnFile
import MinimumScale.Units
import Pilot.P.ManualLeaves

/-!
# Speed in units of C

HINT, 30 November 2026, msg_872 (passage locator, no ruling ID supplied):
"C can be the units that all speed is expressed as."
"It defines speed as a measure between "stopped" and "the fastest possible speed"."

HINT, 28 November 2026, msgs_723–725 (passage locators, no ruling ID supplied):
"There's no requirement to have frames of rest for the math to work."

V is a reading in the chosen frame. For a directed reading the sign specifies the
direction and its absolute value is the speed. The inertia clock, its energy coupling
and the directed optical dispersion enter only the theorems that name those hypotheses.
-/

namespace InternalWaveSpeed.SpeedUnit

open Real Filter Quarks.Core.Evidence
open scoped Topology

/-- The numerical coordinate in a speed unit C. Physical uses take C positive. -/
noncomputable def beta (V C : ℝ) : ℝ := V / C

/-- The unique coordinate of every signed reading. The choice of C is msg_872 (HINT). -/
theorem speed_coordinate {C : ℝ} (hC : 0 < C) (V : ℝ) :
    V = beta V C * C ∧ ∀ b : ℝ, V = b * C ↔ b = beta V C := by
  constructor
  · exact (div_mul_cancel₀ V hC.ne').symm
  · intro b
    exact eq_comm.trans (eq_div_iff hC.ne').symm

/-- Any family of reading frames, even an empty one. Zero belongs to the numerical
scale, and its reading in any given frame is zero exactly when that frame reads V = 0. -/
theorem zero_in_frame {Frame : Type*} (read : Frame → ℝ) {C : ℝ} (hC : 0 < C) :
    beta 0 C = 0 ∧ beta C C = 1 ∧ ∀ f, beta (read f) C = 0 ↔ read f = 0 := by
  simp [beta, hC.ne']

/-- A common length and time multiplier cancels in each speed and its coordinate. -/
theorem rescale_reading (x t L T : ℝ) {k : ℝ} (hk : 0 < k) :
    (k * x) / (k * t) = x / t ∧
      beta ((k * x) / (k * t)) ((k * L) / (k * T)) = beta (x / t) (L / T) := by
  simp [mul_div_mul_left, hk.ne']

/-- Every indexed Form in ruler L and tick T. This includes the zero spin frequency.
For spin, interpreting its effective radius as a physical ruler uses SIZE-S. -/
theorem form_in_units (i : Mode) {v r ω L T : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hω : 0 ≤ ω) (hL : 0 < L) (hT : 0 < T) (hForm : Dispersion i v r ω) :
    (ω * T) * (r / L) = i.factor * beta v (L / T) := by
  rw [frequency i hv hr hω hForm]
  unfold beta
  field_simp

/-- Changing ruler and tick by k re-expresses the same modal rate in either direction.
The frequency number in the new tick is kω, and dividing by the tick recovers ω. -/
theorem dispersion_rescale (i : Mode) (v ω : ℝ) {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    Dispersion i v (r / k) (k * ω) ↔ Dispersion i v r ω := by
  unfold Dispersion
  apply and_congr_right
  intro _
  rw [mul_pow, div_pow, div_div_eq_mul_div]
  constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith only [h]

/-- The pairs of MIN-1 units keep the same speed coordinate for every reading. -/
theorem unit_orbit (u : MinimumScale.Units.Triple) {s C k : ℝ}
    (hu : u.Agrees s C) (hk : 0 < k) :
    ∃ w : MinimumScale.Units.Triple, w.Agrees s C ∧ w.length = k * u.length ∧
      w.time = k * u.time ∧ w.energy = u.energy / k ∧
      ∀ V, beta V (w.length / w.time) = beta V (u.length / u.time) := by
  obtain ⟨w, hw, hL, hT, hE⟩ := MinimumScale.Units.scale_orbit u hu hk
  exact ⟨w, hw, hL, hT, hE, fun V => by rw [hw.2, hu.2]⟩

/-- Coordinates used by the frozen rows in rulers and ticks k times as large.
Rate and energy numbers acquire a factor k (fixed action unit). Historical reductions
remain expressed in their published instrument units. A mode index or gap is a count. -/
noncomputable def inUnits (k : ℝ) (θ : Theta) : Theta := { θ with
  c := fun x => match x with
    | .LQ | .aC | .LF | .aI | .aG | .RE => θ.c x - log k
    | .νC | .ΩS => θ.c x + log k
    | _ => θ.c x
  storeEnergy := fun w s => k * θ.storeEnergy w s
  binding := fun w => k * θ.binding w }

/-- The same observed intervals and totals expressed in the new units. -/
noncomputable def dataInUnits (k : ℝ) (d : Data) : Data := { d with
  window := fun s => (d.window s).map fun p => (k * p.1, k * p.2)
  restEnergy := fun w => (d.restEnergy w).map (k * ·) }

/-- Each of the seven sizes, including the effective spin radius, in the new ruler. -/
theorem sizes_in_units (θ : Theta) (s : Store) {k : ℝ} (hk : 0 < k) :
    exp (logSize (inUnits k θ) s) = exp (logSize θ s) / k := by
  have h : logSize (inUnits k θ) s = logSize θ s - log k := by
    cases s <;> simp [logSize, inUnits]
    ring
  rw [h, exp_sub, exp_log hk]

/-- Edition 1's speed-sensitive reading in its actual rad/ns units. The same integer
gap multiplies the spacing before and after a change of units. -/
theorem spacing_in_units (θ : Theta) {k : ℝ} (hk : 0 < k) :
    Obs.spacing (inUnits k θ) = k * Obs.spacing θ := by
  change π * exp (θ.c .vF - (θ.c .LF - log k)) = k * (π * exp (θ.c .vF - θ.c .LF))
  rw [sub_sub_eq_add_sub, add_sub_right_comm, exp_add, exp_log hk]
  ring

/-- Read back in the archive's original units, before comparing against any data:
the same historical values, each individual beat in rad/ns, and each whole energy. -/
theorem archive_readbacks (θ : Theta) {k : ℝ} (hk : 0 < k) :
    (∀ a, Obs.anchor a (inUnits k θ) = Obs.anchor a θ) ∧
    (∀ s, (inUnits k θ).gap s * Obs.spacing (inUnits k θ) / k = θ.gap s * Obs.spacing θ) ∧
    (∀ w, Obs.restEnergy w (inUnits k θ) / k = Obs.restEnergy w θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [anchor_readings, anchor_readings]
    cases a <;> rfl
  · intro s
    rw [spacing_in_units θ hk]
    change θ.gap s * (k * Obs.spacing θ) / k = _
    field_simp
  · intro w
    apply (div_eq_iff hk.ne').mpr
    rw [mul_comm (Obs.restEnergy w θ) k]
    simp only [Obs.restEnergy, inUnits, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring

/-- Exact equivalence for each frozen forward equation, including any supplied total.
Converting a frequency or energy back to the archive's units gives its original number. -/
theorem frozen_row_in_units (r : RowKey) (d : Data) (θ : Theta) {k : ℝ} (hk : 0 < k) :
    holds r (dataInUnits k d) (inUnits k θ) ↔ holds r d θ := by
  cases r with
  | anchor a =>
    change Obs.anchor a (inUnits k θ) = d.anchor a ↔ Obs.anchor a θ = d.anchor a
    rw [(archive_readbacks θ hk).1 a]
  | window s =>
    cases hs : d.window s with
    | none => simp [holds, dataInUnits, hs]
    | some p =>
      have hg : (inUnits k θ).gap s = θ.gap s := rfl
      simp [holds, dataInUnits, hs, hg, spacing_in_units θ hk,
        mul_left_comm (θ.gap s : ℝ) k, hk]
  | charge w => rfl
  | spin w => rfl
  | restEnergy w =>
    have he : Obs.restEnergy w (inUnits k θ) = k * Obs.restEnergy w θ := by
      rw [mul_comm k]
      exact (div_eq_iff hk.ne').mp ((archive_readbacks θ hk).2.2 w)
    cases hs : d.restEnergy w with
    | none => simp [holds, dataInUnits, hs]
    | some e =>
      have ho : (inUnits k θ).owned = θ.owned := rfl
      simp [holds, dataInUnits, hs, he, ho, hk.ne']

/-- All rows of the archive, in particular the frozen edition with four rate windows. -/
theorem frozen_agrees_in_units (d : Data) (θ : Theta) {k : ℝ} (hk : 0 < k) :
    Agrees (dataInUnits k d) (inUnits k θ) ↔ Agrees d θ :=
  forall_congr' fun r => frozen_row_in_units r d θ hk

/-- Even on the common internal speed hypothesis, every positive numerical C has an
agreeing frozen witness in the same archive units. This uses the actual edition 1 seed. -/
theorem frozen_allows_C {C : ℝ} (hC : 0 < C) :
    ∃ θ, Agrees Row.edition1 θ ∧ CommonSpeed θ ∧ exp (θ.c .C) = C :=
  ⟨seed (log C), (seed_agrees _).1, (seed_agrees _).2, exp_log hC⟩

/-- Inertia §M (2), in a form valid for reasoning about a possible endpoint.
The clock is the existing IP3 premise (IMPORT). Hq = E is the carried-energy relation
from the uniform coupling (UNTRACED). All energies H here are finite real numbers. -/
def ClockEnergy (C V E H q : ℝ) : Prop :=
  0 < C ∧ 0 ≤ q ∧ Pilot.Leaf.P5.H_ip3_clock q V C ∧ H * q = E

/-- Exact finite-energy domain on (2). Every interior speed has a finite mathematical
witness. At positive E the product Hq = E itself excludes the zero-clock endpoint. -/
theorem finite_energy_domain {C E : ℝ} (hC : 0 < C) (hE : 0 < E) (V : ℝ) :
    (∃ H q, ClockEnergy C V E H q) ↔ |beta V C| < 1 := by
  constructor
  · rintro ⟨H, q, _, _, hc, he⟩
    have hq : q ≠ 0 := by
      rintro rfl
      exact hE.ne' (by simpa using he.symm)
    change q ^ 2 = 1 - V ^ 2 / C ^ 2 at hc
    rw [← div_pow] at hc
    change |V / C| < 1
    nlinarith [sq_pos_of_ne_zero hq, sq_abs (V / C), abs_nonneg (V / C)]
  · intro hb
    have hrad : 0 < 1 - (beta V C) ^ 2 := by
      nlinarith [sq_abs (beta V C), abs_nonneg (beta V C),
        mul_pos (sub_pos.mpr hb) (by positivity : 0 < 1 + |beta V C|)]
    let q := √(1 - (beta V C) ^ 2)
    have hq : 0 < q := sqrt_pos.2 hrad
    refine ⟨E / q, q, hC, hq.le, ?_, div_mul_cancel₀ E hq.ne'⟩
    simpa [Pilot.Leaf.P5.H_ip3_clock, q, beta, div_pow] using sq_sqrt hrad.le

/-- C is the least upper bound of the nonnegative speed magnitudes admitted by
the finite-energy equations. The open endpoint is sharp at each fixed E > 0. -/
theorem finite_speed_supremum {C E : ℝ} (hC : 0 < C) (hE : 0 < E) :
    IsLUB {v : ℝ | 0 ≤ v ∧ ∃ H q, ClockEnergy C v E H q} C := by
  have hrange : {v : ℝ | 0 ≤ v ∧ ∃ H q, ClockEnergy C v E H q} = Set.Ico 0 C := by
    ext v
    change (0 ≤ v ∧ ∃ H q, ClockEnergy C v E H q) ↔ 0 ≤ v ∧ v < C
    rw [finite_energy_domain hC hE v]
    apply and_congr_right
    intro hv
    simp [beta, abs_div, abs_of_nonneg hv, abs_of_pos hC, div_lt_one hC]
  rw [hrange]
  exact isLUB_Ico hC

/-- At fixed E > 0 the actual H of (2) tends to +∞ on every approach |V/C| → 1
through finite solutions. Both signs and varying approach sequences are included. -/
theorem energy_tendsto_at_edge {ι : Type*} {l : Filter ι} {V H q : ι → ℝ} {C E : ℝ}
    (hE : 0 < E) (hbranch : ∀ᶠ x in l, ClockEnergy C (V x) E (H x) (q x))
    (hedge : Tendsto (fun x => |beta (V x) C|) l (𝓝 1)) : Tendsto H l atTop := by
  have hrad : Tendsto (fun x => 1 - |beta (V x) C| ^ 2) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hedge.pow 2)
  have hq0 : Tendsto q l (𝓝 0) := by
    apply (show Tendsto (fun x => √(1 - |beta (V x) C| ^ 2)) l (𝓝 0) by
      simpa using hrad.sqrt).congr'
    filter_upwards [hbranch] with x hx
    rw [sq_abs, beta, div_pow, ← hx.2.2.1, sqrt_sq hx.2.1]
  have hqpos : ∀ᶠ x in l, 0 < q x := by
    filter_upwards [hbranch] with x hx
    exact lt_of_le_of_ne hx.2.1 (fun hz => hE.ne' (by simpa [← hz] using hx.2.2.2.symm))
  have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hq0, hqpos⟩)
  apply (hinv.const_mul_atTop hE).congr'
  filter_upwards [hbranch, hqpos] with x hx hq
  change E * (q x)⁻¹ = H x
  rw [← div_eq_mul_inv, div_eq_iff hq.ne', hx.2.2.2]

/-- Inertia §N5. Independent tracking V and a clock comparison 0 < q < 1
fix C on the imported clock. This is the inverse for that candidate observation. -/
theorem clock_speed_inverse {C V q : ℝ} (hC : 0 < C) (hq : 0 < q) (hq1 : q < 1)
    (hc : Pilot.Leaf.P5.H_ip3_clock q V C) : C = |V| / √(1 - q ^ 2) := by
  change q ^ 2 = 1 - V ^ 2 / C ^ 2 at hc
  have hrad : 0 < 1 - q ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hq1) (by linarith : 0 < 1 + q)]
  have he : 1 - q ^ 2 = (V / C) ^ 2 := by rw [div_pow]; linarith
  apply (eq_div_iff (sqrt_pos.2 hrad).ne').mpr
  rw [he, sqrt_sq_eq_abs, abs_div, abs_of_pos hC]
  field_simp

/-- Eliminate the positive clock from both centre equations of inertia §M (2).
The positive root and the velocity read-back hold at either sign of momentum. -/
theorem centre_from_momentum {C V E H q p : ℝ} (hE : 0 < E) (hb : ClockEnergy C V E H q)
    (hP : p = E * V / (C ^ 2 * q)) : H = √(E ^ 2 + (C * p) ^ 2) ∧ V = C ^ 2 * p / H := by
  obtain ⟨hC, hq0, hc, he⟩ := hb
  have hq : 0 < q := lt_of_le_of_ne hq0 (fun hz => hE.ne' (by simpa [← hz] using he.symm))
  have hH := (eq_div_iff hq.ne').mpr he
  have hHpos : 0 < H := hH ▸ div_pos hE hq
  have hv : H * V = C ^ 2 * p := by rw [hH, hP]; field_simp
  have hclock : q ^ 2 + V ^ 2 / C ^ 2 = 1 := by
    change q ^ 2 = 1 - V ^ 2 / C ^ 2 at hc
    linarith
  have hsq : H ^ 2 = E ^ 2 + (C * p) ^ 2 := calc
    H ^ 2 = (H * q) ^ 2 + (H * V) ^ 2 / C ^ 2 := by
      rw [mul_pow, mul_pow, mul_div_assoc, ← mul_add, hclock, mul_one]
    _ = E ^ 2 + (C * p) ^ 2 := by rw [he, hv]; field_simp
  exact ⟨by rw [← hsq, sqrt_sq hHpos.le], (eq_div_iff hHpos.ne').mpr ((mul_comm V H).trans hv)⟩

/-- Inertia §M (2) and PH-E3 give H = √(E² + (C p)²), V = C²p/H on
the positive-energy sheet. Its boundary at fixed nonzero signed momentum p
has speed coordinate p/|p|, approached through E > 0. -/
theorem inertia_null_limit {C p : ℝ} (hC : 0 < C) (hp : p ≠ 0) :
    Tendsto (fun E : ℝ => beta (C ^ 2 * p / √(E ^ 2 + (C * p) ^ 2)) C)
      (𝓝[>] 0) (𝓝 (p / |p|)) := by
  have hE : Tendsto (fun E : ℝ => E) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hH : Tendsto (fun E : ℝ => √(E ^ 2 + (C * p) ^ 2)) (𝓝[>] 0) (𝓝 |C * p|) := by
    rw [← sqrt_sq_eq_abs (C * p)]
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using
      ((hE.pow 2).add (tendsto_const_nhds (x := (C * p) ^ 2))).sqrt
  have hlim : C ^ 2 * p / |C * p| / C = p / |p| := by
    rw [abs_mul, abs_of_pos hC]
    field_simp
  rw [← hlim]
  have hn := abs_ne_zero.mpr (mul_ne_zero hC.ne' hp)
  exact ((tendsto_const_nhds (x := C ^ 2 * p)).div hH hn).div_const C

/-- On the clock and energy relation at positive H, zero carried energy holds exactly at
the endpoint |β| = 1. It uses the clock's boundary q = 0, which ClockEnergy includes and
the IP3 source, stated for q > 0, does not. -/
theorem zero_store_iff_endpoint {C V E H q : ℝ} (hH : 0 < H)
    (hb : ClockEnergy C V E H q) : E = 0 ↔ |beta V C| = 1 := by
  obtain ⟨_, _, hc, he⟩ := hb
  change q ^ 2 = 1 - V ^ 2 / C ^ 2 at hc
  change E = 0 ↔ |V / C| = 1
  constructor
  · intro hE
    have hq : q = 0 := by
      rcases mul_eq_zero.mp (he.trans hE) with h | h
      · exact absurd h hH.ne'
      · exact h
    rw [hq] at hc
    have h1 : (V / C) ^ 2 = 1 := by rw [div_pow]; linarith
    rw [← Real.sqrt_sq_eq_abs, h1, Real.sqrt_one]
  · intro h1
    have h2 : (V / C) ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
    have hq2 : q ^ 2 = 0 := by rw [div_pow] at h2; linarith
    have hq : q = 0 := (pow_eq_zero_iff two_ne_zero).mp hq2
    rw [← he, hq, mul_zero]

/-- PH-E3 on a directed ray. PH-P08 gives the branch dispersion, group velocity
reads its derivative on the propagation axis, and RP premise 2 identifies c with C.
Either direction gives the unit endpoint at every occupied nonzero wavenumber. -/
theorem photon_group_speed {C c k : ℝ} (hC : 0 < C) (hmatch : c = C) (hk : k ≠ 0)
    {ω : ℝ → ℝ} (hPH : ∀ w, ω w = c * |w|) : |beta (deriv ω k) C| = 1 := by
  subst c
  rw [show ω = (fun w => C * |w|) from funext hPH]
  rcases hk.lt_or_gt with h | h
  · rw [((hasDerivAt_abs_neg h).const_mul C).deriv]
    simp [beta, hC.ne']
  · rw [((hasDerivAt_abs_pos h).const_mul C).deriv]
    simp [beta, hC.ne']

/-- The complete directed PH/WM branch. Speed comes from PH-E3; each nonnegative
co-moving store vanishes by SPEED-1's photon_empty on the WM MS-P3 comparison. -/
theorem photon_endpoint {C c k p H : ℝ} (hC : 0 < C) (hmatch : c = C) (hk : k ≠ 0)
    {ω : ℝ → ℝ} (hPH : ∀ w, ω w = c * |w|) (hH : 0 < H) (hRay : H = c * |p|)
    (e : Store → ℝ) (he : ∀ s, 0 ≤ e s) (hWM : ∀ s, e s ^ 2 ≤ H ^ 2 - (C * |p|) ^ 2) :
    p ≠ 0 ∧ |beta (deriv ω k) C| = 1 ∧ ∀ s, e s = 0 := by
  refine ⟨?_, photon_group_speed hC hmatch hk hPH, ?_⟩
  · rintro rfl
    simp [hH.ne'] at hRay
  · exact fun s => photon_empty (hmatch ▸ hRay) (he s) (hWM s)

/-- The three positive unit coordinates and the speed of every reading in those units.
The registered vibration may supply a length, period, or known-action pure-mode energy
with a known positive factor. MIN-1 proves the inverse and uniqueness in all channels. -/
theorem units_from_vibration (r : MinimumScale.Units.Reading) {s C f y : ℝ}
    (hs : 0 < s) (hC : 0 < C) (hf : 0 < f) (hy : 0 < y) :
    ∃! u : MinimumScale.Units.Triple, u.Agrees s C ∧ y = f * r.value u ∧
      u.length = r.size s C f y ∧ u.time = u.length / C ∧ u.energy = s * C / u.length ∧
      ∀ V, V = beta V C * (u.length / u.time) := by
  obtain ⟨u, ⟨hu, hread⟩, huniq⟩ := MinimumScale.Units.three_anchors r hs hC hf hy
  have hclass := (MinimumScale.Units.classify u hs hC).mp hu
  refine ⟨u, ⟨hu, hread, MinimumScale.Units.reading_inverse r u hu hf hread,
    congrArg MinimumScale.Units.Triple.time hclass,
    congrArg MinimumScale.Units.Triple.energy hclass, ?_⟩, ?_⟩
  · intro V
    rw [hu.2]
    exact (speed_coordinate hC V).1
  · intro w hw
    exact huniq w ⟨hw.1, hw.2.1⟩

/-- For the finite positive-store branch or the directed optical branch, express
the speed magnitude as b C, with its unique coordinate b in the closed unit interval. -/
theorem whole_speed_in_units {V C : ℝ} (hC : 0 < C)
    (hwhole : (∃ E H q, 0 < E ∧ ClockEnergy C V E H q) ∨
      ∃ (c k : ℝ) (ω : ℝ → ℝ), c = C ∧ k ≠ 0 ∧ (∀ w, ω w = c * |w|) ∧ V = deriv ω k) :
    |beta V C| ∈ Set.Icc 0 1 ∧ |V| = |beta V C| * C := by
  refine ⟨⟨abs_nonneg _, ?_⟩, ?_⟩
  · rcases hwhole with ⟨E, H, q, hE, hb⟩ | ⟨c, k, ω, hc, hk, hω, rfl⟩
    · exact ((finite_energy_domain hC hE V).mp ⟨H, q, hb⟩).le
    · exact (photon_group_speed hC hc hk hω).le
  · simpa [abs_mul, abs_of_pos hC] using congrArg abs (speed_coordinate hC V).1

end InternalWaveSpeed.SpeedUnit
