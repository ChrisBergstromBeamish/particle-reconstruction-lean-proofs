import MinimumScale.Fundamental

/-!
# What would fix the internal speeds at C?

HINT, 30 November 2026, msg_878 (passage locator, no ruling ID supplied):
"Two notes... I don't think an electric wave can travel independently."
"Also, if it's travelling in an internal dimension/space, it's possibly and probably fine."
"We can also look at what would fix the wave speed at C and not 2C."
"I don't think GR specifically requires C for internal dimensions, just m3,1."

HINT, msg_860:
"My intuition is that the wave is vibrating at a speed of C, but this is just a guess."
HINT, msg_872: "C can be the units that all speed is expressed as."

Each index describes a component of the same tagged whole. The internal speed is a
coefficient in its own metric length and clock units. General relativity concerns M³,¹
and makes no statement about the internal spaces (msg_878). Its local premise on M³,¹,
one invariant speed C (local special relativity, IMPORT), enters at two named places:
the IP3 clock of part C, and the external coefficient C² of part B's product symbol.
-/

namespace InternalWaveSpeed.SpeedFix

open Real MinimumScale.Fundamental Quarks.Core.Evidence Quarks.Core.Types.Common

/-- The store whose spatial operator supplies this index. -/
def space : Mode → Store
  | .electric _ => .electric
  | .colour _ => .colour
  | .flavour _ => .flavour
  | .spin _ => .spin
  | .inertia _ => .inertia
  | .gravity _ _ => .gravCoupling
  | .chargeCoupling _ => .chargeCoupling

/-- Both instruments refer to one tag in the theorem. The size is taken on the
indexed space, and the angular frequency uses the clock of that space. -/
structure Readings (W : Type*) where
  size : W → Store → ℝ
  omega : W → Mode → ℝ

/-- The candidate anchor, rule 10's second kind. This equivalence gives both the
inverse and the existence and uniqueness of a positive speed for positive data. -/
theorem tagged_pair_iff {W : Type*} (y : Readings W) (w : W) (i : Mode)
    (hd : i.domain) (hf : 0 < i.factor) (hr : 0 < y.size w (space i))
    (hω : 0 < y.omega w i) (v : ℝ) :
    (0 < v ∧ Dispersion i v (y.size w (space i)) (y.omega w i)) ↔
      v = y.size w (space i) * y.omega w i / i.factor := by
  constructor
  · rintro ⟨hv, hform⟩
    simpa only [mul_comm (y.size w (space i))] using
      (indexed_inverses i hv hr hω hf hform (v := v) (C := v) rfl).2
  · rintro rfl
    refine ⟨div_pos (mul_pos hr hω) hf, hd, ?_⟩
    rw [← factor_sq i hd]
    field_simp

/-- For either fixed-end segment the divisor is nπ. On the periodic inertia and
free charge-coupling circles it is the positive harmonic h. -/
theorem line_and_circle_inverses {W : Type*} (y : Readings W) (w : W) (n : ℕ+)
    (i : Mode) (hi : i = .electric n ∨ i = .flavour n ∨
      i = .inertia n ∨ i = .chargeCoupling n) (hr : 0 < y.size w (space i))
    (hω : 0 < y.omega w i) (v : ℝ) :
    (0 < v ∧ Dispersion i v (y.size w (space i)) (y.omega w i)) ↔
      v = y.size w (space i) * y.omega w i /
        (if space i = .electric ∨ space i = .flavour then (n : ℝ) * π else (n : ℝ)) := by
  rcases hi with rfl | rfl | rfl | rfl <;>
    simpa [space, Mode.factor] using
      tagged_pair_iff y w _ (by trivial) (by dsimp [Mode.factor]; positivity) hr hω v

/-- The measured product has two distinct predicted values at C and 2C. -/
theorem pair_tests {r ω f v C : ℝ} (hf : 0 < f) (hC : 0 < C) (hv : v = r * ω / f) :
    (v = C ↔ r * ω = f * C) ∧ (v = 2 * C ↔ r * ω = f * (2 * C)) ∧
      ¬ (v = C ∧ v = 2 * C) := by
  have test (z : ℝ) : v = z ↔ r * ω = f * z := by rw [hv, div_eq_iff hf.ne', mul_comm z f]
  exact ⟨test C, test (2 * C), fun ⟨h₁, h₂⟩ => by linarith⟩

/-- Rectangular uncertainty enclosure on a known positive mode factor. -/
theorem pair_bounds {r ω f v r₀ r₁ ω₀ ω₁ : ℝ} (hf : 0 < f) (hr₀ : 0 ≤ r₀)
    (hω₀ : 0 ≤ ω₀) (hr : r ∈ Set.Icc r₀ r₁) (hω : ω ∈ Set.Icc ω₀ ω₁)
    (hv : v = r * ω / f) : v ∈ Set.Icc (r₀ * ω₀ / f) (r₁ * ω₁ / f) := by
  subst v
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul hr.1 hω.1 hω₀ (hr₀.trans hr.1)) hf.le,
    div_le_div_of_nonneg_right
      (mul_le_mul hr.2 hω.2 (hω₀.trans hω.1) (hr₀.trans (hr.1.trans hr.2))) hf.le⟩

/-- Joint dilation of a speed and its size leaves every Form's frequency relation
unchanged. At fixed rulers this is the same change as rescaling the internal ruler. -/
theorem dispersion_dilate (i : Mode) (v r ω : ℝ) {d : ℝ} (hd : 0 < d) :
    Dispersion i (d * v) (d * r) ω ↔ Dispersion i v r ω := by
  unfold Dispersion
  apply and_congr_right
  intro _
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
  rw [mul_pow, mul_pow, mul_assoc, mul_div_mul_left _ _ hd2]

/-- Any premise on the indexed own-clock frequencies alone, together with the Forms,
holds again at twice every speed and twice every size. -/
theorem frequency_premise_not_forcing (P : (Mode → ℝ) → Prop) (ω : Mode → ℝ) (hP : P ω)
    (v r : Store → ℝ)
    (hForm : ∀ i : Mode, i.domain → Dispersion i (v (space i)) (r (space i)) (ω i)) :
    P ω ∧ ∀ i : Mode, i.domain →
      Dispersion i (2 * v (space i)) (2 * r (space i)) (ω i) :=
  ⟨hP, fun i hi => (dispersion_dilate i _ _ _ (by norm_num)).2 (hForm i hi)⟩

/-! ## The evidence in its original units

Edition 1 reads historical anchors, flavour beat windows, whole charges, spins and
eligible totals (none entered). Its 24 candidate channels are a separate type. On
spin the file contains Ω_S. We extend it by an independently variable log radius
for testing SIZE-S, v_S = a_S Ω_S (UNTRACED as a physical metric reading).
-/

structure Extension where
  ledger : Theta
  spinLogRadius : ℝ

noncomputable def Extension.radius (p : Extension) (s : Store) : ℝ :=
  exp (if s = .spin then p.spinLogRadius else logSize p.ledger s)

noncomputable def Extension.speed (p : Extension) : Store → ℝ
  | .electric => exp (p.ledger.c .vQ)
  | .colour => exp (p.ledger.c .aC + p.ledger.c .νC)
  | .flavour => exp (p.ledger.c .vF)
  | .spin => exp (p.spinLogRadius + p.ledger.c .ΩS)
  | .inertia => exp (p.ledger.c .vI)
  | .gravCoupling => exp (p.ledger.c .vG)
  | .chargeCoupling => exp (p.ledger.c .cE)

/-- A subclass of allowed preparations with a shared metric on each space.
Non-identification already on this subclass supplies witnesses for the ledger. -/
noncomputable def Extension.readings (p : Extension) : Readings Whole where
  size _ := p.radius
  omega _ i := i.factor * p.speed (space i) / p.radius (space i)

def OnFile (C : ℝ) (p : Extension) : Prop :=
  Agrees Row.edition1 p.ledger ∧ exp (p.ledger.c .C) = C

/-- Change metric sizes and characteristic speeds in fixed units. The colour and
spin rate constants and the clock speed C keep their original values. -/
noncomputable def Extension.dilate (p : Extension) (d : ℝ) : Extension :=
  let shift : Const → ℝ
    | .LQ | .vQ | .aC | .LF | .vF | .aI | .vI | .aG | .vG | .RE | .cE => log d
    | _ => 0
  ⟨moveLogs p.ledger shift, p.spinLogRadius + log d⟩

theorem dilate_onFile {C : ℝ} {p : Extension} (hp : OnFile C p) (d : ℝ) :
    OnFile C (p.dilate d) := by
  refine ⟨move_logs_agrees hp.1 _ rfl rfl rfl rfl, ?_⟩
  simpa [Extension.dilate, moveLogs] using hp.2

theorem dilate_readings (p : Extension) {d : ℝ} (hd : 0 < d) :
    (∀ s, (p.dilate d).radius s = d * p.radius s ∧
      (p.dilate d).speed s = d * p.speed s) ∧
    (p.dilate d).readings.omega = p.readings.omega := by
  have h (s : Store) : (p.dilate d).radius s = d * p.radius s ∧
      (p.dilate d).speed s = d * p.speed s := by
    cases s <;> simp [Extension.radius, Extension.speed, Extension.dilate, moveLogs, logSize,
      exp_add, exp_log hd, mul_comm, mul_assoc]
  refine ⟨h, ?_⟩
  funext w i
  change i.factor * (p.dilate d).speed _ / (p.dilate d).radius _ = _
  rw [(h _).1, (h _).2, mul_left_comm, mul_div_mul_left _ _ hd.ne']
  rfl

/-- Even after specifying the entire spectrum, the metric size of the tested
mode can take any positive value. This also tests finite experimental intervals. -/
theorem onFile_any_tagged_size {C : ℝ} {p : Extension} (hp : OnFile C p)
    (w : Whole) (i : Mode) {r : ℝ} (hr : 0 < r) :
    ∃ z, OnFile C z ∧ z.readings.omega = p.readings.omega ∧ z.readings.size w (space i) = r := by
  have hbase : 0 < p.radius (space i) := exp_pos _
  let d := r / p.radius (space i)
  obtain ⟨hgeo, hω⟩ := dilate_readings p (show 0 < d from div_pos hr hbase)
  exact ⟨p.dilate d, dilate_onFile hp d, hω,
    ((hgeo (space i)).1).trans (div_mul_cancel₀ r hbase.ne')⟩

theorem onFile_no_tagged_pair {C : ℝ} (hC : 0 < C) (w : Whole) (i : Mode) (r ω : ℝ) :
    ¬ Forced (OnFile C) (fun p => p.readings.size w (space i) = r ∧ p.readings.omega w i = ω) := by
  let p : Extension := ⟨seed (log C), 0⟩
  have hp : OnFile C p := ⟨(seed_agrees _).1, exp_log hC⟩
  intro fixed
  have h := ((fixed (p.dilate 2) (dilate_onFile hp 2)).1).trans (fixed p hp).1.symm
  change (p.dilate 2).radius (space i) = p.radius (space i) at h
  rw [((dilate_readings p (by norm_num : (0 : ℝ) < 2)).1 _).1] at h
  have hr : 0 < p.radius (space i) := exp_pos _
  linarith

/-! ## The principal part of the whole wave equation

In local metric rulers, k gives the three external covector components and l_s the
norm along each internal block. The symbol is that of ∂²_t minus the weighted
spatial Laplacians. Evaluating coefficients on a basis covector is an operation
on the operator on the product. It requires no separately travelling component.
-/

/-- The candidate symbol. Its external block τ² − C²|k|² is the local light cone of M³,¹
(PRODUCT-EXT: local special relativity, general relativity's local premise, IMPORT; on a
product mode it carries the IP3 clock, `external_block_gives_clock`). -/
noncomputable def symbol (C : ℝ) (v : Store → ℝ) (τ : ℝ)
    (k : Fin 3 → ℝ) (l : Store → ℝ) : ℝ :=
  τ ^ 2 - (C ^ 2 * (∑ j, k j ^ 2) + ∑ s, v s ^ 2 * l s ^ 2)

/-- UNTRACED Geometry premise (PRODUCT-ISO), this unit's, not general relativity's.
One normalized second-order principal part with a single spatial coefficient in
independently registered product metric units. Its time is the common clock in which
the internal coefficients are compared. -/
def OneSpeedProduct (C : ℝ) (v : Store → ℝ) : Prop :=
  ∃ A : ℝ, ∀ τ k l, symbol C v τ k l =
    τ ^ 2 - A * ((∑ j, k j ^ 2) + ∑ s, l s ^ 2)

theorem one_speed_product_iff {C : ℝ} (hC : 0 < C) (v : Store → ℝ) (hv : ∀ s, 0 < v s) :
    OneSpeedProduct C v ↔ ∀ s, v s = C := by
  classical
  constructor
  · rintro ⟨A, h⟩ s
    have he := h 0 (fun j => if j = 0 then 1 else 0) (fun _ => 0)
    have hi := h 0 (fun _ => 0) (fun t => if t = s then 1 else 0)
    simp [symbol, ite_pow, mul_ite] at he hi
    have hs : v s ^ 2 = C ^ 2 := hi.trans he.symm
    simpa [Real.sqrt_sq (hv s).le, Real.sqrt_sq hC.le] using congrArg Real.sqrt hs
  · intro h
    exact ⟨C ^ 2, fun τ k l => by simp [symbol, h, Finset.mul_sum, mul_add]⟩

/-- The proposed whole-particle equation in a product chart, with each unit-metric
internal Laplacian supplied by its Geometry. Each derivative acts on the same ψ
with the other coordinates fixed. The symbol premise identifies the operator
in those rulers independently of the values taken by any one solution. `lap` is an
input. `whole_equation_forces` uses only the symbol conjunct; the equation conjunct
alone forces nothing (`pde_conjunct_idle`). -/
def WholeWaveEquation {K : Store → Type*} (C : ℝ) (v : Store → ℝ)
    (lap : (s : Store) → (K s → ℝ) → K s → ℝ)
    (ψ : ℝ → (Fin 3 → ℝ) → ((s : Store) → K s) → ℝ) : Prop :=
  OneSpeedProduct C v ∧ ∀ t x u,
    iteratedDeriv 2 (fun t' => ψ t' x u) t =
      C ^ 2 * (∑ j, iteratedDeriv 2 (fun z => ψ t (Function.update x j z) u) (x j)) +
      ∑ s, v s ^ 2 * lap s (fun z => ψ t x (Function.update u s z)) (u s)

theorem whole_equation_forces {K : Store → Type*} {C : ℝ} {v : Store → ℝ}
    {lap : (s : Store) → (K s → ℝ) → K s → ℝ}
    {ψ : ℝ → (Fin 3 → ℝ) → ((s : Store) → K s) → ℝ}
    (hC : 0 < C) (hv : ∀ s, 0 < v s) (h : WholeWaveEquation C v lap ψ) :
    ∀ s, v s = C := (one_speed_product_iff hC v hv).mp h.1

/-- At zero external covector the symbol vanishes exactly at the quadrature sum of the
internal rates: on a product of modes, one per space, one rest frequency. -/
theorem product_mode_rest_frequency (C : ℝ) (v l : Store → ℝ) (τ : ℝ) :
    symbol C v τ (fun _ => 0) l = 0 ↔ τ ^ 2 = ∑ s, (v s * l s) ^ 2 := by
  simp only [symbol, mul_pow]
  simp [sub_eq_zero]

/-- Weak Geometry comparison: the separated equation holds on every registered
index of the whole, with each space's own coefficient. -/
def SeparateForms (v r : Store → ℝ) (ω : Mode → ℝ) : Prop :=
  (∀ s, 0 < v s ∧ 0 < r s) ∧ ∀ i : Mode, i.domain →
    0 ≤ ω i ∧ Dispersion i (v (space i)) (r (space i)) (ω i)

/-- The proposed tagged readings in the ledger witnesses solve each actual Form. -/
theorem ledger_forms (p : Extension) (w : Whole) :
    SeparateForms p.speed p.radius (p.readings.omega w) := by
  have hv (s : Store) : 0 < p.speed s := by cases s <;> exact exp_pos _
  refine ⟨fun s => ⟨hv s, exp_pos _⟩, fun i hi => ⟨?_, hi, ?_⟩⟩
  · exact div_nonneg (mul_nonneg (factor_nonneg i) (hv _).le) (exp_pos _).le
  · change (i.factor * p.speed _ / p.radius _) ^ 2 = _
    rw [div_pow, mul_pow, factor_sq i hi, mul_comm]

/-- At the same prescribed C in archive units, even the full indexed frequencies
of all tags can coincide at C and 2C on every space. -/
theorem ledger_two_speeds {C : ℝ} (hC : 0 < C) :
    ∃ p z, OnFile C p ∧ OnFile C z ∧ p.readings.omega = z.readings.omega ∧
      ∀ s, p.speed s = C ∧ z.speed s = 2 * C ∧ z.radius s = 2 * p.radius s := by
  let p : Extension := ⟨seed (log C), 0⟩
  have hp : OnFile C p := ⟨(seed_agrees _).1, exp_log hC⟩
  have hs (s : Store) : p.speed s = C := by cases s <;> simp [p, Extension.speed, seed, exp_log hC]
  obtain ⟨hd, hω⟩ := dilate_readings p (by norm_num : (0 : ℝ) < 2)
  exact ⟨p, p.dilate 2, hp, dilate_onFile hp 2, hω.symm,
    fun s => ⟨hs s, (hd s).2.trans (by rw [hs s]), (hd s).1⟩⟩

/-- Arbitrary positive directional speeds are possible even with exactly the
same full indexed spectrum, including the signed seam and zero spin mode. -/
theorem separate_forms_any_speed (v : Store → ℝ) (hv : ∀ s, 0 < v s) :
    SeparateForms v v Mode.factor := by
  refine ⟨fun s => ⟨hv s, hv s⟩, fun i hi => ⟨factor_nonneg i, hi, ?_⟩⟩
  rw [factor_sq i hi]
  field_simp [(hv (space i)).ne']

def electricDouble (C : ℝ) (s : Store) : ℝ := if s = .electric then 2 * C else C

theorem separate_forms_not_forced {C : ℝ} (hC : 0 < C) :
    SeparateForms (fun _ => C) (fun _ => C) Mode.factor ∧
    SeparateForms (electricDouble C) (electricDouble C) Mode.factor ∧
    ¬ OneSpeedProduct C (electricDouble C) := by
  have hp (s : Store) : 0 < electricDouble C s := by
    unfold electricDouble
    split <;> positivity
  refine ⟨separate_forms_any_speed _ (fun _ => hC), separate_forms_any_speed _ hp, ?_⟩
  intro h
  have he := (one_speed_product_iff hC _ hp).mp h .electric
  simp [electricDouble] at he
  linarith

/-- The equation conjunct of `WholeWaveEquation` alone is idle: the zero wave satisfies it
at electric coefficient 2C, where `OneSpeedProduct` fails. -/
theorem pde_conjunct_idle {K : Store → Type*} {C : ℝ} (hC : 0 < C)
    (lap : (s : Store) → (K s → ℝ) → K s → ℝ) (hlin : ∀ s z, lap s (fun _ => 0) z = 0) :
    (∀ (t : ℝ) (x : Fin 3 → ℝ) (u : (s : Store) → K s),
      iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) t =
        C ^ 2 * (∑ j : Fin 3, iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) (x j)) +
        ∑ s, electricDouble C s ^ 2 * lap s (fun _ => (0 : ℝ)) (u s)) ∧
    ¬ OneSpeedProduct C (electricDouble C) := by
  refine ⟨fun t x u => ?_, (separate_forms_not_forced hC).2.2⟩
  simp [hlin]

/-! ## The moving inertia wave

Inertia/Patterns.md §M (1)–(2), §N5. Take the n = 1 component on the circle and
the specified carried rest energy on the centre clock. TRIP-1 gives the closing
conditional on which turn is physical. Here its lowest one-unit branch reads
E/ω = s. IP1/IP2/IP4 and the uniform IP3 coupling are UNTRACED; the local
IP3 clock is IMPORT from special relativity on M³,¹. The store coefficient κ
and the centre response E/C² have different definitions and units.
-/

structure InertiaReadings where
  ownRate : ℝ
  labRate : ℝ
  amplitude : ℝ
  restEnergy : ℝ
  inertia : ℝ
  movingEnergy : ℝ
  momentum : ℝ
  clock : ℝ

/-- The equations tested on the carried preparation. The two energies are in the
respective clock conventions of the source. P is the signed centre momentum. -/
structure MovingInertia (C V s κ v a : ℝ) (y : InertiaReadings) : Prop where
  speed_pos : 0 < v
  radius_pos : 0 < a
  rate_pos : 0 < y.ownRate
  form : Dispersion (.inertia 1) v a y.ownRate
  firstUnit : y.restEnergy / y.ownRate = s
  store : κ * y.ownRate ^ 2 * y.amplitude ^ 2 / 2 = y.restEnergy
  clock_pos : 0 < y.clock
  clockEnergy : SpeedUnit.ClockEnergy C V y.restEnergy y.movingEnergy y.clock
  ticking : y.labRate = y.clock * y.ownRate
  response : y.inertia = y.restEnergy / C ^ 2
  centreMomentum : y.momentum = y.restEnergy * V / (C ^ 2 * y.clock)

/-- The carried phase satisfies the moving energy–momentum identity along the
centre. Eliminating q also gives the positive energy and the velocity read-back. -/
theorem moving_consistency {C V s κ v a : ℝ} {y : InertiaReadings} (hs : 0 < s)
    (h : MovingInertia C V s κ v a y) :
    y.restEnergy = s * y.ownRate ∧
    y.movingEnergy - y.momentum * V = s * y.labRate ∧
    y.movingEnergy = √(y.restEnergy ^ 2 + (C * y.momentum) ^ 2) ∧
    V = C ^ 2 * y.momentum / y.movingEnergy := by
  have hE := (div_eq_iff h.rate_pos.ne').mp h.firstUnit
  have hC := h.clockEnergy.1
  have hc := h.clockEnergy.2.2.1
  change y.clock ^ 2 = 1 - V ^ 2 / C ^ 2 at hc
  have he := h.clockEnergy.2.2.2
  have hp := h.centreMomentum
  have hH : y.movingEnergy * V = C ^ 2 * y.momentum := by
    rw [hp, ← he]
    field_simp [h.clock_pos.ne']
  refine ⟨hE, ?_, SpeedUnit.centre_from_momentum (hE ▸ mul_pos hs h.rate_pos)
    h.clockEnergy hp⟩
  calc
    y.movingEnergy - y.momentum * V = y.movingEnergy * (1 - V ^ 2 / C ^ 2) := by
      field_simp
      linear_combination V * hH
    _ = s * y.labRate := by
      rw [← hc, h.ticking, pow_two, ← mul_assoc, he, hE]
      ring

/-- Every positive internal speed has the very same nonzero energy, amplitude,
own and lab frequency, inertia, momentum and moving energy at this prescribed V. -/
theorem moving_family {C V s κ ω : ℝ} (hC : 0 < C) (hs : 0 < s) (hκ : 0 < κ)
    (hω : 0 < ω) (hV : |SpeedUnit.beta V C| < 1) :
    ∃ y : InertiaReadings, y.ownRate = ω ∧
      ∀ v : ℝ, 0 < v → MovingInertia C V s κ v (v / ω) y := by
  have hE := mul_pos hs hω
  obtain ⟨H, q, hc⟩ := (SpeedUnit.finite_energy_domain hC hE V).2 hV
  have hq : 0 < q := lt_of_le_of_ne hc.2.1 (fun hz => hE.ne' (by simpa [← hz] using hc.2.2.2.symm))
  obtain ⟨A, hA⟩ := ground_amplitude hκ hω hs.le
  refine ⟨⟨ω, q * ω, A, s * ω, s * ω / C ^ 2, H, s * ω * V / (C ^ 2 * q), q⟩, rfl, ?_⟩
  intro v hv
  refine ⟨hv, div_pos hv hω, hω, ⟨trivial, ?_⟩, ?_, hA, hq, hc, rfl, rfl, rfl⟩
  · change ω ^ 2 = v ^ 2 * (1 : ℝ) ^ 2 / (v / ω) ^ 2
    field_simp
  · exact mul_div_cancel_right₀ s hω.ne'

theorem moving_two_speeds {C V s κ ω : ℝ} (hC : 0 < C) (hs : 0 < s) (hκ : 0 < κ)
    (hω : 0 < ω) (hV : |SpeedUnit.beta V C| < 1) :
    ∃ y, MovingInertia C V s κ C (C / ω) y ∧
      MovingInertia C V s κ (2 * C) (2 * C / ω) y ∧ 2 * C ≠ C := by
  obtain ⟨y, _, family⟩ := moving_family hC hs hκ hω hV
  exact ⟨y, family _ hC, family _ (by positivity), by linarith⟩

/-- If the rest of this same whole contributes an identified net B on the same
uniform clock, use the whole's external energy and momentum. Its inertia-store
term in H_total − P_total V stays s times the internal laboratory phase rate.
On a whole with B ≠ 0 the one-unit closing extends TRIP-1's TRIP-DOMAIN for an
isolated wave (UNTRACED) to the inertia store inside the whole. -/
theorem whole_centre_account {C V s κ v a : ℝ} {y : InertiaReadings}
    (h : MovingInertia C V s κ v a y) (hs : 0 < s) (B : ℝ) :
    let H := (y.restEnergy + B) / y.clock
    let P := (y.restEnergy + B) * V / (C ^ 2 * y.clock)
    H * y.clock = y.restEnergy + B ∧ H - P * V = s * y.labRate + B * y.clock := by
  dsimp only
  have hC := h.clockEnergy.1
  have hq := h.clock_pos
  have hc := h.clockEnergy.2.2.1
  change y.clock ^ 2 = 1 - V ^ 2 / C ^ 2 at hc
  have he : y.movingEnergy = y.restEnergy / y.clock :=
    (eq_div_iff hq.ne').mpr h.clockEnergy.2.2.2
  have hbase := (moving_consistency hs h).2.1
  rw [he, h.centreMomentum] at hbase
  refine ⟨div_mul_cancel₀ _ hq.ne', ?_⟩
  have hb : B / y.clock - B * V / (C ^ 2 * y.clock) * V = B * y.clock := by
    field_simp at hc ⊢
    linear_combination -B * hc
  linear_combination (norm := ring) hbase + hb

/-- The external block of the product symbol on a product mode exp(i(kx − Ωt))·φ with
Ω² = C²k² + w², w > 0: group velocity V = C²k/Ω and clock q = w/Ω give the IP3 clock and
the centre equations of inertia §M (2), H = sΩ, P = sk, E = sw, at any internal
coefficient. -/
theorem external_block_gives_clock {C k Ω w s : ℝ} (hC : 0 < C) (hΩ : 0 < Ω) (hw : 0 < w)
    (hdisp : Ω ^ 2 = C ^ 2 * k ^ 2 + w ^ 2) :
    (w / Ω) ^ 2 = 1 - (C ^ 2 * k / Ω) ^ 2 / C ^ 2 ∧
    Ω - k * (C ^ 2 * k / Ω) = (w / Ω) * w ∧
    (s * Ω) * (w / Ω) = s * w ∧
    s * k = (s * w) * (C ^ 2 * k / Ω) / (C ^ 2 * (w / Ω)) ∧
    s * Ω - (s * k) * (C ^ 2 * k / Ω) = s * ((w / Ω) * w) := by
  have hC0 : C ≠ 0 := hC.ne'
  have hΩ0 : Ω ≠ 0 := hΩ.ne'
  have hw0 : w ≠ 0 := hw.ne'
  have h1 : (w / Ω) ^ 2 = 1 - (C ^ 2 * k / Ω) ^ 2 / C ^ 2 := by
    field_simp
    linear_combination (-1 : ℝ) * hdisp
  have h2 : Ω - k * (C ^ 2 * k / Ω) = (w / Ω) * w := by
    field_simp
    linear_combination hdisp
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · rw [← h2]
    ring

/-! ## One Collapse acting on all times

HINT, msg_714, 28 November 2026, work/I-03.md, “The author’s setup”:
"Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension"

HINT, msg_871, 30 November 2026:
"The collapse happens on either (a) every space, or (b) every dimension."
"Finally, remember that it happens in all times as well. This is how motion is carried to the next frame (t+1). When we collapse at t, we also collapse at t+1, t-1, etc."

Explicit input: work/I-03.md, 28 November, agreed edition pinned by QS-01 §7.
I03-TIME: on the CE point apparatus (COL-P08–P16, C-LIFT, C-DOMAIN and the CE
preparation) the common-time update is conditionally constructed. Each
uncompensated jump in an energy or momentum account requires compensation at its
own time unless carried by continuous exchange. Universal necessity stops at (T):
balanced intermediates and changes invisible to the totals.
I03-SPACE: on CE/DY, the separately typed component maps with a permitted
correlated outcome are conditionally constructed on GEO-E06, LT-P04–P09, FC57
and COL-P17, with the initiating premises on their respective domains. Universal
necessity stops at (S): equal totals leave support and component maps undetermined.

The following is an explicit kinematic realization on a permitted outcome.
The all-times extension and the common clock are UNTRACED physical readings of the
hints. A phase is unwrapped and indexed by its space. A single selection at T
acts on the entire trace on each space. The phase origins may be correlated.
-/

structure PhaseHistory {ι : Type*} (s : ι) where
  phase : ℝ → ℝ

/-- Unit complex phase on the selected normalized spatial mode. This gives an
occupied modal coefficient at every time in the two history witnesses. -/
noncomputable def PhaseHistory.coefficient {ι : Type*} {s : ι} (h : PhaseHistory s) (t : ℝ) : ℂ :=
  Complex.exp ((-(h.phase t) : ℝ) * Complex.I)

theorem coefficient_norm {ι : Type*} {s : ι} (h : PhaseHistory s) (t : ℝ) :
    ‖h.coefficient t‖ = 1 := by rw [PhaseHistory.coefficient, Complex.norm_exp]; simp

structure History (ι : Type*) where
  centre : ℝ → ℝ
  sector : (j : ι) → PhaseHistory j

/-- Coordinates selected jointly at the event time. The admissible subset can
impose arbitrary correlations between its components. -/
structure Outcome (ι : Type*) where
  centre : ℝ
  phase : ι → ℝ

/-- The separate component map keeps all phase increments and sets its origin at T. -/
def PhaseHistory.atOutcome {ι : Type*} {s : ι} (h : PhaseHistory s) (T b : ℝ) : PhaseHistory s :=
  ⟨fun t => b + (h.phase t - h.phase T)⟩

def History.atOutcome {ι : Type*} (h : History ι) (T : ℝ) (o : Outcome ι) : History ι where
  centre t := o.centre + (h.centre t - h.centre T)
  sector s := (h.sector s).atOutcome T (o.phase s)

def SupportedUpdate {ι : Type*} (allowed : Set (Outcome ι)) (T : ℝ) (h h' : History ι) : Prop :=
  ∃ o ∈ allowed, h' = h.atOutcome T o

def KeepsStep {ι : Type*} (h : History ι) (V q : ℝ) (ω : ι → ℝ) : Prop :=
  (∀ t dt, h.centre (t + dt) - h.centre t = V * dt) ∧
  ∀ s t dt, (h.sector s).phase (t + dt) - (h.sector s).phase t = ω s * (q * dt)

/-- At T the entire selected outcome is realized. All increments, including
both signs of dt, survive the update on all times. -/
theorem update_keeps_step {ι : Type*} {h : History ι} {V q : ℝ} {ω : ι → ℝ} (hs : KeepsStep h V q ω)
    (T : ℝ) (o : Outcome ι) :
    (h.atOutcome T o).centre T = o.centre ∧
    (∀ s, ((h.atOutcome T o).sector s).phase T = o.phase s) ∧
    KeepsStep (h.atOutcome T o) V q ω := by
  refine ⟨by simp [History.atOutcome], fun _ => by simp [History.atOutcome, PhaseHistory.atOutcome],
    fun t dt => ?_, fun s t dt => ?_⟩
  · change _ + (_ - _) - (_ + (_ - _)) = _
    linarith only [hs.1 t dt]
  · change _ + (_ - _) - (_ + (_ - _)) = _
    linarith only [hs.2 s t dt]

/-- One occupied index from every Form, with the spin doublet and zero tide. -/
def firstMode : Store → Mode
  | .electric => .electric 1
  | .colour => .colour 0
  | .flavour => .flavour 1
  | .spin => .spin 1
  | .inertia => .inertia 1
  | .gravCoupling => .gravity 1 1
  | .chargeCoupling => .chargeCoupling 1

/-- Equal own-clock frequency on the seven chosen modes, a stronger test than
sharing the same centre clock. The seven radii are in their metric rulers. -/
def SameFrequency (v r : Store → ℝ) (ω : ℝ) : Prop :=
  ∀ s, 0 < v s ∧ 0 < r s ∧ Dispersion (firstMode s) (v s) (r s) ω

theorem same_frequency_any_speed (v : Store → ℝ) (hv : ∀ s, 0 < v s) {ω : ℝ} (hω : 0 < ω) :
    SameFrequency v (fun s => (firstMode s).factor * v s / ω) ω := by
  intro s
  have hi : (firstMode s).domain := by cases s <;> norm_num [firstMode, Mode.domain]
  have hf : 0 < (firstMode s).factor := by
    cases s <;> norm_num [firstMode, Mode.factor] <;> positivity
  refine ⟨hv s, div_pos (mul_pos hf (hv s)) hω, hi, ?_⟩
  rw [← factor_sq _ hi]
  field_simp [(hv s).ne']

/-- The same nontrivial history update belongs to both models at any permitted
joint outcome. It shifts the centre and every unwrapped phase at *every* real t.
The outgoing centre carries V through T ± 1 and each mode reads the same qω.
Only the electric coefficient and its length differ between the two spectra.
Use the identity for a separate map per space, or let owner name the space of each
participating dimension. The dimension traces can be correlated by allowed. -/
theorem all_times_countermodels {ι : Type*} (owner : ι → Store) (covers : Function.Surjective owner)
    {C q ω : ℝ} (hC : 0 < C) (hq : 0 < q) (hω : 0 < ω)
    (T V : ℝ) {allowed : Set (Outcome ι)} {o : Outcome ι} (ho : o ∈ allowed) :
    ∃ (before after : History ι) (r r' : Store → ℝ),
      SupportedUpdate allowed T before after ∧ after = before.atOutcome T o ∧
      (∀ t, after.centre t = o.centre + V * (t - T) ∧ after.centre t ≠ before.centre t ∧
        ∀ s, (after.sector s).phase t = o.phase s + ω * (q * (t - T)) ∧
          (after.sector s).phase t ≠ (before.sector s).phase t) ∧
      KeepsStep before V q (fun _ => ω) ∧ KeepsStep after V q (fun _ => ω) ∧ 0 < ω * q ∧
      (∀ s, ∃ j, owner j = s ∧ ∀ t, ‖(after.sector j).coefficient t‖ = 1) ∧
      SameFrequency (fun _ => C) r ω ∧ SameFrequency (electricDouble C) r' ω ∧
      r' .electric = 2 * r .electric ∧ (∀ s, s ≠ .electric → r' s = r s) ∧
      electricDouble C .electric ≠ C := by
  let before : History ι := ⟨fun t => o.centre - 1 + V * (t - T),
    fun s => ⟨fun t => o.phase s - 1 + ω * (q * (t - T))⟩⟩
  have hs : KeepsStep before V q (fun _ => ω) := by
    constructor <;> intros <;> dsimp [before] <;> ring
  have hp (s : Store) : 0 < electricDouble C s := by
    unfold electricDouble
    split <;> positivity
  refine ⟨before, before.atOutcome T o, _, _, ⟨o, ho, rfl⟩, rfl, ?_, hs,
    (update_keeps_step hs T o).2.2, mul_pos hω hq, ?_, same_frequency_any_speed _ (fun _ => hC) hω,
    same_frequency_any_speed _ hp hω, ?_, ?_, ?_⟩
  · intro t
    simp only [before, History.atOutcome, PhaseHistory.atOutcome, sub_self, mul_zero, add_zero]
    refine ⟨by ring, by linarith, fun s => ⟨by ring, by linarith⟩⟩
  · intro s
    obtain ⟨j, hj⟩ := covers s
    exact ⟨j, hj, fun t => coefficient_norm _ t⟩
  · simp [electricDouble]
    ring
  · intro s h
    simp [electricDouble, h]
  · simp [electricDouble]
    linarith

/-! ## (e) The fastest possible speed, read on the internal coefficients

HINT, msg_872, 30 November 2026:
"C can be the units that all speed is expressed as. It defines speed as a measure
between "stopped" and "the fastest possible speed"."

CEILING, HINT reading, rule 10 first kind: every internal coefficient satisfies v_s ≤ C.
SPEED-2's ceiling concerns centre speeds on the IP3 clock (IMPORT). No derivation on file
relates a centre speed to an internal coefficient.
-/

/-- The ceiling reading excludes 2C on every space, and the frozen ledger meets it with
every internal speed C/2 at the same C. -/
theorem ceiling_excludes_two_not_forces {C : ℝ} (hC : 0 < C) :
    (∀ p : Extension, (∀ s, p.speed s ≤ C) → ∀ s, p.speed s ≠ 2 * C) ∧
    ∃ p, OnFile C p ∧ ∀ s, p.speed s = C / 2 := by
  constructor
  · intro p hp s h
    have := hp s
    rw [h] at this
    linarith
  · obtain ⟨p, _, hp, _, _, hs⟩ := ledger_two_speeds hC
    refine ⟨p.dilate (1 / 2), dilate_onFile hp _, fun s => ?_⟩
    rw [((dilate_readings p (by norm_num : (0 : ℝ) < 1 / 2)).1 s).2, (hs s).1]
    ring

end InternalWaveSpeed.SpeedFix
