import CollapseFromObservation.Bridge
import CollapseFromObservation.TripsWholeTurn

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# TRIP-1, Part D: FIBRE-DATA and WHOLES-ARE-PARTS from the trips

The author's premise on the Collapse (msg_714, msg_721, HINT), stated before this calculation, which
uses COLLAPSE-1's outcome of a Collapse: "A record isn't anything. It's just an observation that
collapses the wave function" / "Yes, and remember that our premise that it collapses everywhere at
once and separately in each internal dimension".

COLLAPSE-1 (module `Bridge`) stopped at two relationships it could not derive: `FibreData` for one
unit and `WholesAreParts` for two or more. This module tests them on TRIP-PHASE and COLLAPSE-1's joint
wave with the photon's outcomes at zero pairing (`TagsOrthonormal`), by name from COLLAPSE-1's
definitions.

**How TRIP-PHASE enters.** Through the definitions `SurvivesOwnTrips`, `SurvivesPartTrips` and
`SurvivesJointTrips`: one trip of a wave `x` multiplies it by `e^{2πi Q/s}` with `Q = action x =
∑|x_i|²` (GT eq. (1)), the reading of the turn of GT's whole-turn test as COLLAPSE-1's `WholeTurn`
uses it (GT's C-LIFT and C-DOMAIN, UNTRACED). That turn choice is a premise of every result below
that uses these definitions.

**What is derived (mathematics on JOINT and TAGS).**
* `occ_tripAveragedParts`: whatever multiplier each part's trips carry, the observed fibre's data of
  the trip-averaged outcome is `∑_λ |avg_λ|² b_λ b_λ†`, with no cross term: the trips of different
  parts add nothing across parts in what the observed fibre reads. Which multiplier each part's
  trips carry is not derived here.
* `fibreData_of_wholesAreParts`: WHOLES-ARE-PARTS gives FIBRE-DATA, so COLLAPSE-1's two missing
  relationships are not independent: the second implies the first.
* `wholesAreParts_of_fibreDataOrth`: if the observed data is made of mutually orthogonal admitted
  complete waves (`FibreDataOrth`, FIBRE-DATA with its waves orthogonal), every part is whole. With
  `fibreDataOrth_of_wholesAreParts` the two are equivalent: what FIBRE-DATA lacks for
  WHOLES-ARE-PARTS is exactly the orthogonality of its admitted wholes. COLLAPSE-1's two-unit
  counterexample used admitted wholes that are not orthogonal (`two_units_counterexample_not_orth`).
* `orthTrips_iff_fibreDataOrth`: `FibreDataOrth` is exactly the statement that the data is made of
  orthogonal waves each of which survives its own trips under TRIP-PHASE (`OrthTrips`).

**Where it stops: TRIP-DOMAIN (R, missing relationship).** TRIP-PHASE says what one trip of a wave
adds. It does not say which wave makes the trips when the observed wave is correlated with the
photon: the orthogonal waves of the observed space's own data, each with its own action
(ORTH-TRIPS: `OrthTrips`, and on the parts themselves `SurvivesPartTrips`; R), or the joint wave as
one, with the joint action (JOINT-TRIPS: `SurvivesJointTrips`; R). With the photon's outcomes at
zero pairing and orthogonal parts, ORTH-TRIPS is equivalent to WHOLES-ARE-PARTS
(`orthTrips_iff_fibreDataOrth`, `fibreDataOrth_iff_wholesAreParts`): it is WHOLES-ARE-PARTS restated
as a statement about trips, and nothing of COLLAPSE-1's stop is derived. On it the counts follow for
every number of units (`orthTrips_one_unit_placement`, `orthTrips_placements`), and without the
photon the shares stay free (`without_observation_orthTrips`). On JOINT-TRIPS neither FIBRE-DATA nor
WHOLES-ARE-PARTS follows: at CE's worked shares `3/4, 1/4` the joint wave survives its trips and
FIBRE-DATA fails (`jointTrips_not_fibreData`). The two readings agree on every one-part wave
(`trip_readings_agree_one_part`) and part on CE's shares (`tripDomain_not_implied`), so TRIP-PHASE
stated for uncorrelated waves does not decide between them.
-/

open Finset Filter Topology

namespace CollapseFromObservation.Trips

open CollapseFromObservation

variable {n m k : ℕ}

/-! ### Each separated part carries its own sum over trips -/

/-- The parts after the average over `N` trips, when each trip multiplies part `λ` by `u λ`. -/
noncomputable def tripAveragedParts (u : Fin k → ℂ) (b : Fin k → Fin n → ℂ) (N : ℕ) :
    Fin k → Fin n → ℂ :=
  fun l => geomAvg (u l) N • b l

/-- **No cross term between the trips of different parts.** With the photon's outcomes at zero
pairing, for any per-part trip multipliers, the observed fibre's data of the trip-averaged outcome is
`∑_λ |avg_λ|² b_λ b_λ†`. Which multiplier each part's trips carry is not derived here
(TRIP-DOMAIN). Mathematics on JOINT and TAGS. -/
theorem occ_tripAveragedParts (u : Fin k → ℂ) (b : Fin k → Fin n → ℂ) {φ : Fin k → Fin m → ℂ}
    (hφ : TagsOrthonormal φ) (N : ℕ) (i j : Fin n) :
    occ (joint (tripAveragedParts u b N) φ) i j =
      ∑ l, (Complex.normSq (geomAvg (u l) N) : ℂ) * (b l i * star (b l j)) := by
  rw [occ_joint_orthonormal _ hφ]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [tripAveragedParts, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- `1` if the trips are in step, `0` otherwise: what the average over many trips keeps. -/
noncomputable def survivorFactor (u : ℂ) : ℂ := if u = 1 then 1 else 0

/-- What the trips of each part leave. -/
noncomputable def survivors (u : Fin k → ℂ) (b : Fin k → Fin n → ℂ) : Fin k → Fin n → ℂ :=
  fun l => survivorFactor (u l) • b l

/-- The trip-averaged parts tend to what the trips leave. Mathematics. -/
theorem tendsto_tripAveragedParts (u : Fin k → ℂ) (hu : ∀ l, ‖u l‖ = 1) (b : Fin k → Fin n → ℂ) :
    Tendsto (tripAveragedParts u b) atTop (𝓝 (survivors u b)) := by
  rw [tendsto_pi_nhds]
  intro l
  exact (tendsto_geomAvg (hu l)).smul_const (b l)

theorem survivorFactor_smul_eq_self_iff (u : ℂ) (x : Fin n → ℂ) :
    survivorFactor u • x = x ↔ (x = 0 ∨ u = 1) := by
  unfold survivorFactor
  split_ifs with h
  · simp [h]
  · rw [zero_smul]
    constructor
    · intro hx; exact Or.inl hx.symm
    · rintro (hx | hx)
      · exact hx.symm
      · exact absurd hx h

/-! ### The reading PART-TRIPS: each tagged part makes its own trips with its own action -/

/-- **ORTH-TRIPS on the parts** (a reading of TRIP-DOMAIN, R): each part that the photon
distinguishes makes its own trips, and one trip multiplies it by `e^{2πi Q_λ/s}` with its own action
`Q_λ` (TRIP-PHASE on GT's turn, UNTRACED). The outcome survives when it is what its own trips
leave. -/
def SurvivesPartTrips (s : ℝ) (b : Fin k → Fin n → ℂ) : Prop :=
  survivors (fun l => turnFactor (action (b l) / s)) b = b

/-- **On PART-TRIPS, surviving is being whole part by part.** Mathematics. -/
theorem survivesPartTrips_iff_wholesAreParts {s : ℝ} (hs : 0 < s) (b : Fin k → Fin n → ℂ) :
    SurvivesPartTrips s b ↔ WholesAreParts s b := by
  unfold SurvivesPartTrips survivors WholesAreParts
  rw [funext_iff]
  refine forall_congr' fun l => ?_
  rw [survivorFactor_smul_eq_self_iff, turnFactor_div_eq_one_iff,
    wholeTurn_iff_nat hs (action_nonneg _)]
  constructor
  · rintro (h0 | h)
    · refine ⟨0, ?_⟩
      rw [h0, (action_eq_zero_iff (0 : Fin n → ℂ)).mpr rfl]
      simp
    · exact h
  · intro h; exact Or.inr h

/-! ### Enumerating the occupied parts -/

theorem exists_nonzero_enum (b : Fin k → Fin n → ℂ) :
    ∃ (r : ℕ) (e : Fin r → Fin k), Function.Injective e ∧ (∀ t, b (e t) ≠ 0) ∧
      ∀ i j, ∑ l, b l i * star (b l j) = ∑ t, b (e t) i * star (b (e t) j) := by
  classical
  let T := {l : Fin k // b l ≠ 0}
  let q := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun t => (q t).val, ?_, fun t => (q t).property, fun i j => ?_⟩
  · intro t t' h
    exact q.injective (Subtype.ext h)
  · have hsplit := Fintype.sum_subtype_add_sum_subtype (fun l => b l ≠ 0)
      (fun l => b l i * star (b l j))
    have hzero : ∑ x : {l : Fin k // ¬ b l ≠ 0}, b x.val i * star (b x.val j) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : b x.val = 0 := not_not.mp x.property
      simp [hx]
    rw [hzero, add_zero] at hsplit
    rw [← hsplit]
    exact (Fintype.sum_equiv q (fun t => b (q t).val i * star (b (q t).val j))
      (fun x => b x.val i * star (b x.val j)) (fun _ => rfl)).symm

/-- **WHOLES-ARE-PARTS gives FIBRE-DATA.** With the photon's outcomes at zero pairing, if every part
is whole, the observed data is made of admitted complete waves: the occupied parts themselves.
Mathematics on COLLAPSE-1's definitions. -/
theorem fibreData_of_wholesAreParts {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (hw : WholesAreParts s b) :
    FibreData s (occ (joint b φ)) := by
  obtain ⟨r, e, -, hne, hsum⟩ := exists_nonzero_enum b
  refine ⟨r, fun t => b (e t), ?_, fun t => ⟨?_, ?_⟩⟩
  · funext i j
    rw [occ_joint_orthonormal b hφ, hsum]
  · obtain ⟨q, hq⟩ := hw (e t)
    exact (wholeTurn_iff_nat hs (action_nonneg _)).mpr ⟨q, hq⟩
  · exact (action_pos_iff _).mpr (hne t)

/-- **On ORTH-TRIPS for the parts both of COLLAPSE-1's missing relationships hold.** An outcome that
survives its own part-by-part trips satisfies `WholesAreParts` and `FibreData`. Premises: TAGS
(UNTRACED), and `SurvivesPartTrips` (ORTH-TRIPS on the parts, a reading of TRIP-DOMAIN, R), which is
WHOLES-ARE-PARTS restated (`survivesPartTrips_iff_wholesAreParts`). -/
theorem partTrips_gives_both {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (h : SurvivesPartTrips s b) :
    WholesAreParts s b ∧ FibreData s (occ (joint b φ)) := by
  have hw := (survivesPartTrips_iff_wholesAreParts hs b).mp h
  exact ⟨hw, fibreData_of_wholesAreParts hs hφ hw⟩

/-! ### FIBRE-DATA with orthogonal waves -/

/-- **FIBRE-DATA with orthogonal waves.** The observed data is `∑_t c_t c_t†` for mutually
orthogonal waves `c_t`, each passing the whole-turn test with positive action. -/
def FibreDataOrth (s : ℝ) (M : Fin n → Fin n → ℂ) : Prop :=
  ∃ (r : ℕ) (c : Fin r → Fin n → ℂ), (M = fun i j => ∑ t, c t i * star (c t j)) ∧
    (∀ t t', t ≠ t' → pair (c t) (c t') = 0) ∧
    ∀ t, WholeTurn s (action (c t)) ∧ 0 < action (c t)

theorem fibreDataOrth_imp_fibreData {s : ℝ} {M : Fin n → Fin n → ℂ} (h : FibreDataOrth s M) :
    FibreData s M := by
  obtain ⟨r, c, hM, -, hc⟩ := h
  exact ⟨r, c, hM, hc⟩

theorem contract_rank_one (x u v : Fin n → ℂ) :
    contract (fun i j => x i * star (x j)) u v = pair u x * pair x v := by
  unfold contract pair
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem contract_sum {r : ℕ} (M : Fin r → Fin n → Fin n → ℂ) (u v : Fin n → ℂ) :
    contract (fun i j => ∑ t, M t i j) u v = ∑ t, contract (M t) u v := by
  unfold contract
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact (sum_swap3 (fun t i j => star (u i) * M t i j * v j)).symm

theorem contract_rank_sum {r : ℕ} (c : Fin r → Fin n → ℂ) (u v : Fin n → ℂ) :
    contract (fun i j => ∑ t, c t i * star (c t j)) u v = ∑ t, pair u (c t) * pair (c t) v := by
  rw [contract_sum (fun t i j => c t i * star (c t j))]
  exact Finset.sum_congr rfl fun t _ => contract_rank_one (c t) u v

/-- **Orthogonal admitted wholes give whole parts.** With the photon's outcomes at zero pairing and
orthogonal parts, if the observed data is made of mutually orthogonal admitted complete waves, every
part carries a whole number of units: each occupied part's action equals the action of one of those
waves. Mathematics on COLLAPSE-1's definitions. -/
theorem wholesAreParts_of_fibreDataOrth {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (hb : PartsOrthogonal b)
    (h : FibreDataOrth s (occ (joint b φ))) : WholesAreParts s b := by
  obtain ⟨r, c, hM, hcorth, hc⟩ := h
  have hB : occ (joint b φ) = fun i j => ∑ l, b l i * star (b l j) := by
    funext i j; exact occ_joint_orthonormal b hφ i j
  have hcb : ∀ u v, contract (occ (joint b φ)) u v = ∑ l, pair u (b l) * pair (b l) v := by
    intro u v; rw [hB, contract_rank_sum]
  have hcc : ∀ u v, contract (occ (joint b φ)) u v = ∑ t, pair u (c t) * pair (c t) v := by
    intro u v; rw [hM, contract_rank_sum]
  intro l
  by_cases hl : b l = 0
  · refine ⟨0, ?_⟩
    rw [hl, (action_eq_zero_iff (0 : Fin n → ℂ)).mpr rfl]
    simp
  have hQ : 0 < action (b l) := (action_pos_iff _).mpr hl
  have h1 : ∀ t, contract (occ (joint b φ)) (c t) (b l) =
      pair (c t) (b l) * (action (b l) : ℂ) := by
    intro t
    rw [hcb, Finset.sum_eq_single l]
    · rw [pair_self]
    · intro μ _ hμ; rw [hb μ l hμ, mul_zero]
    · intro h; exact absurd (mem_univ l) h
  have h2 : ∀ t, contract (occ (joint b φ)) (c t) (b l) =
      (action (c t) : ℂ) * pair (c t) (b l) := by
    intro t
    rw [hcc, Finset.sum_eq_single t]
    · rw [pair_self]
    · intro u _ hu; rw [hcorth t u (Ne.symm hu), zero_mul]
    · intro h; exact absurd (mem_univ t) h
  have h3 : ∃ t, pair (c t) (b l) ≠ 0 := by
    by_contra hno
    have hno' : ∀ t, pair (c t) (b l) = 0 := fun t => by
      by_contra h'; exact hno ⟨t, h'⟩
    have hQQ : contract (occ (joint b φ)) (b l) (b l) =
        (action (b l) : ℂ) * (action (b l) : ℂ) := by
      rw [hcb, Finset.sum_eq_single l]
      · rw [pair_self]
      · intro μ _ hμ; rw [hb l μ (Ne.symm hμ), zero_mul]
      · intro h; exact absurd (mem_univ l) h
    have h0 : contract (occ (joint b φ)) (b l) (b l) = 0 := by
      rw [hcc]
      exact Finset.sum_eq_zero fun t _ => by rw [hno' t, mul_zero]
    rw [hQQ] at h0
    have hQc : (action (b l) : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    exact (mul_ne_zero hQc hQc) h0
  obtain ⟨t, ht⟩ := h3
  have heq : (action (b l) : ℂ) = (action (c t) : ℂ) := by
    have h12 := (h1 t).symm.trans (h2 t)
    have h' : pair (c t) (b l) * (action (b l) : ℂ) = pair (c t) (b l) * (action (c t) : ℂ) := by
      rw [h12]; ring
    exact mul_left_cancel₀ ht h'
  have heqR : action (b l) = action (c t) := by exact_mod_cast heq
  obtain ⟨hw, -⟩ := hc t
  obtain ⟨q, hq⟩ := (wholeTurn_iff_nat hs (action_nonneg _)).mp hw
  exact ⟨q, by rw [heqR, hq]⟩

/-- **WHOLES-ARE-PARTS gives FIBRE-DATA with orthogonal waves.** Mathematics. -/
theorem fibreDataOrth_of_wholesAreParts {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (hb : PartsOrthogonal b)
    (hw : WholesAreParts s b) : FibreDataOrth s (occ (joint b φ)) := by
  obtain ⟨r, e, he, hne, hsum⟩ := exists_nonzero_enum b
  refine ⟨r, fun t => b (e t), ?_, fun t t' htt' => hb _ _ (fun h => htt' (he h)),
    fun t => ⟨?_, ?_⟩⟩
  · funext i j
    rw [occ_joint_orthonormal b hφ, hsum]
  · obtain ⟨q, hq⟩ := hw (e t)
    exact (wholeTurn_iff_nat hs (action_nonneg _)).mpr ⟨q, hq⟩
  · exact (action_pos_iff _).mpr (hne t)

/-- **FIBRE-DATA with orthogonal waves is WHOLES-ARE-PARTS**, once the photon's outcomes have zero
pairing and the parts are orthogonal. Mathematics. -/
theorem fibreDataOrth_iff_wholesAreParts {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (hb : PartsOrthogonal b) :
    FibreDataOrth s (occ (joint b φ)) ↔ WholesAreParts s b :=
  ⟨wholesAreParts_of_fibreDataOrth hs hφ hb, fibreDataOrth_of_wholesAreParts hs hφ hb⟩

/-- **COLLAPSE-1's two-unit counterexample needs admitted wholes that are not orthogonal.** Its
outcome, parts `1/2` and `3/2` of two units, does not satisfy FIBRE-DATA with orthogonal waves.
Mathematics. -/
theorem two_units_counterexample_not_orth :
    ¬ FibreDataOrth 1 (occ (joint (partsOf ![1 / 2, 3 / 2]) (stdTags 2))) := by
  intro h
  have hw := wholesAreParts_of_fibreDataOrth one_pos (stdTags_orthonormal 2)
    (partsOf_orthogonal _) h
  have hp : ∀ l, (0 : ℝ) ≤ (![1 / 2, 3 / 2] : Fin 2 → ℝ) l := by
    intro l; fin_cases l <;> norm_num
  obtain ⟨q, hq⟩ := hw 0
  rw [action_partsOf hp] at hq
  simp at hq
  rcases Nat.lt_or_ge q 1 with h0 | h1
  · have : q = 0 := by omega
    subst this; norm_num at hq
  · have : (1 : ℝ) ≤ q := by exact_mod_cast h1
    linarith

/-! ### The reading ORTH-TRIPS: the orthogonal waves of the observed data make the trips -/

/-- A wave survives its own trips under TRIP-PHASE: the average over `N` trips, each multiplying it
by `e^{2πi Q/s}` with its own action `Q`, tends to the wave itself. -/
def SurvivesOwnTrips (s : ℝ) (x : Fin n → ℂ) : Prop :=
  Tendsto (fun N => geomAvg (turnFactor (action x / s)) N • x) atTop (𝓝 x)

/-- **A nonzero wave survives its own trips exactly when it is whole** (Part B on one wave). -/
theorem survivesOwnTrips_iff {s : ℝ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    SurvivesOwnTrips s x ↔ WholeTurn s (action x) := by
  unfold SurvivesOwnTrips
  rw [← turnFactor_div_eq_one_iff]
  constructor
  · intro h
    by_contra h1
    have h0 := (tendsto_geomAvg_zero (norm_turnFactor _) h1).smul_const x
    rw [zero_smul] at h0
    exact hx (tendsto_nhds_unique h h0)
  · intro h1
    rw [h1]
    have := tendsto_geomAvg_one.smul_const x
    rwa [one_smul] at this

/-- **ORTH-TRIPS** (a reading of TRIP-DOMAIN, R): the observed data is made of mutually orthogonal
waves, each nonzero and each surviving its own trips under TRIP-PHASE on GT's turn. -/
def OrthTrips (s : ℝ) (M : Fin n → Fin n → ℂ) : Prop :=
  ∃ (r : ℕ) (c : Fin r → Fin n → ℂ), (M = fun i j => ∑ t, c t i * star (c t j)) ∧
    (∀ t t', t ≠ t' → pair (c t) (c t') = 0) ∧ ∀ t, c t ≠ 0 ∧ SurvivesOwnTrips s (c t)

/-- **ORTH-TRIPS is FIBRE-DATA with orthogonal waves.** Mathematics on Part B. -/
theorem orthTrips_iff_fibreDataOrth {s : ℝ} (M : Fin n → Fin n → ℂ) :
    OrthTrips s M ↔ FibreDataOrth s M := by
  constructor
  · rintro ⟨r, c, hM, horth, hc⟩
    refine ⟨r, c, hM, horth, fun t => ⟨(survivesOwnTrips_iff (hc t).1).mp (hc t).2, ?_⟩⟩
    exact (action_pos_iff _).mpr (hc t).1
  · rintro ⟨r, c, hM, horth, hc⟩
    have hne : ∀ t, c t ≠ 0 := fun t => (action_pos_iff _).mp (hc t).2
    exact ⟨r, c, hM, horth, fun t => ⟨hne t, (survivesOwnTrips_iff (hne t)).mpr (hc t).1⟩⟩

/-- **On ORTH-TRIPS, one unit lands in one part** (C-END's count for one unit). Premises: TAGS,
PARTS, Q-KEPT (UNTRACED, as in COLLAPSE-1), ORTH-TRIPS (the reading of TRIP-DOMAIN, R),
TRIP-PHASE (UNTRACED, inside `SurvivesOwnTrips`). -/
theorem orthTrips_one_unit_placement {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (hb : PartsOrthogonal b)
    (htot : ∑ l, action (b l) = s) (h : OrthTrips s (occ (joint b φ))) :
    ∃ l₀, action (b l₀) = s ∧ ∀ l, l ≠ l₀ → b l = 0 :=
  one_unit_outcome_is_placement hs hφ hb htot
    (fibreDataOrth_imp_fibreData ((orthTrips_iff_fibreDataOrth _).mp h))

/-- **On ORTH-TRIPS, `N` units are one of Part 2's placements**, for every `N` (C-END's count). -/
theorem orthTrips_placements {s : ℝ} (hs : 0 < s) {N : ℕ} {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (hb : PartsOrthogonal b)
    (htot : ∑ l, action (b l) = N * s) (h : OrthTrips s (occ (joint b φ))) :
    (fun l => action (b l)) ∈ ((placements k N).image (placementAction s) : Set (Fin k → ℝ)) :=
  outcome_on_wholesAreParts hs
    (wholesAreParts_of_fibreDataOrth hs hφ hb ((orthTrips_iff_fibreDataOrth _).mp h)) htot

/-- **On ORTH-TRIPS without the photon the shares stay free.** With one photon state for every part,
the unchanged wave satisfies ORTH-TRIPS whenever its total is `N ≥ 1` units, at every split of that
total among the parts: its data is the one wave `∑_λ b_λ`. -/
theorem without_observation_orthTrips {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    (hb : PartsOrthogonal b) {N : ℕ} (hN : 0 < N) (htot : ∑ l, action (b l) = N * s) :
    OrthTrips s (occ (joint b (fun _ => commonTag))) := by
  rw [orthTrips_iff_fibreDataOrth]
  have hact : action (∑ l, b l) = N * s := by rw [action_sum_of_orthogonal hb, htot]
  have hpos : 0 < action (∑ l, b l) := by
    rw [hact]; exact mul_pos (by exact_mod_cast hN) hs
  refine ⟨1, fun _ => ∑ l, b l, ?_, fun t t' h => absurd (Subsingleton.elim t t') h,
    fun _ => ⟨?_, hpos⟩⟩
  · funext i j
    rw [occ_common_tag b commonTag commonTag_norm]
    simp
  · rw [hact]; exact (wholeTurn_iff_nat hs (by positivity)).mpr ⟨N, rfl⟩

/-- **With the photon, for one unit, ORTH-TRIPS holds exactly at the placements.** For one unit among
`k` parts with the photon's outcomes distinguishing them: a share vector satisfies ORTH-TRIPS exactly
when the whole unit is in one part; without the photon it satisfies ORTH-TRIPS at every share
vector. -/
theorem observation_orthTrips_iff_placement {s : ℝ} (hs : 0 < s) {p : Fin k → ℝ}
    (hp : p ∈ ShareSet k s) :
    OrthTrips s (occ (joint (partsOf p) (fun _ => commonTag))) ∧
      (OrthTrips s (occ (joint (partsOf p) (stdTags k))) ↔
        ∃ j, p = fun i => if i = j then s else 0) := by
  refine ⟨without_observation_orthTrips hs (partsOf_orthogonal p) one_pos
    (by rw [action_sum_partsOf hp]; simp), ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ((observation_admissible_iff_placement hs hp).2).mp
      (fibreDataOrth_imp_fibreData ((orthTrips_iff_fibreDataOrth _).mp h))
  · rw [orthTrips_iff_fibreDataOrth,
      fibreDataOrth_iff_wholesAreParts hs (stdTags_orthonormal k) (partsOf_orthogonal p)]
    obtain ⟨j, rfl⟩ := h
    intro l
    have hnn : ∀ i, (0 : ℝ) ≤ (fun i => if i = j then s else 0) i := fun i => by
      dsimp only
      split_ifs <;> linarith
    rw [action_partsOf hnn]
    by_cases hl : l = j
    · exact ⟨1, by simp [hl]⟩
    · exact ⟨0, by simp [hl]⟩

/-! ### The reading JOINT-TRIPS: the joint wave makes the trips as one -/

/-- **JOINT-TRIPS** (the other reading of TRIP-DOMAIN, R): the joint wave makes its trips as one wave,
one trip multiplying it by `e^{2πi Q/s}` with the joint action `Q`; it survives exactly when that
action passes the whole-turn test (Part B on the joint wave). -/
def SurvivesJointTrips (s : ℝ) (b : Fin k → Fin n → ℂ) (φ : Fin k → Fin m → ℂ) : Prop :=
  WholeTurn s (jaction (joint b φ))

/-- **On JOINT-TRIPS, FIBRE-DATA does not follow.** At CE's worked shares `3/4, 1/4` of one unit
(`s = 1`), with the photon's outcomes at zero pairing, the joint wave survives its trips, and
FIBRE-DATA, FIBRE-DATA with orthogonal waves, WHOLES-ARE-PARTS and ORTH-TRIPS all fail. -/
theorem jointTrips_not_fibreData :
    ∃ (b : Fin 2 → Fin 2 → ℂ) (φ : Fin 2 → Fin 2 → ℂ),
      TagsOrthonormal φ ∧ PartsOrthogonal b ∧ ∑ l, action (b l) = 1 ∧
      SurvivesJointTrips 1 b φ ∧ ¬ FibreData 1 (occ (joint b φ)) ∧
      ¬ WholesAreParts 1 b ∧ ¬ OrthTrips 1 (occ (joint b φ)) := by
  obtain ⟨b, φ, hφ, hb, htot, hj, hnot⟩ := fibreData_not_implied
  refine ⟨b, φ, hφ, hb, htot, hj, hnot, fun hw => hnot (fibreData_of_wholesAreParts one_pos hφ hw),
    fun h => hnot (fibreDataOrth_imp_fibreData ((orthTrips_iff_fibreDataOrth _).mp h))⟩

/-- **The two readings agree on an uncorrelated wave.** For one part with a unit tag, the joint wave
survives its trips exactly when the part does. Mathematics. -/
theorem trip_readings_agree_one_part {s : ℝ} (hs : 0 < s) (b : Fin 1 → Fin n → ℂ)
    {φ : Fin 1 → Fin m → ℂ} (hφ : TagsOrthonormal φ) :
    SurvivesJointTrips s b φ ↔ SurvivesPartTrips s b := by
  rw [survivesPartTrips_iff_wholesAreParts hs]
  unfold SurvivesJointTrips WholesAreParts
  rw [jaction_joint_orthonormal b hφ, Fin.sum_univ_one, wholeTurn_iff_nat hs (action_nonneg _)]
  constructor
  · intro h l
    rw [Subsingleton.elim l 0]; exact h
  · intro h; exact h 0

/-- **The two readings of TRIP-DOMAIN agree on uncorrelated waves and part on a correlated one**
(the form of COLLAPSE-1's `fibreData_not_implied`). Both readings apply TRIP-PHASE, each to its own
wave; on every one-part wave they agree, so TRIP-PHASE stated for one wave cannot tell them apart; on
CE's worked shares with the photon present they part: the joint wave survives its trips while the
parts do not survive theirs. -/
theorem tripDomain_not_implied :
    (∀ (s : ℝ), 0 < s → ∀ (b : Fin 1 → Fin 2 → ℂ) (φ : Fin 1 → Fin 2 → ℂ),
      TagsOrthonormal φ → (SurvivesJointTrips s b φ ↔ SurvivesPartTrips s b)) ∧
    ∃ (b : Fin 2 → Fin 2 → ℂ) (φ : Fin 2 → Fin 2 → ℂ),
      TagsOrthonormal φ ∧ PartsOrthogonal b ∧ ∑ l, action (b l) = 1 ∧
      SurvivesJointTrips 1 b φ ∧ ¬ SurvivesPartTrips 1 b := by
  refine ⟨fun s hs b φ hφ => trip_readings_agree_one_part hs b hφ, ?_⟩
  obtain ⟨b, φ, hφ, hb, htot, hj, -, hw, -⟩ := jointTrips_not_fibreData
  exact ⟨b, φ, hφ, hb, htot, hj,
    fun h => hw ((survivesPartTrips_iff_wholesAreParts one_pos b).mp h)⟩

end CollapseFromObservation.Trips
