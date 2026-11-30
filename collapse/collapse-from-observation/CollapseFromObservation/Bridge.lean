import CollapseFromObservation.Joint
import CollapseFromObservation.Admission
import CollapseFromObservation.Placements
import CollapseFromObservation.Shares

set_option linter.style.header false

/-!
# Part 3, the bridge: from the photon's overlap to whole parts, and where it stops

The hypothesis, step 3 (msg_846): "That overlap makes each part a separate, complete wave. The
Granularity lets a complete wave carry only whole units, and conservation fixes the total."
The target is C-END (CE; COL-P09, OPL-0042, UNTRACED): "every occupied terminal component is
independently complete". C-END is the target here and is never assumed.

The author's premise on the Collapse (msg_714, HINT), stated before every calculation that uses a
Collapse: "Yes, and remember that our premise that it collapses everywhere at once and separately
in each internal dimension."

**The split.** An outcome of the Collapse on the observed wave has parts `b λ` (its components in
the `k` classes the photon distinguishes) and the photon's outcomes `φ λ`.
* `JOINT` (UNTRACED): the outcome is the joint wave `joint b φ` (module `Joint`).
* `TAGS` (UNTRACED; zero pairing DERIVED from disjoint support): `TagsOrthonormal φ`.
* `TAG-KEPT` (UNTRACED; I03-SPACE's shared supported outcome, COL-P17): the outcome keeps the
  photon's outcomes on the parts; formally the outcome is again of the form `joint b φ` with the
  same `φ`.
* `PARTS` (DERIVED for the analyser's eigenchannel classes; COL-P17 UNTRACED in general):
  `PartsOrthogonal b`.
* `Q-KEPT` (UNTRACED; CE's branch result `Q' = Q`, a clause of COL-P09 other than the target
  clause; DERIVED for the centre-shift family by `total_centreShift`): the parts' actions sum to
  the incoming total, here one unit `s`.
* `FIBRE-DATA` (**R, missing relationship**): `FibreData s (occ (joint b φ))`.

**What is shown.** On these leaves, an outcome of one unit has the whole unit in one part and
every other part empty (`one_unit_outcome_is_placement`). Without a distinguishing photon the
unchanged wave satisfies `FIBRE-DATA` at every share vector (`without_observation_fibreData`), so
nothing selects a part; with it, only the `k` placements satisfy it
(`observation_admissible_iff_placement`). `FIBRE-DATA` is not implied by the other leaves
(`fibreData_not_implied`, at CE's shares `3/4, 1/4`). For two or more units `FIBRE-DATA` does not
give whole parts (`two_units_fibreData_allows_fractional_parts`); there the derivation stops at
C-END's completeness clause itself (`WholesAreParts`).
-/

open Finset

namespace CollapseFromObservation

variable {n m k : ℕ}

/-- **R, missing relationship: FIBRE-DATA.** The outcome's data on the observed space, the
occupation matrix `M` (what the Collapse's map on that one space acts on, when the configuration
is correlated with the photon), is a sum of the data of admitted complete waves:
`M = ∑_t c_t c_t†`, each `c_t` passing the Granularity's whole-turn test with positive action.

It combines: the author's hint "Granularity comes from geometry ... It's the admissable standing
waves" (HINT); GT's admission on C-LIFT and C-DOMAIN (UNTRACED); and a definition the documents do
not give, the component of a correlated configuration on one internal space (I03-SPACE: equation
(S) "does not supply ... any component event map"), read here as the occupation matrix. It is not
derived. Every theorem that uses it names it as a hypothesis. -/
def FibreData (s : ℝ) (M : Fin n → Fin n → ℂ) : Prop :=
  ∃ (r : ℕ) (c : Fin r → Fin n → ℂ), (M = fun i j => ∑ t, c t i * star (c t j)) ∧
    ∀ t, WholeTurn s (action (c t)) ∧ 0 < action (c t)

/-- **R, missing relationship for two or more units: WHOLES-ARE-PARTS.** Every part of the
outcome carries a whole number of units. This is C-END's completeness clause applied to the parts;
it is stated, not assumed, and it is what the count of Part 2 needs for `N ≥ 2`. -/
def WholesAreParts (s : ℝ) (b : Fin k → Fin n → ℂ) : Prop :=
  ∀ l, ∃ q : ℕ, action (b l) = q * s

/-- The trace of observed-fibre data. -/
def trace (M : Fin n → Fin n → ℂ) : ℂ := ∑ i, M i i

theorem mul_star_self_eq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

theorem trace_rank_sum {r : ℕ} (c : Fin r → Fin n → ℂ) :
    trace (fun i j => ∑ t, c t i * star (c t j)) = ∑ t, (action (c t) : ℂ) := by
  unfold trace action
  rw [Finset.sum_comm]
  push_cast
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => mul_star_self_eq _

theorem trace_occ_orthonormal (b : Fin k → Fin n → ℂ) {φ : Fin k → Fin m → ℂ}
    (hφ : TagsOrthonormal φ) : trace (occ (joint b φ)) = ∑ l, (action (b l) : ℂ) := by
  have h : occ (joint b φ) = fun i j => ∑ l, b l i * star (b l j) := by
    funext i j
    exact occ_joint_orthonormal b hφ i j
  rw [h, trace_rank_sum]

/-- **Part 3, the bridge for one unit** (the split of C-END's count for one unit into its
leaves). If the outcome keeps the photon's zero-pairing outcomes on orthogonal parts, keeps the
total of one unit, and satisfies FIBRE-DATA, then the whole unit is in one part and every other
part is empty.
Leaves: `TagsOrthonormal` (TAGS and TAG-KEPT, UNTRACED), `PartsOrthogonal` (PARTS), the total
(Q-KEPT, UNTRACED), `FibreData` (R). The joint form JOINT (UNTRACED) is the form of the outcome.
The mathematics used: `no_single_wave`, `trace_rank_sum`, `wholeTurn_iff_nat`. -/
theorem one_unit_outcome_is_placement {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (hb : PartsOrthogonal b)
    (htot : ∑ l, action (b l) = s) (hfib : FibreData s (occ (joint b φ))) :
    ∃ l₀, action (b l₀) = s ∧ ∀ l, l ≠ l₀ → b l = 0 := by
  obtain ⟨r, c, hM, hc⟩ := hfib
  have htr : ∑ t, action (c t) = s := by
    have h1 := trace_occ_orthonormal b hφ
    rw [hM, trace_rank_sum] at h1
    have h2 : ((∑ t, action (c t) : ℝ) : ℂ) = ((∑ l, action (b l) : ℝ) : ℂ) := by
      push_cast; exact h1
    rw [← htot]
    exact_mod_cast h2
  have hq : ∀ t, ∃ q : ℕ, 1 ≤ q ∧ action (c t) = q * s := by
    intro t
    obtain ⟨hw, hpos⟩ := hc t
    obtain ⟨q, hq⟩ := (wholeTurn_iff_nat hs (action_nonneg _)).mp hw
    refine ⟨q, ?_, hq⟩
    rcases Nat.eq_zero_or_pos q with h0 | h1
    · subst h0; simp at hq; linarith
    · exact h1
  choose q hq1 hqs using hq
  have hsumq : ∑ t, q t = 1 := by
    have h : (∑ t, (q t : ℝ)) * s = 1 * s := by
      rw [Finset.sum_mul, one_mul]
      calc ∑ t, (q t : ℝ) * s = ∑ t, action (c t) :=
            Finset.sum_congr rfl fun t _ => (hqs t).symm
        _ = s := htr
    have h2 : (∑ t, (q t : ℝ)) = 1 := mul_right_cancel₀ (ne_of_gt hs) h
    exact_mod_cast h2
  have hr : r = 1 := by
    have hle : ∑ _t : Fin r, (1 : ℕ) ≤ ∑ t, q t := Finset.sum_le_sum fun t _ => hq1 t
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      hsumq] at hle
    rcases Nat.lt_or_ge r 1 with h0 | h1
    · have : r = 0 := by omega
      subst this
      simp at hsumq
    · omega
  subst hr
  have hrank1 : occ (joint b φ) = fun i j => c 0 i * star (c 0 j) := by
    rw [hM]; simp
  have hex : ∃ l₀, 0 < action (b l₀) := by
    by_contra hno
    push Not at hno
    have : ∑ l, action (b l) ≤ 0 := Finset.sum_nonpos fun l _ => hno l
    linarith
  obtain ⟨l₀, hl₀⟩ := hex
  have hzero : ∀ l, l ≠ l₀ → b l = 0 := by
    intro l hl
    by_contra hne
    have hpos : 0 < action (b l) := (action_pos_iff _).mpr hne
    exact no_single_wave hb hφ hl hpos hl₀ ⟨c 0, hrank1⟩
  refine ⟨l₀, ?_, hzero⟩
  rw [← htot, Finset.sum_eq_single l₀]
  · intro l _ hl
    rw [hzero l hl]
    exact (action_eq_zero_iff _).mpr rfl
  · intro h; exact absurd (mem_univ _) h

/-- The same conclusion in Part 2's form: the parts' actions are the action vector of a placement
of one unit, so the whole unit is in one part. -/
theorem one_unit_outcome_wholeUnitVector {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) (hb : PartsOrthogonal b)
    (htot : ∑ l, action (b l) = s) (hfib : FibreData s (occ (joint b φ))) :
    (fun l => action (b l)) ∈ WholeUnitVectors k 1 s := by
  obtain ⟨l₀, hl₀, hzero⟩ := one_unit_outcome_is_placement hs hφ hb htot hfib
  refine ⟨fun l => ?_, by simpa using htot⟩
  by_cases hl : l = l₀
  · subst hl; exact ⟨1, by simp [hl₀]⟩
  · refine ⟨0, ?_⟩
    change action (b l) = ((0 : ℕ) : ℝ) * s
    rw [hzero l hl, (action_eq_zero_iff _).mpr rfl]
    simp

/-- **Part 3 for N units on WHOLES-ARE-PARTS.** If every part carries a whole number of units and
the total is `N` units, the parts' actions are one of the `C(N + k - 1, k - 1)` placements of
Part 2. Leaves: `WholesAreParts` (R), the total (Q-KEPT, UNTRACED). -/
theorem outcome_on_wholesAreParts {s : ℝ} (hs : 0 < s) {N : ℕ} {b : Fin k → Fin n → ℂ}
    (hwhole : WholesAreParts s b) (htot : ∑ l, action (b l) = N * s) :
    (fun l => action (b l)) ∈ ((placements k N).image (placementAction s) : Set (Fin k → ℝ)) := by
  rw [← wholeUnitVectors_eq_image hs]
  exact ⟨hwhole, htot⟩

/-! ### Without and with the photon, on every share vector -/

/-- The parts realizing a share vector `p` on a fibre of `k` modes: part `λ` is `√(p λ)` in mode
`λ`. -/
noncomputable def partsOf (p : Fin k → ℝ) : Fin k → Fin k → ℂ :=
  fun l i => if i = l then ((Real.sqrt (p l) : ℝ) : ℂ) else 0

/-- The photon's outcomes on a fibre of `k` modes: outcome `λ` is mode `λ`. -/
def stdTags (k : ℕ) : Fin k → Fin k → ℂ := fun l r => if r = l then 1 else 0

/-- One photon state on a one-mode fibre, used when the photon does not distinguish the parts. -/
def commonTag : Fin 1 → ℂ := fun _ => 1

theorem action_partsOf {p : Fin k → ℝ} (hp : ∀ l, 0 ≤ p l) (l : Fin k) :
    action (partsOf p l) = p l := by
  unfold action partsOf
  rw [Finset.sum_eq_single l]
  · simp [Complex.normSq_ofReal, Real.mul_self_sqrt (hp l)]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (mem_univ l) h

theorem partsOf_orthogonal (p : Fin k → ℝ) : PartsOrthogonal (partsOf p) := by
  intro l l' hll'
  apply pair_eq_zero_of_disjoint_support
  intro i
  by_cases hi : i = l
  · right; subst hi; simp [partsOf, hll']
  · left; simp [partsOf, hi]

theorem stdTags_orthonormal (k : ℕ) : TagsOrthonormal (stdTags k) := by
  apply tagsOrthonormal_of_disjoint
  · intro l
    unfold pair stdTags
    rw [Finset.sum_eq_single l]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (mem_univ l) h
  · intro l l' hll' r
    by_cases hr : r = l
    · right; subst hr; simp [stdTags, hll']
    · left; simp [stdTags, hr]

theorem commonTag_norm : pair commonTag commonTag = 1 := by
  simp [pair, commonTag]

theorem action_sum_partsOf {s : ℝ} {p : Fin k → ℝ} (hp : p ∈ ShareSet k s) :
    ∑ l, action (partsOf p l) = s := by
  rw [← hp.2]
  exact Finset.sum_congr rfl fun l _ => action_partsOf hp.1 l

/-- **Without an observation, every share vector is admissible.** With one photon state for every
part (the photon does not distinguish the parts), the unchanged wave satisfies FIBRE-DATA at every
share vector of one unit: the data is the one whole wave `∑_λ b_λ`, which passes the whole-turn
test. So FIBRE-DATA selects nothing, and the shares stay free (uncountably many for `k ≥ 2`, by
`shareSet_not_countable`). Leaves: none beyond the definitions (the theorem proves FIBRE-DATA
holds here). -/
theorem without_observation_fibreData {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    (hb : PartsOrthogonal b) (htot : ∑ l, action (b l) = s) :
    FibreData s (occ (joint b (fun _ => commonTag))) := by
  refine ⟨1, fun _ => ∑ l, b l, ?_, fun _ => ⟨?_, ?_⟩⟩
  · funext i j
    rw [occ_common_tag b commonTag commonTag_norm]
    simp
  · rw [action_sum_of_orthogonal hb, htot]
    exact (wholeTurn_iff_nat hs hs.le).mpr ⟨1, by simp⟩
  · rw [action_sum_of_orthogonal hb, htot]; exact hs

/-- The same on every share vector of one unit. -/
theorem without_observation_every_share {s : ℝ} (hs : 0 < s) {p : Fin k → ℝ}
    (hp : p ∈ ShareSet k s) : FibreData s (occ (joint (partsOf p) (fun _ => commonTag))) :=
  without_observation_fibreData hs (partsOf_orthogonal p) (action_sum_partsOf hp)

/-- A placement satisfies FIBRE-DATA with the photon's outcomes present: the leaf is consistent
with an observation. -/
theorem placement_fibreData {s : ℝ} (hs : 0 < s) (j : Fin k) :
    FibreData s (occ (joint (partsOf (fun i => if i = j then s else 0)) (stdTags k))) := by
  refine ⟨1, fun _ => partsOf (fun i => if i = j then s else 0) j, ?_, fun _ => ⟨?_, ?_⟩⟩
  · funext i i'
    rw [occ_joint_orthonormal _ (stdTags_orthonormal k)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finset.sum_eq_single j]
    · intro l _ hl
      have : partsOf (fun i => if i = j then s else 0) l = 0 := by
        funext x
        simp [partsOf, hl]
      rw [this]; simp
    · intro h; exact absurd (mem_univ j) h
  · have hj : (if j = j then s else 0) = s := by simp
    rw [action_partsOf (fun i => by split_ifs <;> linarith), hj]
    exact (wholeTurn_iff_nat hs hs.le).mpr ⟨1, by simp⟩
  · rw [action_partsOf (fun i => by split_ifs <;> linarith)]
    simpa using hs

/-- **Part 3, the headline.** For one unit `s > 0` among `k` parts:
* without an observation (one photon state for every part), every share vector `p` of the whole
  gives an outcome satisfying FIBRE-DATA (the unchanged wave);
* with an observation (the photon's outcomes distinguish the parts with zero pairing), a share
  vector gives an outcome satisfying FIBRE-DATA exactly when it is a placement: the whole unit in
  one part.
Leaves: as in `one_unit_outcome_is_placement`; FIBRE-DATA (R) is the condition being compared. -/
theorem observation_admissible_iff_placement {s : ℝ} (hs : 0 < s) {p : Fin k → ℝ}
    (hp : p ∈ ShareSet k s) :
    FibreData s (occ (joint (partsOf p) (fun _ => commonTag))) ∧
      (FibreData s (occ (joint (partsOf p) (stdTags k))) ↔
        ∃ j, p = fun i => if i = j then s else 0) := by
  refine ⟨without_observation_every_share hs hp, ⟨fun hfib => ?_, ?_⟩⟩
  · obtain ⟨l₀, hl₀, hzero⟩ := one_unit_outcome_is_placement hs (stdTags_orthonormal k)
      (partsOf_orthogonal p) (action_sum_partsOf hp) hfib
    refine ⟨l₀, funext fun i => ?_⟩
    by_cases hi : i = l₀
    · subst hi; rw [← action_partsOf hp.1 i, hl₀]; simp
    · have := action_partsOf hp.1 i
      rw [hzero i hi, (action_eq_zero_iff _).mpr rfl] at this
      simp [hi, ← this]
  · rintro ⟨j, rfl⟩
    exact placement_fibreData hs j

/-- **FIBRE-DATA is not implied by the other leaves.** At CE's worked shares `3/4, 1/4` of one
unit (`s = 1`), with the photon's outcomes orthonormal and the parts orthogonal, the total kept and
the joint wave passing the whole-turn test as one whole, FIBRE-DATA fails. So the other leaves
leave it open: it is the missing relationship of the derivation. -/
theorem fibreData_not_implied :
    ∃ (b : Fin 2 → Fin 2 → ℂ) (φ : Fin 2 → Fin 2 → ℂ),
      TagsOrthonormal φ ∧ PartsOrthogonal b ∧ ∑ l, action (b l) = 1 ∧
      WholeTurn 1 (jaction (joint b φ)) ∧ ¬ FibreData 1 (occ (joint b φ)) := by
  have hp : (![3 / 4, 1 / 4] : Fin 2 → ℝ) ∈ ShareSet 2 1 := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
  refine ⟨partsOf ![3 / 4, 1 / 4], stdTags 2, stdTags_orthonormal 2, partsOf_orthogonal _,
    action_sum_partsOf hp, ?_, ?_⟩
  · rw [jaction_joint_orthonormal _ (stdTags_orthonormal 2), action_sum_partsOf hp]
    exact (wholeTurn_iff_nat one_pos zero_le_one).mpr ⟨1, by simp⟩
  · intro hfib
    obtain ⟨j, hj⟩ := ((observation_admissible_iff_placement one_pos hp).2).mp hfib
    have h0 := congrFun hj 0
    have h1 := congrFun hj 1
    fin_cases j
    · simp at h1
    · simp at h0

/-! ### Two units: FIBRE-DATA does not give whole parts -/

/-- The real entries of the two admitted wholes of the counterexample. -/
noncomputable def wReal : Fin 2 → Fin 2 → ℝ :=
  ![![1 / 2, Real.sqrt 3 / 2], ![1 / 2, -(Real.sqrt 3 / 2)]]

/-- The two admitted wholes of the counterexample, `(1/2, √3/2)` and `(1/2, -√3/2)`. -/
noncomputable def twoWholes : Fin 2 → Fin 2 → ℂ := fun t i => ((wReal t i : ℝ) : ℂ)

theorem star_ofReal' (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

theorem rank_twoWholes (i j : Fin 2) :
    ∑ t, twoWholes t i * star (twoWholes t j) = ((∑ t, wReal t i * wReal t j : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [twoWholes, star_ofReal']

/-- The observed fibre's data of the parts realizing `p`, with the photon's outcomes present, is
the diagonal matrix of the shares. -/
theorem occ_partsOf_std {p : Fin k → ℝ} (hp : ∀ l, 0 ≤ p l) (i j : Fin k) :
    occ (joint (partsOf p) (stdTags k)) i j = ((if i = j then p i else 0 : ℝ) : ℂ) := by
  rw [occ_joint_orthonormal _ (stdTags_orthonormal k)]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [partsOf, ite_true, star_ofReal', ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp i)]
    · intro l _ hl
      simp [partsOf, Ne.symm hl]
    · intro h; exact absurd (mem_univ i) h
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro l _
      by_cases hil : i = l
      · subst hil; simp [partsOf, Ne.symm hij]
      · simp [partsOf, hil]

/-- **Two units: FIBRE-DATA allows parts that are not whole.** With `s = 1`, two units, the photon's
outcomes orthonormal and the parts orthogonal, the outcome with part actions `1/2` and `3/2`
satisfies FIBRE-DATA: its data `diag(1/2, 3/2)` is the sum of the data of the two admitted wholes
`(1/2, √3/2)` and `(1/2, -√3/2)`, each of action one. Its parts are not whole. So for `N ≥ 2` the
derivation stops at WHOLES-ARE-PARTS, C-END's completeness clause applied to the parts. -/
theorem two_units_fibreData_allows_fractional_parts :
    ∃ (b : Fin 2 → Fin 2 → ℂ) (φ : Fin 2 → Fin 2 → ℂ),
      TagsOrthonormal φ ∧ PartsOrthogonal b ∧ ∑ l, action (b l) = 2 * 1 ∧
      FibreData 1 (occ (joint b φ)) ∧ ¬ WholesAreParts 1 b := by
  have hp : ∀ l, (0 : ℝ) ≤ (![1 / 2, 3 / 2] : Fin 2 → ℝ) l := by
    intro l; fin_cases l <;> norm_num
  refine ⟨partsOf ![1 / 2, 3 / 2], stdTags 2, stdTags_orthonormal 2, partsOf_orthogonal _, ?_,
    ⟨2, twoWholes, ?_, fun t => ?_⟩, ?_⟩
  · rw [Fin.sum_univ_two, action_partsOf hp, action_partsOf hp]
    norm_num
  · funext i j
    rw [occ_partsOf_std hp, rank_twoWholes]
    congr 1
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    fin_cases i <;> fin_cases j <;> simp [wReal, Fin.sum_univ_two] <;> nlinarith [h3]
  · have hact : action (twoWholes t) = 1 := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      unfold action twoWholes
      fin_cases t <;>
        simp [wReal, Fin.sum_univ_two, Complex.normSq_ofReal] <;> nlinarith [h3]
    rw [hact]
    exact ⟨(wholeTurn_iff_nat one_pos zero_le_one).mpr ⟨1, by simp⟩, one_pos⟩
  · intro hwhole
    obtain ⟨q, hq⟩ := hwhole 0
    rw [action_partsOf hp] at hq
    simp at hq
    rcases Nat.lt_or_ge q 1 with h0 | h1
    · have : q = 0 := by omega
      subst this; norm_num at hq
    · have : (1 : ℝ) ≤ q := by exact_mod_cast h1
      linarith

/-- **Under separate maps the observed space cannot see the relative phase after the overlap.**
Whatever the Collapse's map on the observed space does with that space's own data (any function
`F` of the occupation matrix), it returns the same for every relative phase between the parts once
the photon's outcomes are orthonormal. Leaves: the separate-map setup read on a correlated
configuration (HINT; I03-SPACE, UNTRACED), JOINT, TAGS. -/
theorem separate_map_blind_after_overlap {X : Type*} (F : (Fin n → Fin n → ℂ) → X)
    (α : Fin k → ℝ) (b : Fin k → Fin n → ℂ) {φ : Fin k → Fin m → ℂ} (hφ : TagsOrthonormal φ) :
    F (occ (joint (rephase α b) φ)) = F (occ (joint b φ)) := by
  rw [occ_rephase α b hφ]

end CollapseFromObservation
