import CollapseFromObservation.Shares

set_option linter.style.header false

/-!
# Part 1, the collapse that happens all the time leaves the shares free

The author's premise on the Collapse (msg_714, msg_721, HINT):
> A record isn't anything. It's just an observation that collapses the wave function"
> Yes, and remember that our premise that it collapses everywhere at once and separately in each
> internal dimension

His model of one collapse (28 October, RL-224, HINT): "When we collapse the wave function, the
center will shift slightly. Then, when we build the wave function, the wave function has also
moved slightly". And (12 November, HINT): "remember that the collapse happens inthe past and future
and this is how motion is encoded".

**What the documents define, and what this module formalizes.**
* The centre shift: AP1 (14.1), reading F7, premise PAP1-21 (UNTRACED):
  `W⁺(y) = e^{iϑ(y)} W⁻(y - D)`. "No supplied C06 rule chooses its displacement or phase." The
  theorems below hold for every displacement `D` and every phase function `ϑ`, on a finite
  external slice `Y` (a finite additive group, like the periodic channel of the spin-carrying
  flight in II-collapse), with parts given by regions of the slice. One slice is treated; the
  family (14.1) applies the same form at every slice with its own `D(t)`.
* The same shift in a comparison basis: every coefficient gains its own phase, the form of MS A3
  (UNTRACED as a general translation law; II-collapse "a pure free delay of the entire ground
  doublet has modulus one at every delay").
* Separately in each internal dimension: one map per internal space, acting on that space's own
  data (OPL-0007 and I03-SPACE, UNTRACED; the author's setup, HINT).
* Everywhere at once: the complete configuration is changed by one application of one map. This
  formalization has no time ordering, so this part of the setup adds no condition here.

**What is shown.** Every centre shift keeps the total; the phase never enters any share; for
every displacement and phase, every share vector is held by some wave after the shift; the
coefficient-phase form and every family of separate phase maps keep every share on every space.

**What is not defined in the documents.** The general component map `π_b C^{(a)}_{T,ℓ}` of a
Collapse (I03-SPACE: "Equation (S) ... supplies neither `Λ_a` nor the wave returned by
`π_{b,d} C`"), and what chooses `D` and `ϑ` (PAP1-21). The result here covers the documented
family; a collapse outside it is the goal `AlwaysCollapseFamily_goal` in `Targets`.
-/

open Finset

namespace CollapseFromObservation

section Slice

variable {Y : Type*}

/-- **The centre shift with phase**, AP1 (14.1), reading F7: `W⁺(y) = e^{iϑ(y)} W⁻(y - D)`.
Premise PAP1-21, UNTRACED; the author's model RL-224, HINT. -/
noncomputable def centreShift [AddCommGroup Y] (D : Y) (ϑ : Y → ℝ) (Wv : Y → ℂ) : Y → ℂ :=
  fun y => Complex.exp ((ϑ y : ℂ) * Complex.I) * Wv (y - D)

/-- The share of the wave in a region `R` of the slice, `∑_{y ∈ R} |W(y)|²`. -/
def regionShare (R : Finset Y) (Wv : Y → ℂ) : ℝ := ∑ y ∈ R, Complex.normSq (Wv y)

/-- The shares of the wave in `k` regions. -/
def regionShares {k : ℕ} (R : Fin k → Finset Y) (Wv : Y → ℂ) : Fin k → ℝ :=
  fun j => regionShare (R j) Wv

theorem normSq_centreShift [AddCommGroup Y] (D : Y) (ϑ : Y → ℝ) (Wv : Y → ℂ) (y : Y) :
    Complex.normSq (centreShift D ϑ Wv y) = Complex.normSq (Wv (y - D)) := by
  unfold centreShift
  rw [Complex.normSq_mul, normSq_exp_real_mul_I, one_mul]

/-- After a centre shift by `D`, the share in a region `R` is the share, before, in the region
`R - D`. The phase `ϑ` does not enter. Mathematics on PAP1-21's form. -/
theorem regionShare_centreShift [AddCommGroup Y] [DecidableEq Y] (D : Y) (ϑ : Y → ℝ)
    (Wv : Y → ℂ) (R : Finset Y) :
    regionShare R (centreShift D ϑ Wv) = regionShare (R.image (fun y => y - D)) Wv := by
  unfold regionShare
  rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
  exact Finset.sum_congr rfl fun y _ => normSq_centreShift D ϑ Wv y

/-- **Every centre shift keeps the total** `∑_y |W(y)|²`. -/
theorem total_centreShift [AddCommGroup Y] [Fintype Y] (D : Y) (ϑ : Y → ℝ)
    (Wv : Y → ℂ) : regionShare univ (centreShift D ϑ Wv) = regionShare univ Wv := by
  classical
  rw [regionShare_centreShift]
  congr 1
  ext y
  simp only [mem_image, mem_univ, true_and, iff_true]
  exact ⟨y + D, by abel⟩

/-- The phase function never enters a share. -/
theorem regionShares_centreShift_phase_free [AddCommGroup Y] {k : ℕ}
    (R : Fin k → Finset Y) (D : Y) (ϑ : Y → ℝ) (Wv : Y → ℂ) :
    regionShares R (centreShift D ϑ Wv) = regionShares R (centreShift D (fun _ => 0) Wv) := by
  classical
  funext j
  simp only [regionShares, regionShare_centreShift]

/-- The shift with zero displacement keeps every share. -/
theorem regionShares_centreShift_zero [AddCommGroup Y] {k : ℕ}
    (R : Fin k → Finset Y) (ϑ : Y → ℝ) (Wv : Y → ℂ) :
    regionShares R (centreShift 0 ϑ Wv) = regionShares R Wv := by
  classical
  funext j
  simp only [regionShares, regionShare_centreShift, sub_zero, Finset.image_id']

/-- The wave that a centre shift by `D` returns to `W₀` up to the phase: `W₀` moved back by `D`.
The shift then gives every region the share it has in `W₀`. -/
theorem regionShares_centreShift_back [AddCommGroup Y] {k : ℕ} (R : Fin k → Finset Y) (D : Y)
    (ϑ : Y → ℝ) (W₀ : Y → ℂ) :
    regionShares R (centreShift D ϑ (fun y => W₀ (y + D))) = regionShares R W₀ := by
  funext j
  unfold regionShares regionShare
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [normSq_centreShift]
  simp

/-- Every share vector over disjoint regions, each with a chosen place, is held by some wave. -/
theorem exists_wave_with_regionShares {k : ℕ} (R : Fin k → Finset Y)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (pt : Fin k → Y) (hpt : ∀ j, pt j ∈ R j)
    (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j) : ∃ W₀ : Y → ℂ, regionShares R W₀ = p := by
  classical
  refine ⟨fun y => ∑ l, if y = pt l then ((Real.sqrt (p l) : ℝ) : ℂ) else 0, ?_⟩
  funext j
  unfold regionShares regionShare
  have hin : ∀ y ∈ R j, (∑ l, if y = pt l then ((Real.sqrt (p l) : ℝ) : ℂ) else 0) =
      if y = pt j then ((Real.sqrt (p j) : ℝ) : ℂ) else 0 := by
    intro y hy
    rw [Finset.sum_eq_single j]
    · intro l _ hlj
      have hne : y ≠ pt l := by
        intro hyl
        have hdl := hdisj l j hlj
        rw [Finset.disjoint_left] at hdl
        exact hdl (hyl ▸ hpt l) hy
      simp [hne]
    · intro h; exact absurd (mem_univ j) h
  have hterm : ∀ y ∈ R j, Complex.normSq
      (∑ l, if y = pt l then ((Real.sqrt (p l) : ℝ) : ℂ) else 0) = if y = pt j then p j else 0 := by
    intro y hy
    rw [hin y hy]
    split_ifs
    · rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hp j)]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (R j) (pt j)]
  simp [hpt j]

/-- **Part 1, the collapse that happens all the time leaves the shares free.** For every
displacement `D` and every phase function `ϑ` of the centre shift, every share vector over `k`
disjoint regions (each with a chosen place) is held by some wave after the shift.
Premises: the centre-shift form PAP1-21 (UNTRACED; the author's model, HINT). -/
theorem centreShift_leaves_shares_free [AddCommGroup Y] {k : ℕ}
    (R : Fin k → Finset Y) (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (pt : Fin k → Y)
    (hpt : ∀ j, pt j ∈ R j) (D : Y) (ϑ : Y → ℝ) {Q : ℝ} (p : Fin k → ℝ)
    (hp : p ∈ ShareSet k Q) : ∃ Wv : Y → ℂ, regionShares R (centreShift D ϑ Wv) = p := by
  obtain ⟨W₀, hW₀⟩ := exists_wave_with_regionShares R hdisj pt hpt p hp.1
  exact ⟨fun y => W₀ (y + D), by rw [regionShares_centreShift_back, hW₀]⟩

/-- **The share vectors after a centre shift are uncountably many** for `k ≥ 2` disjoint regions
and a positive whole: every share vector of `ShareSet k Q` occurs. Premises: PAP1-21 (UNTRACED). -/
theorem centreShift_shares_not_countable [AddCommGroup Y] {k : ℕ} (hk : 2 ≤ k)
    (R : Fin k → Finset Y) (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (pt : Fin k → Y)
    (hpt : ∀ j, pt j ∈ R j) (D : Y) (ϑ : Y → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ¬ ({p | p ∈ ShareSet k Q ∧ ∃ Wv : Y → ℂ, regionShares R (centreShift D ϑ Wv) = p} :
        Set (Fin k → ℝ)).Countable := by
  intro hc
  apply shareSet_not_countable hk hQ
  exact hc.mono fun p hp =>
    (⟨hp, centreShift_leaves_shares_free R hdisj pt hpt D ϑ p hp⟩ :
      p ∈ ShareSet k Q ∧ ∃ Wv : Y → ℂ, regionShares R (centreShift D ϑ Wv) = p)

end Slice

section Modes

variable {n : ℕ}

/-- **The centre shift in a comparison basis**: each coefficient gains its own phase,
`b_j ↦ e^{iθ_j} b_j` (MS A3's form, UNTRACED as a general law). -/
noncomputable def phaseMap (θ : Fin n → ℝ) (b : Fin n → ℂ) : Fin n → ℂ :=
  fun j => Complex.exp ((θ j : ℂ) * Complex.I) * b j

/-- The share of a class `C` of comparison modes, `∑_{j ∈ C} |b_j|²`. -/
def classShare (C : Finset (Fin n)) (b : Fin n → ℂ) : ℝ := ∑ j ∈ C, Complex.normSq (b j)

theorem classShare_phaseMap (θ : Fin n → ℝ) (b : Fin n → ℂ) (C : Finset (Fin n)) :
    classShare C (phaseMap θ b) = classShare C b := by
  unfold classShare phaseMap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_mul, normSq_exp_real_mul_I, one_mul]

theorem action_phaseMap (θ : Fin n → ℝ) (b : Fin n → ℂ) : action (phaseMap θ b) = action b := by
  have h := classShare_phaseMap θ b univ
  simpa [classShare, action] using h

end Modes

section Separate

variable {sp : ℕ} {d : Fin sp → ℕ}

/-- **Separately in each internal dimension** (the author's setup, HINT; OPL-0007 and I03-SPACE,
UNTRACED): a map on the complete configuration of `sp` internal spaces that is one map per space,
each acting on its own space's data. The whole configuration is changed by one application (at
once). -/
def SeparateMap (C : ((a : Fin sp) → Fin (d a) → ℂ) → ((a : Fin sp) → Fin (d a) → ℂ)) : Prop :=
  ∃ c : (a : Fin sp) → (Fin (d a) → ℂ) → (Fin (d a) → ℂ), ∀ x a, C x a = c a (x a)

/-- Under separate maps, what one space receives depends only on that space's own data. -/
theorem separateMap_local {C : ((a : Fin sp) → Fin (d a) → ℂ) → ((a : Fin sp) → Fin (d a) → ℂ)}
    (hC : SeparateMap C) {x x' : (a : Fin sp) → Fin (d a) → ℂ} {a : Fin sp} (h : x a = x' a) :
    C x a = C x' a := by
  obtain ⟨c, hc⟩ := hC
  rw [hc, hc, h]

/-- **Separate centre shifts keep every share on every space.** For every choice of phases on
every space, the map is separate (one map per space) and keeps the share of every class of modes
on every space, hence each space's total. Premises: MS A3's form for the shift (UNTRACED), the
separate-map setup (HINT; OPL-0007, UNTRACED). -/
theorem separate_phase_maps_keep_shares (θ : (a : Fin sp) → Fin (d a) → ℝ) :
    SeparateMap (fun x a => phaseMap (θ a) (x a)) ∧
      ∀ (x : (a : Fin sp) → Fin (d a) → ℂ) (a : Fin sp) (C : Finset (Fin (d a))),
        classShare C (phaseMap (θ a) (x a)) = classShare C (x a) :=
  ⟨⟨fun a => phaseMap (θ a), fun _ _ => rfl⟩, fun x a C => classShare_phaseMap (θ a) (x a) C⟩

end Separate

end CollapseFromObservation
