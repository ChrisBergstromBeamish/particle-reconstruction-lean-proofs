import CollapseFromObservation.Bridge
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false

/-!
# Part 4, the chances: each outcome's chance is its part's share of the wave

The hypothesis, step 4 (msg_846): "That is why observation makes the outcome definite: the
probability density collapses to one place." The task: "Each outcome's chance is its part's share
of the wave."

**What Parts 1 to 3 give.** For one unit, Part 3 makes the outcomes exclusive: the whole unit lands
in exactly one part. The share of part `λ` is `Q_λ / Q`, with `Q_λ = ∑_i |b_λ(i)|²` the part's
action in canonical coefficients (GT eq. (1)). The square in the share is the canonical
normalization of the action, DERIVED in GT on spin A1–A3 (UNTRACED); it is not a probability
postulate.

**The step from share to chance.** It is not given by Parts 1 to 3 alone. It is proved here on
three premises about the chance function `h` (the chance of the outcome in which part `λ` receives
the whole, as a function of that part's incoming share):
* `ChanceMerge h` (UNTRACED): `h(p + q) = h p + h q` whenever `p, q ≥ 0`, `p + q ≤ 1`. It combines
  CHANCE-LOCAL (the chance of an outcome is a function of its part's share alone, the same function
  for every partition; the analogue of CE's V1, "additivity and lossless mixing", UNTRACED) with
  the additivity of the chances of exclusive outcomes (merging two parts into one coarser part).
* `ChanceNonneg h` (UNTRACED): chances are nonnegative.
* `ChanceCertain h` (UNTRACED): a part that holds the whole share is the outcome with certainty.
On these, `h p = p` for every share `p` (`chance_eq_share`), by the same argument CE gives for its
port volumes: additivity fixes rational multiples, monotonicity squeezes the rest.

**The documents' own route** (CE): V1 gives port volumes linear in the squared amplitude; C-VOL
assigns the volume shares to intervals of a prepared oscillator phase, and C-PHASE prepares that
phase uniform (both UNTRACED). The interval `[0, p)` of the uniform phase has measure `p`
(`ce_phase_interval`).

**The square law for position** (II-P: LT-P16 IMPORT, LT-P17 UNTRACED, LT-P18 UNTRACED) is not used
by any theorem here; it concerns position outcomes on a reference chart, and is carried at its
labels as `PositionSquareLaw`.

The textbook measurement postulate, the Born rule as an axiom, projection, decoherence and
einselection are not used anywhere in this library.
-/

open Finset

namespace CollapseFromObservation

/-- **UNTRACED.** CHANCE-LOCAL with the additivity of exclusive outcomes: merging two parts with
shares `p` and `q` into one part gives that part the chance `h(p + q) = h p + h q`. -/
def ChanceMerge (h : ℝ → ℝ) : Prop :=
  ∀ p q, 0 ≤ p → 0 ≤ q → p + q ≤ 1 → h (p + q) = h p + h q

/-- **UNTRACED.** Chances are nonnegative. -/
def ChanceNonneg (h : ℝ → ℝ) : Prop := ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ h p

/-- **UNTRACED.** A part holding the whole share is the outcome with certainty. -/
def ChanceCertain (h : ℝ → ℝ) : Prop := h 1 = 1

/-- **Carried, not used.** The square law for position (II-P, E1–E10): on LT-P16 (IMPORT: the
normalized reference waves and their free evolution), LT-P17 (UNTRACED: one amplitude-local law for
the physical volume, conserved), and LT-P18 (UNTRACED: equal odds for equal physical volumes), the
position chance of a region `B` of a finite reference chart is `∑_{y ∈ B} |ψ(y)|²` for a normalized
wave `ψ`. Stated here as the proposition it would supply; no theorem of this library rests on it. -/
def PositionSquareLaw {Y : Type*} [Fintype Y] (chance : Finset Y → (Y → ℂ) → ℝ) : Prop :=
  ∀ (ψ : Y → ℂ), ∑ y, Complex.normSq (ψ y) = 1 →
    ∀ B : Finset Y, chance B ψ = ∑ y ∈ B, Complex.normSq (ψ y)

/-- **Mathematics.** An additive, nonnegative function on the unit interval with `h 1 = 1` is the
identity there. -/
theorem additive_unit_interval_linear {h : ℝ → ℝ} (hadd : ChanceMerge h) (hnn : ChanceNonneg h)
    (h1 : ChanceCertain h) : ∀ p, 0 ≤ p → p ≤ 1 → h p = p := by
  have h0 : h 0 = 0 := by
    have := hadd 0 0 le_rfl le_rfl (by norm_num)
    rw [add_zero] at this
    linarith
  have hmono : ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → h p ≤ h q := by
    intro p q hp hpq hq
    have hs := hadd p (q - p) hp (by linarith) (by linarith)
    rw [show p + (q - p) = q by ring] at hs
    have := hnn (q - p) (by linarith) (by linarith)
    linarith
  have hmul : ∀ N : ℕ, 0 < N → ∀ j : ℕ, j ≤ N → h (j / N) = j * h (1 / N) := by
    intro N hN j
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      have hj' : j ≤ N := by omega
      have hle : (j : ℝ) / N + 1 / N ≤ 1 := by
        rw [← add_div, div_le_one hN']
        exact_mod_cast hj
      have hs := hadd (j / N) (1 / N) (by positivity) (by positivity) hle
      rw [show (j : ℝ) / N + 1 / N = ((j + 1 : ℕ) : ℝ) / N by push_cast; ring] at hs
      rw [hs, ih hj']
      push_cast
      ring
  have hunit : ∀ N : ℕ, 0 < N → h (1 / N) = 1 / N := by
    intro N hN
    have hs := hmul N hN N le_rfl
    have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [div_self hN', h1] at hs
    field_simp
    linarith
  have hgrid : ∀ N : ℕ, 0 < N → ∀ j : ℕ, j ≤ N → h (j / N) = j / N := by
    intro N hN j hj
    rw [hmul N hN j hj, hunit N hN]
    ring
  intro p hp0 hp1
  have hbound : ∀ N : ℕ, 0 < N → |h p - p| ≤ 1 / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hNp : 0 ≤ (N : ℝ) * p := by positivity
    have hj1 : ((⌊(N : ℝ) * p⌋₊ : ℕ) : ℝ) ≤ N * p := Nat.floor_le hNp
    have hj2 : (N : ℝ) * p < ⌊(N : ℝ) * p⌋₊ + 1 := Nat.lt_floor_add_one _
    have hjN : ⌊(N : ℝ) * p⌋₊ ≤ N := by
      have : ((⌊(N : ℝ) * p⌋₊ : ℕ) : ℝ) ≤ N := by nlinarith
      exact_mod_cast this
    have hlow : ((⌊(N : ℝ) * p⌋₊ : ℕ) : ℝ) / N ≤ h p := by
      rw [← hgrid N hN _ hjN]
      apply hmono _ _ (by positivity) _ hp1
      rw [div_le_iff₀ hN']
      linarith
    have hup : h p ≤ (((⌊(N : ℝ) * p⌋₊ : ℕ) : ℝ) + 1) / N := by
      rcases Nat.lt_or_ge ⌊(N : ℝ) * p⌋₊ N with hlt | hge
      · have hj1N : ⌊(N : ℝ) * p⌋₊ + 1 ≤ N := hlt
        have hg := hgrid N hN _ hj1N
        push_cast at hg
        rw [← hg]
        apply hmono _ _ hp0
        · rw [le_div_iff₀ hN']
          linarith
        · rw [div_le_one hN']
          exact_mod_cast hj1N
      · have hjeq : ⌊(N : ℝ) * p⌋₊ = N := le_antisymm hjN hge
        rw [hjeq] at hj1
        have hp : p = 1 := by nlinarith
        rw [hjeq, hp, h1, le_div_iff₀ hN']
        linarith
    rw [abs_le]
    constructor
    · have : p - 1 / N < ((⌊(N : ℝ) * p⌋₊ : ℕ) : ℝ) / N := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN']
        linarith
      linarith
    · have : (((⌊(N : ℝ) * p⌋₊ : ℕ) : ℝ) + 1) / N ≤ p + 1 / N := by
        rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ (ne_of_gt hN')]
        linarith
      linarith
  by_contra hne
  have hpos : 0 < |h p - p| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |h p - p|)
  have hN'' : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hN''
  have hb := hbound N hN0
  rw [div_lt_iff₀ hpos] at hN
  rw [le_div_iff₀ hN''] at hb
  linarith

/-- **Part 4, each outcome's chance is its part's share.** For one unit (Part 3: the whole unit
lands in exactly one part), on `ChanceMerge`, `ChanceNonneg` and `ChanceCertain` (UNTRACED), the
chance of the outcome in which part `λ` receives the whole is the part's share `Q_λ / Q`, with
`Q_λ = ∑_i |b_λ(i)|²` (GT eq. (1)). -/
theorem chance_eq_share {h : ℝ → ℝ} (hadd : ChanceMerge h) (hnn : ChanceNonneg h)
    (h1 : ChanceCertain h) {n k : ℕ} {Q : ℝ} (hQ : 0 < Q) (b : Fin k → Fin n → ℂ)
    (htot : ∑ l, action (b l) = Q) (l : Fin k) :
    h (action (b l) / Q) = (∑ i, Complex.normSq (b l i)) / Q := by
  have hle : action (b l) ≤ Q := by
    rw [← htot]
    exact Finset.single_le_sum (fun j _ => action_nonneg (b j)) (mem_univ l)
  rw [additive_unit_interval_linear hadd hnn h1 _ (div_nonneg (action_nonneg _) hQ.le)
    ((div_le_one hQ).mpr hle)]
  rfl

/-- The chances of the `k` outcomes sum to one. -/
theorem chances_sum_one {h : ℝ → ℝ} (hadd : ChanceMerge h) (hnn : ChanceNonneg h)
    (h1 : ChanceCertain h) {n k : ℕ} {Q : ℝ} (hQ : 0 < Q) (b : Fin k → Fin n → ℂ)
    (htot : ∑ l, action (b l) = Q) : ∑ l, h (action (b l) / Q) = 1 := by
  rw [Finset.sum_congr rfl fun l _ => chance_eq_share hadd hnn h1 hQ b htot l]
  rw [← Finset.sum_div]
  have : ∑ l, ∑ i, Complex.normSq (b l i) = Q := htot
  rw [this, div_self (ne_of_gt hQ)]

/-- **The documents' route, CE (C-VOL, C-PHASE, UNTRACED).** A uniform phase on `[0, 1)` falls in
the interval `[0, p)` with measure `p`. -/
theorem ce_phase_interval {p : ℝ} (hp1 : p ≤ 1) :
    MeasureTheory.volume (Set.Ico (0 : ℝ) p ∩ Set.Ico 0 1) = ENNReal.ofReal p := by
  rw [Set.inter_eq_left.mpr (Set.Ico_subset_Ico le_rfl hp1), Real.volume_Ico, sub_zero]

end CollapseFromObservation
