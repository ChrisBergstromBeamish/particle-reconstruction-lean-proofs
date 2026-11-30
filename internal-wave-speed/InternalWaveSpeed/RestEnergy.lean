import InternalWaveSpeed.WholeEnergy
import Quarks.Core.Evidence

/-!
# Rest energy, ownership and the simultaneous size test

HINT (msg_860, 30 November 2026): "My intuition is that the wave is vibrating at a speed of C, but this is just a guess."
The inertia page counts each owned contribution and the signed binding once in the same
observer's units. The quantities summed below are whole-energy contributions. Each floor
has already been calculated on its own space.
-/

namespace InternalWaveSpeed

open Real Quarks.Core.Evidence
open scoped BigOperators

/-- C. STORE-COUNT, conditional on the ownership identification (I-in-V, OP02-E3).
The exact sign needed for the cap is the sign of the *entire remainder*. -/
theorem cap_iff_remainder {D E remainder : ℝ} (hCount : D = E + remainder) :
    E ≤ D ↔ 0 ≤ remainder := by rw [hCount]; constructor <;> intro h <;> linarith

/-- C. Combining a local floor with the cap. Equality at the rest-energy bound requires
both a minimizing wave and zero remaining energy. CAP is UNTRACED for an unresolved tag. -/
theorem rest_size {K r E D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hFloor : K / r ≤ E) (hCap : E ≤ D) :
    K / D ≤ r ∧ (r = K / D ↔ E = K / r ∧ E = D) := by
  have h := size_floor (K := K) hr hD
  refine ⟨h.1.mp (hFloor.trans hCap), ?_⟩
  rw [← h.2]
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    linarith

/-- Electric example, with no evaluated energy as an axiom. Q P1–P4 and CU-P11:
UNTRACED. SPEED-C: HINT. hTag identifies one signed unit, using P5 and the primitive
charge identification (UNTRACED). CAP: UNTRACED on the tag. If D is instantiated with
PDG-S003M it is the PDG 2026 *evaluated* IMPORT. -/
theorem unit_charge_size {μ v L s C D : ℝ} (hμ : 0 < μ) (hv : 0 < v)
    (hL : 0 < L) (hD : 0 < D) (x : Patterns.Analysis.Electric.ModalState μ v L)
    (hSpeed : SpeedC v C) (hTag : |Patterns.Analysis.Electric.electricJ x| = s)
    (hCap : Patterns.Analysis.Electric.electricEnergy x ≤ D) : π * s * C / D ≤ L := by
  have hf := (Patterns.Analysis.Electric.electric_energy_bound hμ hv hL x).2.2
  rw [hTag] at hf
  simp only [Patterns.Analysis.Electric.om, PNat.val_ofNat, Nat.cast_one, one_mul] at hf
  change v = C at hSpeed
  subst C
  apply (div_le_iff₀ hD).2
  have h := (mul_le_mul_of_nonneg_right (hf.trans hCap) hL.le)
  field_simp [hL.ne'] at h
  linarith only [h, mul_comm L D]

/-- C. On an occupied closed spin doublet, the lowest count is one. The bound is sharp
at n = 1 and zero counted remainder. Spin Form, C-LIFT/C-DOMAIN, SIZE-S and CAP on
the tagged whole are UNTRACED; SPEED-C is HINT. No CAL s_S = ħ is used. -/
theorem doublet_rest_size {E D s C r : ℝ} {n : ℕ} (hn : 0 < n)
    (hr : 0 < r) (hD : 0 < D) (hs : 0 < s) (hc : 0 < C)
    (hDoublet : E = n * (√3 * s * C / r)) (hCap : E ≤ D) :
    √3 * s * C / D ≤ r ∧ (r = √3 * s * C / D ↔ n = 1 ∧ E = D) := by
  have hf : 0 < √3 * s * C / r := by positivity
  have hOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hFloor : √3 * s * C / r ≤ E := by
    rw [hDoublet]
    simpa using mul_le_mul_of_nonneg_right hOne hf.le
  have h := rest_size hr hD hFloor hCap
  refine ⟨h.1, h.2.trans ?_⟩
  apply and_congr_left
  intro _
  rw [hDoublet]
  constructor
  · intro he
    have h' : (n : ℝ) = 1 := (mul_left_inj' hf.ne').mp (he.trans (one_mul _).symm)
    exact_mod_cast h'
  · rintro rfl
    simp

/-- D. Signed binding represents every supplied whole energy at the very same seven
store energies, even if a positive store exceeds the total. STORE-COUNT: I-in, UNTRACED
as a tagged inventory. Signed binding is the domain stated in the inertia construction. -/
theorem signed_binding (D : ℝ) (e : Store → ℝ) :
    ∃! b : ℝ, D = (∑ s, e s) + b := by
  exact ⟨D - ∑ s, e s, by ring, fun b hb => by linarith⟩

/-- D. Exact test at given sizes and fixed nonnegative store floors. NONNEG-BIND is the
additional UNTRACED branch. An unowned store contributes zero to the counted floor.
Equality allocates the minimum on each occupied space and puts the residual in binding. -/
theorem budget_iff (cost : Store → ℝ) (D : ℝ) :
    (∃ (e : Store → ℝ) (b : ℝ), (∀ s, cost s ≤ e s) ∧ 0 ≤ b ∧ D = (∑ s, e s) + b) ↔
      (∑ s, cost s) ≤ D := by
  constructor
  · rintro ⟨e, b, he, hb, rfl⟩
    exact (Finset.sum_le_sum (fun s _ => he s)).trans (by linarith)
  · intro h
    exact ⟨cost, D - ∑ s, cost s, fun _ => le_rfl, sub_nonneg.mpr h, by ring⟩

/-- D. One size per space for *every* whole at once. Starting from any seven positive
sizes, one positive integer multiplier suffices for all finite positive totals and all
null rows with zero counted floors. The local numerator is K(w,s), e.g. |m|πsC.
Mathematics on the conditional store floors and NONNEG-BIND. -/
theorem shared_sizes {W : Type*} [Finite W] (K : W → Store → ℝ) (r : Store → ℝ) (D : W → ℝ)
    (hK : ∀ w s, 0 ≤ K w s) (hr : ∀ s, 0 < r s) (hD : ∀ w, 0 ≤ D w)
    (hNull : ∀ w, D w = 0 → ∀ s, K w s = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ w, ∃ (e : Store → ℝ) (b : ℝ),
      (∀ s, K w s / (N * r s) ≤ e s) ∧ 0 ≤ b ∧ D w = (∑ s, e s) + b := by
  classical
  letI := Fintype.ofFinite W
  let u (w : W) := (∑ s, K w s / r s) / D w
  have hu : ∀ w, 0 ≤ u w :=
    fun w => div_nonneg (Finset.sum_nonneg (fun s _ => div_nonneg (hK w s) (hr s).le)) (hD w)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + ∑ w, u w)
  have hSum := Finset.sum_nonneg (s := Finset.univ) (fun w _ => hu w)
  have hn : 0 < (N : ℝ) := by linarith
  refine ⟨N, by exact_mod_cast hn, fun w => (budget_iff _ _).2 ?_⟩
  rcases (hD w).eq_or_lt with hz | hp
  · simp [hNull w hz.symm, hz.symm]
  have hOne : u w ≤ ∑ j, u j :=
    Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ w)
  have huN : u w ≤ N := by linarith
  have hBudget := (div_le_iff₀ hp).mp huN
  calc
    ∑ s, K w s / (N * r s) = (∑ s, K w s / r s) / N := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ ≤ D w := (div_le_iff₀ hn).2 (by simpa only [mul_comm (D w)] using hBudget)

/-- D. Null photon, PH travelling channel (UNTRACED), WM MS-P3 moving-body comparison
(IMPORT), nonnegative free co-moving store. H = C p eliminates every such positive
store. External transverse helicity is read by PH-P07 (IMPORT) independently of this energy. -/
theorem photon_empty {H C p e : ℝ} (hPH : H = C * p) (he : 0 ≤ e)
    (hWM : e ^ 2 ≤ H ^ 2 - (C * p) ^ 2) : e = 0 := by
  rw [hPH, sub_self] at hWM
  nlinarith

/-- D. The spin eigenchannel has positive energy when occupied. On the PH/WM null
branch adding co-moving spin occupancy would contradict its store inequality. This
identifies the extra premise in that attempted test. -/
theorem photon_excludes_internal_spin {H C p Q ω : ℝ} (hPH : H = C * p)
    (hQ : 0 < Q) (hω : 0 < ω) : ¬ (Q * ω) ^ 2 ≤ H ^ 2 - (C * p) ^ 2 := by
  intro h
  exact (mul_pos hQ hω).ne' (photon_empty hPH (mul_pos hQ hω).le h)

/-- D. S066MAE, PDG 2026, AKER 2025A, 90% (evaluated IMPORT). Only supported
components enter. The effective-energy equation and normalized weights are the endpoint
interpretation (IMPORT). SPIN-TAG, size interpretation and each CAP: UNTRACED. -/
theorem neutrino_effective {ι : Type*} [Fintype ι] (p D : ι → ℝ) {K r U : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hNorm : ∑ i, p i = 1) (hK : 0 < K) (hr : 0 < r)
    (hCap : ∀ i, 0 < p i → K / r ≤ D i)
    (hLimit : (∑ i, p i * (D i) ^ 2) < U ^ 2) (hU : 0 < U) : K / U < r := by
  have hf := div_pos hK hr
  have hsum : (K / r) ^ 2 ≤ ∑ i, p i * (D i) ^ 2 := by
    calc
      (K / r) ^ 2 = (∑ i, p i) * (K / r) ^ 2 := by rw [hNorm, one_mul]
      _ = ∑ i, p i * (K / r) ^ 2 := Finset.sum_mul ..
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rcases (hp i).eq_or_lt with h | h
        · simp [h.symm]
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le (hCap i h) 2) h.le
  have hlt : K / r < U := by nlinarith [hsum.trans_lt hLimit]
  rw [div_lt_iff₀ hU]
  simpa only [mul_comm r U] using (div_lt_iff₀ hr).mp hlt

end InternalWaveSpeed
