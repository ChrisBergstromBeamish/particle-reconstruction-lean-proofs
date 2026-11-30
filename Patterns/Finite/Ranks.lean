import Mathlib

/-!
# Ranks, determinants and the count of constants (agent A, LEAN-2A)

Certified module; imports only `Mathlib`.

Ranks are dimensions of row spans over `ℚ` (contract D1: "Ranks are dimensions of row
spans over ℚ"); `Matrix.rank` equals the row-span dimension
(`Matrix.rank_eq_finrank_span_row`). Each design matrix is the logarithmic
sensitivity matrix printed in, or computed from, the cited forward equations. A row
enters a matrix only where the source gives its forward equation; a missing
forward equation is not entered as a row of zero derivatives (C515), and an empty
eligible set is a matrix with zero rows.

Claims: Q.SCALE (Q412-473), F.RANK (F634-650), S ranks (S486-497, S640), C.RANK
(C513-517), I.RANK (I616-626), G.RANK (G505-518), E.RANK (E493-502), T.REG and
T.RANK (T364-435, T500-514), T.SHEAR's 20 freedoms (T380).
-/

namespace Patterns.Finite.Ranks

/-! ## Rank tools -/

/-- Rows linearly independent ⇒ rank = number of rows. -/
theorem rank_of_li_rows {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (Fin m) n ℚ) (h : LinearIndependent ℚ M.row) : M.rank = m := by
  rw [h.rank_matrix, Fintype.card_fin]

/-- A nonzero `m × m` minor (columns `c`) gives rank `m`. -/
theorem rank_of_minor {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (Fin m) n ℚ) (c : Fin m → n)
    (h : (M.submatrix id c).det ≠ 0) : M.rank = m := by
  apply rank_of_li_rows
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero h
  exact LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ c) hli

/-- A matrix with no rows has rank zero. -/
theorem rank_no_rows {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix (Fin 0) n ℚ) :
    M.rank = 0 := by
  have := Matrix.rank_le_card_height M
  simpa using this

/-! ## Q.SCALE (Q412-473): columns `(L, v, α, κ, s_*)` -/

/-- The normalized-ratio row: numerator and denominator have the same row
`(0,0,0,1,1)`, so their difference is zero (Q414). -/
def qRatioRow : Matrix (Fin 1) (Fin 5) ℚ := Matrix.of ![![0, 0, 0, 1 - 1, 1 - 1]]

/-- The prospective absolute-increment row `∂ ln|mκs_*|/∂ ln c = (0,0,0,1,1)` (Q412). -/
def qAbsolute : Matrix (Fin 1) (Fin 5) ℚ := Matrix.of ![![0, 0, 0, 1, 1]]

/-- The absolute row with the stopping slope `S_V = 2π/κ`, row `(0,0,0,-1,0)` (Q414). -/
def qAbsStop : Matrix (Fin 2) (Fin 5) ℚ := Matrix.of ![![0, 0, 0, 1, 1], ![0, 0, 0, -1, 0]]

/-- The resolving set (4) at Q466-470. With `n, r` registered preparation data, the
readings `(ℓ, ωₙ, E_c, q_c, Δ)` have forward equations `ℓ = L`, `ωₙ = nπv/L`,
`E_c = αLωₙ²r²/2 = αn²π²v²r²/(2L)`, `q_c = κE_c/ωₙ = καnπvr²/2`, `Δ = κs_*`; their
logarithmic derivatives with respect to `(L, v, α, κ, s_*)` are these rows. -/
def qResolving : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of ![![1, 0, 0, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 2, 1, 0, 0], ![0, 1, 1, 1, 0], ![0, 0, 0, 1, 1]]

theorem q_ratio_rank : qRatioRow.rank = 0 := by
  have : qRatioRow = 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [qRatioRow]
  rw [this, Matrix.rank_zero]

theorem q_absolute_rank : qAbsolute.rank = 1 := by
  apply rank_of_minor qAbsolute ![3]
  simp [qAbsolute, Matrix.det_unique]

theorem q_abs_stop_rank : qAbsStop.rank = 2 := by
  apply rank_of_minor qAbsStop ![3, 4]
  simp [qAbsStop, Matrix.det_fin_two]

theorem q_resolving_det : qResolving.det = 1 := by
  unfold qResolving
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

theorem q_resolving_rank : qResolving.rank = 5 := by
  apply rank_of_minor qResolving id
  have : qResolving.submatrix id id = qResolving := rfl
  rw [this, q_resolving_det]; norm_num

/-- Q.SCALE: the four designs have ranks `0, 1, 2, 5`. -/
theorem q_design_ranks :
    (qRatioRow.rank, qAbsolute.rank, qAbsStop.rank, qResolving.rank) = (0, 1, 2, 5) := by
  rw [q_ratio_rank, q_absolute_rank, q_abs_stop_rank, q_resolving_rank]

/-! ## F.RANK (F634-650): columns `(L, v, 𝓘)` -/

def fRows : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![-1, 1, 0], ![-2, 2, 1], ![1, 0, 0]]

def fFirst1 : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![-1, 1, 0]]
def fFirst2 : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![-1, 1, 0], ![-2, 2, 1]]

/-- F.RANK: the frequency row, then the energy-at-amplitude row, then the length row
give successive ranks `1, 2, 3`; the physical-anchor matrix has zero rows, rank 0. -/
theorem f_successive_ranks (M0 : Matrix (Fin 0) (Fin 3) ℚ) :
    M0.rank = 0 ∧ fFirst1.rank = 1 ∧ fFirst2.rank = 2 ∧ fRows.rank = 3 := by
  refine ⟨rank_no_rows M0, ?_, ?_, ?_⟩
  · apply rank_of_minor fFirst1 ![0]; simp [fFirst1, Matrix.det_unique]
  · apply rank_of_minor fFirst2 ![1, 2]; simp [fFirst2, Matrix.det_fin_two]
  · apply rank_of_minor fRows ![0, 1, 2]; simp [fRows, Matrix.det_fin_three]

/-- F.RANK: every indexed local frequency gives the same row `(-1,1,0)`:
`ln(dπv/L) = ln(dπ) + ln v - ln L` for every fixed gap `d` and positive `L, v`. -/
theorem f_frequency_row_same (d : ℕ) (hd : 0 < d) (L v : ℝ) (hL : 0 < L) (hv : 0 < v) :
    Real.log ((d:ℝ) * Real.pi * v / L) = Real.log ((d:ℝ) * Real.pi) + Real.log v - Real.log L := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : (0:ℝ) < (d:ℝ) * Real.pi := mul_pos hd' Real.pi_pos
  rw [Real.log_div (by positivity) hL.ne', Real.log_mul h1.ne' hv.ne']

/-! ## Spin (S486-497, S640): columns `(I, Ω, s_*)` -/

def sCal : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![0, 0, 1]]
def sProspective : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![-1, -1, 1]]

/-- Spin: eligible rank `0/3` registered and `0/2` physical (zero eligible rows), CAL
rank one, prospective rank three (its determinant is nonzero). -/
theorem s_ranks (R3 : Matrix (Fin 0) (Fin 3) ℚ) (R2 : Matrix (Fin 0) (Fin 2) ℚ) :
    R3.rank = 0 ∧ R2.rank = 0 ∧ sCal.rank = 1 ∧ sProspective.rank = 3 ∧ sProspective.det = 1 := by
  have hdet : sProspective.det = 1 := by simp [sProspective, Matrix.det_fin_three]
  refine ⟨rank_no_rows R3, rank_no_rows R2, ?_, ?_, hdet⟩
  · apply rank_of_minor sCal ![2]; simp [sCal, Matrix.det_unique]
  · apply rank_of_minor sProspective id
    have : sProspective.submatrix id id = sProspective := rfl
    rw [this, hdet]; norm_num

/-! ## C.RANK (C513-517): columns `(a, ν, M)`, readings `(ℓ, ω_h, E_ref)` -/

def cProspective : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 2, 1]]

theorem c_ranks (R : Matrix (Fin 0) (Fin 3) ℚ) :
    R.rank = 0 ∧ cProspective.det = 1 ∧ cProspective.rank = 3 := by
  have hdet : cProspective.det = 1 := by simp [cProspective, Matrix.det_fin_three]
  refine ⟨rank_no_rows R, hdet, ?_⟩
  apply rank_of_minor cProspective id
  have : cProspective.submatrix id id = cProspective := rfl
  rw [this, hdet]; norm_num

/-! ## I.RANK (I616-626): the nuisance block -/

/-- The nuisance block `2 • Id_m` (natural-number scalar, as in contract D1) is invertible. -/
theorem two_smul_one_isUnit (m : ℕ) : IsUnit (2 • (1 : Matrix (Fin m) (Fin m) ℚ)) := by
  have h : (2 • (1 : Matrix (Fin m) (Fin m) ℚ)) = ((2:ℕ):ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ) :=
    (Nat.cast_smul_eq_nsmul ℚ 2 _).symm
  rw [h, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- I.RANK, contract D1 `nuisance_amplitude_rank`: with `m` free amplitudes the
nuisance block `2·Id_m` makes the full design rank `m`. -/
theorem nuisance_amplitude_rank (m : ℕ) (M : Matrix (Fin m) (Fin 4) ℚ) :
    (Matrix.fromCols M (2 • (1 : Matrix (Fin m) (Fin m) ℚ))).rank = m := by
  apply le_antisymm
  · have := Matrix.rank_le_card_height (Matrix.fromCols M (2 • (1 : Matrix (Fin m) (Fin m) ℚ)))
    simpa using this
  · have h1 : (2 • (1 : Matrix (Fin m) (Fin m) ℚ)).rank = m := by
      rw [Matrix.rank_of_isUnit _ (two_smul_one_isUnit m), Fintype.card_fin]
    have h2 : Matrix.fromCols M (2 • (1 : Matrix (Fin m) (Fin m) ℚ)) *
        Matrix.fromRows (0 : Matrix (Fin 4) (Fin m) ℚ) (1 : Matrix (Fin m) (Fin m) ℚ) =
        2 • (1 : Matrix (Fin m) (Fin m) ℚ) := by
      rw [Matrix.fromCols_mul_fromRows]; simp
    calc m = (2 • (1 : Matrix (Fin m) (Fin m) ℚ)).rank := h1.symm
      _ = (Matrix.fromCols M (2 • (1 : Matrix (Fin m) (Fin m) ℚ)) *
            Matrix.fromRows (0 : Matrix (Fin 4) (Fin m) ℚ) (1 : Matrix (Fin m) (Fin m) ℚ)).rank := by
          rw [h2]
      _ ≤ (Matrix.fromCols M (2 • (1 : Matrix (Fin m) (Fin m) ℚ))).rank :=
          Matrix.rank_mul_le_left _ _

/-- I.RANK: the marginal rank of the four constants is `m - m = 0`, including `m = 39`. -/
theorem nuisance_marginal_rank (m : ℕ) (M : Matrix (Fin m) (Fin 4) ℚ) :
    (Matrix.fromCols M (2 • (1 : Matrix (Fin m) (Fin m) ℚ))).rank -
      (2 • (1 : Matrix (Fin m) (Fin m) ℚ)).rank = 0 := by
  rw [nuisance_amplitude_rank, Matrix.rank_of_isUnit _ (two_smul_one_isUnit m), Fintype.card_fin]
  simp

theorem nuisance_marginal_rank_39 (M : Matrix (Fin 39) (Fin 4) ℚ) :
    (Matrix.fromCols M (2 • (1 : Matrix (Fin 39) (Fin 39) ℚ))).rank = 39 :=
  nuisance_amplitude_rank 39 M

/-! ## G.RANK (G505-518): columns `(a, v, λ, χ)` -/

/-- G.RANK at `λχ = 1`: rows `(-2,2,0,0)` (perpendicular) and `(-2,2,1/2,1/2)` (parallel). -/
def gDesign : Matrix (Fin 2) (Fin 4) ℚ := Matrix.of ![![-2, 2, 0, 0], ![-2, 2, 1/2, 1/2]]

theorem g_design_rank : gDesign.rank = 2 := by
  apply rank_of_minor gDesign ![1, 2]; simp [gDesign, Matrix.det_fin_two]

/-- G.RANK at every positive `Λ = λχ`: the parallel row is `(-2,2,Λ/(1+Λ),Λ/(1+Λ))`,
and the two-frequency design has rank two. -/
theorem g_design_rank_general (Λ : ℚ) (hΛ : 0 < Λ) :
    (Matrix.of ![![-2, 2, 0, 0], ![-2, 2, Λ/(1+Λ), Λ/(1+Λ)]] : Matrix (Fin 2) (Fin 4) ℚ).rank = 2 := by
  apply rank_of_minor _ ![1, 2]
  have h1 : (0:ℚ) < 1 + Λ := by linarith
  have hdet : ((Matrix.of ![![-2, 2, 0, 0], ![-2, 2, Λ/(1+Λ), Λ/(1+Λ)]] :
      Matrix (Fin 2) (Fin 4) ℚ).submatrix id ![1, 2]).det = 2 * (Λ/(1+Λ)) := by
    rw [Matrix.det_fin_two]; simp
  rw [hdet]
  positivity

/-- G.RANK: eligible rank `0/4` intrinsic and `0/5` including `G`. -/
theorem g_eligible_ranks (R4 : Matrix (Fin 0) (Fin 4) ℚ) (R5 : Matrix (Fin 0) (Fin 5) ℚ) :
    R4.rank = 0 ∧ R5.rank = 0 := ⟨rank_no_rows R4, rank_no_rows R5⟩

/-! ## E.RANK (E493-502): readings `(D, ωₙ, H_E, Δz, |F₀|)` -/

def ecDesign : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     -1, 1, 0, 0, 0;
     -2, 2, 1, 0, 0;
     0, 0, 0, 0, -1;
     0, 0, 0, 1, 1]

theorem ec_design_det : ecDesign.det = 1 := by
  unfold ecDesign
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

theorem ec_design_rank (R : Matrix (Fin 0) (Fin 5) ℚ) : ecDesign.rank = 5 ∧ R.rank = 0 := by
  refine ⟨?_, rank_no_rows R⟩
  apply rank_of_minor ecDesign id
  have : ecDesign.submatrix id id = ecDesign := rfl
  rw [this, ec_design_det]; norm_num

/-! ## T.REG, T.RANK (T364-435) -/

/-- The 27 physical constants of the register T368-376, in space order. -/
inductive PhysicalScale
  | LQ | vQ | αQ | κQ | sQ
  | aC | νC | MC
  | LF | vF | IF
  | ΩS | sS
  | aI | vI | κI | C
  | aG | vG | κG | lamG | G
  | RE | cE | κE | g | η
  deriving DecidableEq, Fintype, Repr

/-- The 28 registered entries: the 27 physical constants and the spin amplitude
convention `I_S` (T371, T376). -/
inductive RegisteredScale
  | phys (x : PhysicalScale)
  | IS
  deriving DecidableEq, Fintype

/-- The 25 intrinsic constants: all but the external `C` and `G` (T376). -/
def intrinsic (x : PhysicalScale) : Bool := x ≠ PhysicalScale.C && x ≠ PhysicalScale.G

/-- Block sizes `5,3,3,2,4,5,5` of T368-374. -/
theorem physical_scale_count :
    Fintype.card PhysicalScale = 27 ∧ Fintype.card RegisteredScale = 28 ∧
    (Finset.univ.filter (fun x : PhysicalScale => intrinsic x = true)).card = 25 ∧
    5 + 3 + 3 + 2 + 4 + 5 + 5 = 27 := by
  refine ⟨rfl, rfl, by decide, rfl⟩

/-- The three historical rows of T407-414: oil `F₁ = κ_Q s_Q`, voltage `F₂ = 2π/κ_Q`
(times a fixed conversion), torsion `F₃ = G ΔS/K_tor`, as logarithmic derivatives
on the 27 columns (24 zero columns). -/
def historical : Matrix (Fin 3) PhysicalScale ℚ := fun i x =>
  match i.val, x with
  | 0, .κQ => 1
  | 0, .sQ => 1
  | 1, .κQ => -1
  | 2, .G => 1
  | _, _ => 0

open PhysicalScale in
/-- The minor on the columns `(κ_Q, s_Q, G)`. -/
def historicalMinor : Matrix (Fin 3) (Fin 3) ℚ := historical.submatrix id ![κQ, sQ, G]

/-- Contract D1 `historical_determinant`. -/
theorem historical_determinant : Matrix.det historicalMinor = (1 : ℚ) := by
  simp [historicalMinor, historical, Matrix.det_fin_three]

open PhysicalScale in
/-- The rows of every column other than `κ_Q, s_Q, G` vanish (24 zero columns). -/
theorem historical_zero_columns :
    (Finset.univ.filter (fun x : PhysicalScale => ∀ i, historical i x = 0)).card = 24 := by
  decide

/-- Bit `i` of the mask `m` (oil = bit 0, voltage = bit 1, torsion = bit 2, the
program's `mask & (1<<i)` order at T666-676). -/
def bit (m i : ℕ) : Bool := decide (m / 2 ^ i % 2 = 1)

/-- The eligible rows of the historical subset with mask `m`. An unselected row is the
zero row, which adds nothing to the row span. -/
def rowsFor (m : ℕ) : Matrix (Fin 3) PhysicalScale ℚ :=
  fun i => if bit m i.val then historical i else 0

/-- Row rank, the dimension of the row span over `ℚ`. -/
noncomputable def rowRank (M : Matrix (Fin 3) PhysicalScale ℚ) : ℕ := M.rank

/-- Zero rows do not change the row span: if the rows `M (e i)` have a nonzero `k × k`
minor and every other row of `M` is zero, `M` has rank `k`. -/
theorem rank_of_selected {k : ℕ} (M : Matrix (Fin 3) PhysicalScale ℚ) (e : Fin k → Fin 3)
    (c : Fin k → PhysicalScale)
    (hdet : ((Matrix.of fun i => M (e i)).submatrix id c).det ≠ 0)
    (hzero : ∀ j, (∀ i, e i ≠ j) → M j = 0) : M.rank = k := by
  have hA : (Matrix.of fun i => M (e i)).rank = k := rank_of_minor _ c hdet
  have hspan : Submodule.span ℚ (Set.range M.row) =
      Submodule.span ℚ (Set.range (Matrix.of fun i => M (e i)).row) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        exact Submodule.subset_span ⟨i, rfl⟩
      · push_neg at hj
        have : M j = 0 := hzero j hj
        show M.row j ∈ _
        rw [show M.row j = M j from rfl, this]
        exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro x ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, hspan, ← Matrix.rank_eq_finrank_span_row, hA]

open PhysicalScale in
/-- Contract D1 `historical_subset_ranks`. -/
theorem historical_subset_ranks :
    List.map (fun m => rowRank (rowsFor m)) (List.range 8) =
      [0,1,1,2,1,2,2,3] := by
  have r0 : rowRank (rowsFor 0) = 0 := by
    apply rank_of_selected (k := 0) _ ![] ![] (by simp)
    intro j _; funext x; fin_cases j <;> simp [rowsFor, bit]
  have r1 : rowRank (rowsFor 1) = 1 := by
    apply rank_of_selected _ ![0] ![κQ] (by simp [rowsFor, bit, historical, Matrix.det_unique])
    intro j hj; fin_cases j
    · exact absurd rfl (hj 0)
    · funext x; simp [rowsFor, bit]
    · funext x; simp [rowsFor, bit]
  have r2 : rowRank (rowsFor 2) = 1 := by
    apply rank_of_selected _ ![1] ![κQ] (by simp [rowsFor, bit, historical, Matrix.det_unique])
    intro j hj; fin_cases j
    · funext x; simp [rowsFor, bit]
    · exact absurd rfl (hj 0)
    · funext x; simp [rowsFor, bit]
  have r3 : rowRank (rowsFor 3) = 2 := by
    apply rank_of_selected _ ![0, 1] ![κQ, sQ]
      (by simp [rowsFor, bit, historical, Matrix.det_fin_two])
    intro j hj; fin_cases j
    · exact absurd rfl (hj 0)
    · exact absurd rfl (hj 1)
    · funext x; simp [rowsFor, bit]
  have r4 : rowRank (rowsFor 4) = 1 := by
    apply rank_of_selected _ ![2] ![G] (by simp [rowsFor, bit, historical, Matrix.det_unique])
    intro j hj; fin_cases j
    · funext x; simp [rowsFor, bit]
    · funext x; simp [rowsFor, bit]
    · exact absurd rfl (hj 0)
  have r5 : rowRank (rowsFor 5) = 2 := by
    apply rank_of_selected _ ![0, 2] ![κQ, G]
      (by simp [rowsFor, bit, historical, Matrix.det_fin_two])
    intro j hj; fin_cases j
    · exact absurd rfl (hj 0)
    · funext x; simp [rowsFor, bit]
    · exact absurd rfl (hj 1)
  have r6 : rowRank (rowsFor 6) = 2 := by
    apply rank_of_selected _ ![1, 2] ![κQ, G]
      (by simp [rowsFor, bit, historical, Matrix.det_fin_two])
    intro j hj; fin_cases j
    · funext x; simp [rowsFor, bit]
    · exact absurd rfl (hj 0)
    · exact absurd rfl (hj 1)
  have r7 : rowRank (rowsFor 7) = 3 := by
    apply rank_of_selected _ ![0, 1, 2] ![κQ, sQ, G]
      (by simp [rowsFor, bit, historical, Matrix.det_fin_three])
    intro j hj; fin_cases j
    · exact absurd rfl (hj 0)
    · exact absurd rfl (hj 1)
    · exact absurd rfl (hj 2)
  simp [List.range_succ, r0, r1, r2, r3, r4, r5, r6, r7]

/-- `rowsFor 7` is the full historical matrix. -/
theorem rowsFor_seven : rowsFor 7 = historical := by
  funext i x; fin_cases i <;> simp [rowsFor, bit]

/-- Contract D1 `physical_scale_count`: 27 physical, 28 registered, 24 remaining. -/
theorem physical_scale_count_D1 :
    Fintype.card PhysicalScale = 27 ∧ Fintype.card RegisteredScale = 28 ∧
    Fintype.card PhysicalScale - rowRank (rowsFor 7) = 24 := by
  have r7 : rowRank (rowsFor 7) = 3 := by
    have h := historical_subset_ranks
    simp [List.range_succ] at h
    exact h.2.2.2.2.2.2.2
  refine ⟨rfl, rfl, ?_⟩
  rw [r7]; rfl

/-- T.RANK: the remaining directions. The log-scale directions that leave the three
historical readings unchanged form the kernel of the row map, of dimension
`27 - 3 = 24`; removing the external `C` leaves 23 intrinsic ones (T430-431). -/
theorem remaining_directions :
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin historical)) = 24 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin historical)
  have hr : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin historical)) = 3 := by
    have := physical_scale_count_D1.2.2
    have r7 : historical.rank = 3 := by
      apply rank_of_minor _ ![PhysicalScale.κQ, PhysicalScale.sQ, PhysicalScale.G]
      have : historical.submatrix id ![PhysicalScale.κQ, PhysicalScale.sQ, PhysicalScale.G] =
        historicalMinor := rfl
      rw [this, historical_determinant]; norm_num
    rw [Matrix.finrank_range_mulVecLin]; exact r7
  rw [hr, Module.finrank_fintype_fun_eq_card] at h
  have : Fintype.card PhysicalScale = 27 := rfl
  omega

/-- T430-431: of the 24 remaining directions, 23 are intrinsic: the 25 intrinsic constants
less the two fixed ones, `κ_Q` and `s_Q`. -/
theorem intrinsic_remaining :
    (Finset.univ.filter (fun x : PhysicalScale =>
      intrinsic x = true ∧ x ≠ PhysicalScale.κQ ∧ x ≠ PhysicalScale.sQ)).card = 23 := by
  decide

/-- T.RANK (T427-428): any positive multiplier on the 24 other constants preserves the
three anchor readings, which depend only on `κ_Q, s_Q, G`. -/
theorem multiplier_family_preserves (c t : PhysicalScale → ℝ) (ΔS K : ℝ)
    (ht : t PhysicalScale.κQ = 1 ∧ t PhysicalScale.sQ = 1 ∧ t PhysicalScale.G = 1) :
    let c' := fun x => t x * c x
    (c' .κQ * c' .sQ, 2 * Real.pi / c' .κQ, c' .G * ΔS / K) =
      (c .κQ * c .sQ, 2 * Real.pi / c .κQ, c .G * ΔS / K) := by
  intro c'
  simp only [c', ht.1, ht.2.1, ht.2.2, one_mul]

/-- T.RANK (T426): with oil alone `(κ_Q, s_Q) ↦ (tκ_Q, s_Q/t)` preserves its reading. -/
theorem oil_alone_family (κ s t : ℝ) (ht : t ≠ 0) : (t * κ) * (s / t) = κ * s := by
  field_simp

/-! ## T.SHEAR, T380: five fixed column sums leave 20 freedoms -/

/-- The column-sum map of a `5 × 5` assignment. -/
def colSums : Matrix (Fin 5) (Fin 5) ℚ →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun A j := ∑ i, A i j
  map_add' A B := by ext j; simp [Finset.sum_add_distrib]
  map_smul' c A := by ext j; simp [Finset.mul_sum]

theorem colSums_surjective : Function.Surjective colSums := by
  intro v
  refine ⟨Matrix.of (fun i j => if i = 0 then v j else 0), ?_⟩
  ext j
  simp [colSums, Fin.sum_univ_succ]

/-- T380: the assignments with five prescribed column sums form an affine space whose
direction (the kernel of the column-sum map) has dimension 20. -/
theorem five_column_sums_freedoms : Module.finrank ℚ (LinearMap.ker colSums) = 20 := by
  have h := LinearMap.finrank_range_add_finrank_ker colSums
  rw [LinearMap.range_eq_top.mpr colSums_surjective, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_matrix] at h
  simp at h
  omega

end Patterns.Finite.Ranks

section Axioms
open Patterns.Finite.Ranks
#print axioms rank_of_li_rows
#print axioms rank_of_minor
#print axioms rank_no_rows
#print axioms q_ratio_rank
#print axioms q_absolute_rank
#print axioms q_abs_stop_rank
#print axioms q_resolving_det
#print axioms q_resolving_rank
#print axioms q_design_ranks
#print axioms f_successive_ranks
#print axioms f_frequency_row_same
#print axioms s_ranks
#print axioms c_ranks
#print axioms two_smul_one_isUnit
#print axioms nuisance_amplitude_rank
#print axioms nuisance_marginal_rank
#print axioms nuisance_marginal_rank_39
#print axioms g_design_rank
#print axioms g_design_rank_general
#print axioms g_eligible_ranks
#print axioms ec_design_det
#print axioms ec_design_rank
#print axioms physical_scale_count
#print axioms historical_determinant
#print axioms historical_zero_columns
#print axioms rank_of_selected
#print axioms historical_subset_ranks
#print axioms rowsFor_seven
#print axioms physical_scale_count_D1
#print axioms remaining_directions
#print axioms intrinsic_remaining
#print axioms multiplier_family_preserves
#print axioms oil_alone_family
#print axioms colSums_surjective
#print axioms five_column_sums_freedoms
end Axioms
