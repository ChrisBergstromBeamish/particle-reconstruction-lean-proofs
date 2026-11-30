import Pilot.P.Lemmas
import Pilot.P.Constants
import Patterns.Finite.Flavour

/-!
# Pilot.P.ManualFlavour (track P, written by hand; why not generated)

`gen_system.py` writes systems of real unknowns with log-linear equalities and linear bounds.
Two parts of the flavour data on file are of neither kind, so they are written here:

1. **The exact surviving spacing set.** The documents derive that `Ω_F = π v_F/L_F` lies in the
   disconnected set `[5.284, 508.7/96] ∪ ⋃_{k≥2} [5.284/k, 5.302/k]` rad ns⁻¹ (T228-236, F516-550;
   certified as `Patterns.Finite.Flavour.passes` and `four_window_set`). `Pilot.Fits.Constants`
   carries this constraint at the strength of its upper bound `v_F/L_F ≤ 5087/(960π)` only
   (F.PRINT.SPEED), because a union of intervals is not a conjunction of linear bounds. The
   theorem `exact_set_kept` shows that every "not yet fixed" partner of `Pilot.Unfixed.Constants`
   keeps the spacing exactly, so it also satisfies the exact set whenever the original point does.

2. **The discrete flavour aliases (P5, P2).** The four meson rates fix neither the integer gaps
   `d_i = |m_i - n_i|` nor the mode numbers `m_i, n_i` nor `Ω_F` (T236: "The supplied rates impose a
   constraint and fix no universal numerical combination"; F.ALIAS, F537-539, F642-646). The
   system `FlavourAlias` has the unknowns `(Ω, m, n)`, its fits predicate is the documents'
   derivation at its strength (each `|m_i - n_i| Ω` in window `i`, positive mode numbers), and the
   U1/U2 theorems are proved here.

Premises (rule 7), as named hypotheses of the predicate, not axioms: the four rate windows
(evaluated, IMPORT; T231-232), the forward equation `rate_i = d_i Ω_F` (MX-P05, IMPORT) on the
MX-P06 carried-clock branch (UNTRACED), positive mode numbers of the fixed-end interval (F0,
UNTRACED; B3 F). The windows are the quoted centres ± one quoted uncertainty, as F.GAPS uses them.
-/

open Pilot.Lin

namespace Pilot.P.ManualFlavour

open Pilot.P.Constants

/-! ## 1. The exact surviving spacing set and the constants -/

/-- A shift orthogonal to every anchor and constraint gives a partner that fits, keeps every
constraint's value exactly, and differs in `x`. -/
theorem partner_keeps_constraints (k : Idx → ℚ) (x : Idx)
    (hk : (∀ o, onFile o = true → qdot (row o) k = 0) ∧ (∀ c, qdot (conRow c) k = 0))
    (hx : k x ≠ 0) (v : Obs → ℝ) (b : Con → ℝ) (θ : Idx → ℝ) (h : Pilot.Fits.Constants v b θ) :
    ∃ θ', Pilot.Fits.Constants v b θ' ∧ (∀ c, dot (conRow c) θ' = dot (conRow c) θ) ∧ θ' x ≠ θ x :=
  ⟨θ + toReal k, fits_shift v b θ h k hk.1 hk.2, fun c => dot_add_of_qdot_zero _ _ (hk.2 c) θ,
   add_toReal_ne θ k x hx⟩

/-- Every constant other than `κ_Q, s_Q, G` has a partner that fits all observed data, keeps the
flavour spacing `ln v_F - ln L_F` exactly, and differs in that constant. -/
theorem spacing_kept (x : Idx) (hx1 : x ≠ .κQ) (hx2 : x ≠ .sQ) (hx3 : x ≠ .G)
    (v : Obs → ℝ) (b : Con → ℝ) (θ : Idx → ℝ) (h : Pilot.Fits.Constants v b θ) :
    ∃ θ', Pilot.Fits.Constants v b θ' ∧ (∀ c, dot (conRow c) θ' = dot (conRow c) θ) ∧ θ' x ≠ θ x := by
  cases x with
  | LQ => exact partner_keeps_constraints k_LQ .LQ k_LQ_orth (by decide +kernel) v b θ h
  | vQ => exact partner_keeps_constraints k_vQ .vQ k_vQ_orth (by decide +kernel) v b θ h
  | αQ => exact partner_keeps_constraints k_αQ .αQ k_αQ_orth (by decide +kernel) v b θ h
  | κQ => exact absurd rfl hx1
  | sQ => exact absurd rfl hx2
  | aC => exact partner_keeps_constraints k_aC .aC k_aC_orth (by decide +kernel) v b θ h
  | νC => exact partner_keeps_constraints k_νC .νC k_νC_orth (by decide +kernel) v b θ h
  | MC => exact partner_keeps_constraints k_MC .MC k_MC_orth (by decide +kernel) v b θ h
  | LF => exact partner_keeps_constraints k_LF .LF k_LF_orth (by decide +kernel) v b θ h
  | vF => exact partner_keeps_constraints k_vF .vF k_vF_orth (by decide +kernel) v b θ h
  | IF => exact partner_keeps_constraints k_IF .IF k_IF_orth (by decide +kernel) v b θ h
  | ΩS => exact partner_keeps_constraints k_ΩS .ΩS k_ΩS_orth (by decide +kernel) v b θ h
  | sS => exact partner_keeps_constraints k_sS .sS k_sS_orth (by decide +kernel) v b θ h
  | aI => exact partner_keeps_constraints k_aI .aI k_aI_orth (by decide +kernel) v b θ h
  | vI => exact partner_keeps_constraints k_vI .vI k_vI_orth (by decide +kernel) v b θ h
  | κI => exact partner_keeps_constraints k_κI .κI k_κI_orth (by decide +kernel) v b θ h
  | C => exact partner_keeps_constraints k_C .C k_C_orth (by decide +kernel) v b θ h
  | aG => exact partner_keeps_constraints k_aG .aG k_aG_orth (by decide +kernel) v b θ h
  | vG => exact partner_keeps_constraints k_vG .vG k_vG_orth (by decide +kernel) v b θ h
  | κG => exact partner_keeps_constraints k_κG .κG k_κG_orth (by decide +kernel) v b θ h
  | lamG => exact partner_keeps_constraints k_lamG .lamG k_lamG_orth (by decide +kernel) v b θ h
  | G => exact absurd rfl hx3
  | RE => exact partner_keeps_constraints k_RE .RE k_RE_orth (by decide +kernel) v b θ h
  | cE => exact partner_keeps_constraints k_cE .cE k_cE_orth (by decide +kernel) v b θ h
  | κE => exact partner_keeps_constraints k_κE .κE k_κE_orth (by decide +kernel) v b θ h
  | g => exact partner_keeps_constraints k_g .g k_g_orth (by decide +kernel) v b θ h
  | η => exact partner_keeps_constraints k_η .η k_η_orth (by decide +kernel) v b θ h

/-- The angular spacing `Ω_F = π v_F/L_F` of a point, in rad ns⁻¹ on the MX-P06 clock branch. -/
noncomputable def omegaF (θ : Idx → ℝ) : ℝ := Real.pi * Real.exp (dot (conRow .flavourSpacing) θ)

/-- The exact derived set, not only its upper bound: if a point fits all observed data and its
spacing lies in the exact surviving set `passes`, the partner of every constant other than
`κ_Q, s_Q, G` fits all observed data, lies in the exact set too, and differs in that constant. -/
theorem exact_set_kept (x : Idx) (hx1 : x ≠ .κQ) (hx2 : x ≠ .sQ) (hx3 : x ≠ .G)
    (v : Obs → ℝ) (b : Con → ℝ) (θ : Idx → ℝ) (h : Pilot.Fits.Constants v b θ)
    (hp : Patterns.Finite.Flavour.passes (omegaF θ)) :
    ∃ θ', Pilot.Fits.Constants v b θ' ∧ Patterns.Finite.Flavour.passes (omegaF θ') ∧ θ' x ≠ θ x := by
  obtain ⟨θ', h', hc, hx⟩ := spacing_kept x hx1 hx2 hx3 v b θ h
  refine ⟨θ', h', ?_, hx⟩
  have e : omegaF θ' = omegaF θ := by unfold omegaF; rw [hc]
  rw [e]; exact hp

/-! ## 2. The discrete flavour aliases -/

/-- The unknowns of the four meson beats: the angular spacing `Ω` and, for each system
`i = K, D, B_d, B_s`, the two occupied mode numbers `m_i, n_i` of the fixed-end interval. -/
structure AliasPoint where
  Ω : ℝ
  m : Fin 4 → ℕ
  n : Fin 4 → ℕ

/-- The gap `d_i = |m_i - n_i|` of system `i` (T229). -/
def gap (p : AliasPoint) (i : Fin 4) : ℕ := Int.natAbs ((p.m i : ℤ) - (p.n i : ℤ))

/-- The beat rate `d_i Ω` of system `i` (T229: cross term `cos[d_i Ω_F τ + δ_i]`). -/
def rate (p : AliasPoint) (i : Fin 4) : ℝ := (gap p i : ℝ) * p.Ω

/-- No window contains zero. -/
theorem zero_not_mem_window (i : Fin 4) : (0:ℝ) ∉ Patterns.Finite.Flavour.window i := by
  match i with
  | 0 => rw [Patterns.Finite.Flavour.window_zero]; norm_num
  | 1 => rw [Patterns.Finite.Flavour.window_one]; norm_num
  | 2 => rw [Patterns.Finite.Flavour.window_two]; norm_num
  | 3 => rw [Patterns.Finite.Flavour.window_three]; norm_num

/-- Dilation by two: `Ω ↦ Ω/2`, every mode number doubled (F538, `dilation_preserves_rates`). -/
noncomputable def dilate2 (p : AliasPoint) : AliasPoint :=
  ⟨p.Ω / 2, fun i => 2 * p.m i, fun i => 2 * p.n i⟩

/-- Common translation of both indices by one (F538, `translation_preserves_gap`). -/
def translate1 (p : AliasPoint) : AliasPoint :=
  ⟨p.Ω, fun i => p.m i + 1, fun i => p.n i + 1⟩

theorem gap_dilate2 (p : AliasPoint) (i : Fin 4) : gap (dilate2 p) i = 2 * gap p i := by
  unfold gap dilate2
  simp only
  rw [show ((2 * p.m i : ℕ) : ℤ) - ((2 * p.n i : ℕ) : ℤ) = 2 * ((p.m i : ℤ) - (p.n i : ℤ)) by
    push_cast; ring]
  rw [Int.natAbs_mul]
  rfl

theorem gap_translate1 (p : AliasPoint) (i : Fin 4) : gap (translate1 p) i = gap p i := by
  unfold gap translate1
  simp only
  rw [show ((p.m i + 1 : ℕ) : ℤ) - ((p.n i + 1 : ℕ) : ℤ) = (p.m i : ℤ) - (p.n i : ℤ) by
    push_cast; ring]

theorem rate_dilate2 (p : AliasPoint) (i : Fin 4) : rate (dilate2 p) i = rate p i := by
  unfold rate
  rw [gap_dilate2]
  simp only [dilate2]
  push_cast
  ring

end Pilot.P.ManualFlavour

namespace Pilot.Fits
open Pilot.P.ManualFlavour in
/-- Fits all observed data on the four meson beats: positive spacing, positive mode numbers, and
each beat rate `|m_i - n_i| Ω` in its window (the four windows of T231-232 at one quoted width,
as F.GAPS intersects them). One definition; every theorem of the system uses it. -/
def FlavourAlias (p : AliasPoint) : Prop :=
  0 < p.Ω ∧ ∀ i : Fin 4, 1 ≤ p.m i ∧ 1 ≤ p.n i ∧ rate p i ∈ Patterns.Finite.Flavour.window i
end Pilot.Fits

namespace Pilot.P.ManualFlavour

theorem gap_pos (p : AliasPoint) (h : Pilot.Fits.FlavourAlias p) (i : Fin 4) : 0 < gap p i := by
  rcases Nat.eq_zero_or_pos (gap p i) with h0 | h0
  · exfalso
    have hm := (h.2 i).2.2
    unfold rate at hm
    rw [h0] at hm
    simp only [Nat.cast_zero, zero_mul] at hm
    exact zero_not_mem_window i hm
  · exact h0

theorem fits_dilate2 (p : AliasPoint) (h : Pilot.Fits.FlavourAlias p) :
    Pilot.Fits.FlavourAlias (dilate2 p) := by
  refine ⟨?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · simp only [dilate2]; linarith [h.1]
  · simp only [dilate2]; have := (h.2 i).1; omega
  · simp only [dilate2]; have := (h.2 i).2.1; omega
  · rw [rate_dilate2]; exact (h.2 i).2.2

theorem fits_translate1 (p : AliasPoint) (h : Pilot.Fits.FlavourAlias p) :
    Pilot.Fits.FlavourAlias (translate1 p) := by
  refine ⟨?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · simp only [translate1]; exact h.1
  · simp only [translate1]; omega
  · simp only [translate1]; omega
  · unfold rate; rw [gap_translate1]; exact (h.2 i).2.2

/-- Non-vacuity: the witness gaps `(1, 2, 96, 3358)` at `Ω = 5.290` (F527-532,
`four_gap_witness`), with `m_i = d_i + 1, n_i = 1`, fit. -/
theorem alias_nonempty : ∃ p : AliasPoint, Pilot.Fits.FlavourAlias p := by
  refine ⟨⟨529/100, fun i => Patterns.Finite.Flavour.witnessGap i + 1, fun _ => 1⟩, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · norm_num
  · simp only; omega
  · simp only; omega
  · have e : gap ⟨529/100, fun i => Patterns.Finite.Flavour.witnessGap i + 1, fun _ => 1⟩ i =
        Patterns.Finite.Flavour.witnessGap i := by
      unfold gap; simp only
      rw [show ((Patterns.Finite.Flavour.witnessGap i + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) =
          ((Patterns.Finite.Flavour.witnessGap i : ℕ) : ℤ) by push_cast; ring]
      exact Int.natAbs_natCast _
    unfold rate; rw [e]
    exact Patterns.Finite.Flavour.four_gap_witness i

end Pilot.P.ManualFlavour

/-! ## U1: not yet fixed (each assumes `Pilot.Fits.FlavourAlias` only) -/

namespace Pilot.Unfixed.FlavourAlias
open Pilot.P.ManualFlavour

/-- `Ω_F` is not yet fixed by the four rates: every fitting point has a fitting partner with a
different spacing (the dilation by two). -/
theorem spacing (p : AliasPoint) (h : Pilot.Fits.FlavourAlias p) :
    ∃ p', Pilot.Fits.FlavourAlias p' ∧ p'.Ω ≠ p.Ω :=
  ⟨dilate2 p, fits_dilate2 p h, by simp only [dilate2]; linarith [h.1]⟩

/-- No gap `d_i` is fixed: the dilated partner fits and doubles every gap, so it differs in each,
while every predicted rate is unchanged. -/
theorem gap (i : Fin 4) (p : AliasPoint) (h : Pilot.Fits.FlavourAlias p) :
    ∃ p', Pilot.Fits.FlavourAlias p' ∧ (∀ j, rate p' j = rate p j) ∧
      Pilot.P.ManualFlavour.gap p' i ≠ Pilot.P.ManualFlavour.gap p i := by
  refine ⟨dilate2 p, fits_dilate2 p h, fun j => rate_dilate2 p j, ?_⟩
  rw [gap_dilate2]
  have := gap_pos p h i
  omega

/-- No mode number `m_i` is fixed, even with `Ω` and every gap held: the common translation of
both indices fits and changes `m_i`. -/
theorem mode_m (i : Fin 4) (p : AliasPoint) (h : Pilot.Fits.FlavourAlias p) :
    ∃ p', Pilot.Fits.FlavourAlias p' ∧ p'.Ω = p.Ω ∧
      (∀ j, Pilot.P.ManualFlavour.gap p' j = Pilot.P.ManualFlavour.gap p j) ∧ p'.m i ≠ p.m i :=
  ⟨translate1 p, fits_translate1 p h, rfl, fun j => gap_translate1 p j, by simp [translate1]⟩

/-- No mode number `n_i` is fixed, even with `Ω` and every gap held. -/
theorem mode_n (i : Fin 4) (p : AliasPoint) (h : Pilot.Fits.FlavourAlias p) :
    ∃ p', Pilot.Fits.FlavourAlias p' ∧ p'.Ω = p.Ω ∧
      (∀ j, Pilot.P.ManualFlavour.gap p' j = Pilot.P.ManualFlavour.gap p j) ∧ p'.n i ≠ p.n i :=
  ⟨translate1 p, fits_translate1 p h, rfl, fun j => gap_translate1 p j, by simp [translate1]⟩

end Pilot.Unfixed.FlavourAlias

/-! ## U2: the observations that would fix (each assumes the fits predicate and equalities only) -/

namespace Pilot.Fixes.FlavourAlias
open Pilot.P.ManualFlavour

/-- Independently resolved indices `(m, n)` (P2, T708: "Resolve (m,n,τ)") fix every gap. -/
theorem gaps (p p' : AliasPoint) (hp : Pilot.Fits.FlavourAlias p) (hp' : Pilot.Fits.FlavourAlias p')
    (hm : p.m = p'.m) (hn : p.n = p'.n) :
    Pilot.P.ManualFlavour.gap p = Pilot.P.ManualFlavour.gap p' := by
  funext i
  unfold Pilot.P.ManualFlavour.gap
  rw [hm, hn]

/-- Resolved indices of the kaon pair together with its beat rate read as a value (T708: "test
δω = |m-n|πv_F/L_F") fix `Ω_F`: two fitting points that agree on the indices and on that rate
agree on the spacing. -/
theorem spacing (p p' : AliasPoint) (hp : Pilot.Fits.FlavourAlias p) (hp' : Pilot.Fits.FlavourAlias p')
    (hm : p.m = p'.m) (hn : p.n = p'.n) (hr : rate p 0 = rate p' 0) : p.Ω = p'.Ω := by
  have hg : Pilot.P.ManualFlavour.gap p 0 = Pilot.P.ManualFlavour.gap p' 0 := by
    unfold Pilot.P.ManualFlavour.gap; rw [hm, hn]
  have hpos : (0:ℝ) < (Pilot.P.ManualFlavour.gap p 0 : ℝ) := by
    exact_mod_cast gap_pos p hp 0
  unfold rate at hr
  rw [← hg] at hr
  exact mul_left_cancel₀ hpos.ne' hr

end Pilot.Fixes.FlavourAlias

#print axioms Pilot.P.ManualFlavour.exact_set_kept
#print axioms Pilot.P.ManualFlavour.alias_nonempty
#print axioms Pilot.Unfixed.FlavourAlias.spacing
#print axioms Pilot.Unfixed.FlavourAlias.gap
#print axioms Pilot.Unfixed.FlavourAlias.mode_m
#print axioms Pilot.Unfixed.FlavourAlias.mode_n
#print axioms Pilot.Fixes.FlavourAlias.gaps
#print axioms Pilot.Fixes.FlavourAlias.spacing
