import Pilot.P.Lemmas
import Pilot.P.Constants
import Pilot.P.InertiaHiggs
import Pilot.P.P4Yield
import Pilot.P.SpinStores
import Pilot.P.ManualFlavour
import Patterns.Finite.Algebra
import Patterns.Finite.Flavour

/-!
# Pilot.P.ManualLeaves (track P, written by hand)

The leaves of track P (gaps P1 to P9 of contract E2), the splits that are theorems, the proofs of
the leaves of kind M, the claims proved for every value of a relationship not yet derived
(`Pilot.ForAll`, brief section 6a, the author's `msg_811`), and the two-value theorems for those
relationships (`Pilot.Unfixed.ClosingP1`, `Pilot.Unfixed.SeparationP8`).

Conventions.
* A leaf of kind **H** is a premise on file: one entry of contract B2 or of the LEAN-2A section 16
  table, at its rule-7 label (in its docstring and in `reports/pilot/P/register.json`).
* A leaf of kind **O** is a missing observation. Its proposition is the equality the measurement
  would supply: the model's value of the named quantity equals the value the named measurement
  reads (`model = observed`), or, for a system of `gen_system.py`, the generated observable at a
  point equals the observed value.
* A leaf of kind **R** is a relationship the documents do not derive. The unknown relationship (a
  function or a scalar) is an explicit argument, never a definition with a chosen value (brief 6a).
  The proposition states the form the documents give it; what is not yet understood is which
  function it is.
* A leaf of kind **M** is plain mathematics, proved in `Pilot.Proof`.

Line locators: T = `work/III-patterns.md`, Q/C/F/S/I/G/E = `work/III-pat-{q,col,fl,sp,in,gc,ec}.md`,
contract = `LEAN-1_verification_contract.md` section E2, SR = `work/III-search.md`.
-/

open Pilot.Lin

/-! ## P5: the 27 constants -/

namespace Pilot.Leaf.P5

/-- **H, OBSERVED.** The three anchors on file read their observed values: Millikan 1913 oil drops
(`κ_Q s_Q`), Millikan 1916 stopping slope (`2π/κ_Q`), Cavendish 1798 torsion (`G ΔS/K_tor`).
Premise: B2 `MET`/`DATA` (readings OBSERVED), T389-391, T407-414, T439-471. -/
def H_onFile (θ : Pilot.P.Constants.Idx → ℝ) (v : Pilot.P.Constants.Obs → ℝ) : Prop :=
  ∀ o, Pilot.P.Constants.onFile o = true → dot (Pilot.P.Constants.row o) θ = v o

/-- **H, IMPORT.** The oil-drop force balance `q = (b_drag d/𝓔)(1/t_g + 1/t_F)` (T441), with Stokes
drag and the experimentally determined slip correction as apparatus law. Premise: B2 `MET`. -/
def H_oil_reduction (q b d E tg tF : ℝ) : Prop := q = b * d / E * (1 / tg + 1 / tF)

/-- **H, UNTRACED.** The primitive step of the drop-charge changes is `Δ = κ_Q s_Q`, with the integer
change `d_m` identified by the common step series (T389, T441-443; P5 `q = κ_Q J_Q` and the
primitive reference `m_p = 1`). Premise: B2 `Q0`/`Qref`, CU-P01/P12. -/
def H_primitive_step (Δ κQ sQ : ℝ) : Prop := Δ = κQ * sQ

/-- **H, IMPORT.** The stopping-slope reduction `dV/dν = 2π/κ_Q` from `q V_stop = hν - W`, `q = Δ`,
`h = 2π s_Q` (T390, T452-456). Premise: B2 `MET`, CU-P02/P13. -/
def H_photoelectric (S κQ : ℝ) : Prop := S = 2 * Real.pi / κQ

/-- **H, IMPORT.** The torsion reduction `K_tor Δθ = G ΔS` on the specified source and apparatus
geometry, with the inverse-distance force of inverse-square magnitude and the pendulum calibration
(T391, T460-471, G449-454). Premise: B2 `MET`/`COMP`, OPL-0286. -/
def H_torsion_law (K dθ G dS : ℝ) : Prop := K * dθ = G * dS

/-- **H, IMPORT.** The four meson rate windows (evaluated reductions of tagged decay distributions,
T231-232): the spacing passes the four windows (`Patterns.Finite.Flavour.passes`). Premise: B2 `DATA`,
`F0`; LEAN-2A section 16, Flavour row. -/
def H_flavour_windows (Ω : ℝ) : Prop := Patterns.Finite.Flavour.passes Ω

/-- **H, IMPORT.** The beat forward equation `rate = d Ω_F` (T229; MX-P05). Premise: B2 `Fport`. -/
def H_flavour_beat (rate d Ω : ℝ) : Prop := rate = d * Ω

/-- **H, UNTRACED.** The carried-clock branch: the rate read on the laboratory proper time equals the
rate on the flavour clock (MX-P06, the smooth carried clock). Premise: B2 `Fcarry`. -/
def H_flavour_clock (ωlab ωF : ℝ) : Prop := ωlab = ωF

/-- **H, IMPORT (evaluated).** The Higgs preparation anchor `n_H ν_I √κ_I |A_H| = √(2D_H)` reads its
evaluated value 15.819608(6953) GeV^{1/2} (I429, I457-464). Premise: S126M, HG-P02 (B2 `HG`). -/
def H_higgs (θ : Pilot.P.InertiaHiggs.Idx → ℝ) (v : ℝ) : Prop :=
  dot (Pilot.P.InertiaHiggs.row .higgs) θ = v

/-- **H, UNTRACED.** The bounded two-store scalar branch: the scalar store carries the whole rest
energy, `e_H = D_H` (I429; Algebra.lean `higgs_preparation_combination`). Premise: B2 `HG`. -/
def H_higgs_branch (eH DH : ℝ) : Prop := eH = DH

/-- **H, IMPORT.** The IP3 local clock `q² = 1 - V²/C²` (local special relativity as received), the
forward equation of the candidate `cI_clock` (T510, I475). Premise: B2 `Icarry`, IP3 clock. -/
def H_ip3_clock (q V C : ℝ) : Prop := q ^ 2 = 1 - V ^ 2 / C ^ 2

/-- **H, UNTRACED.** The Forms' forward equations of the 24 candidates: the logarithm of each reading
is the generated row at the constants plus a known offset from the registered preparation data
(mode index, measured amplitude, measured `χ`, registered `q, q_s, λ, C_o`). Premise: B2 `Q0`,
`C0`, `F0`, `S0`, `I0`, `G0`, `E0` (the physical selections, UNTRACED). -/
def H_forms (θ : Pilot.P.Constants.Idx → ℝ) (reading offset : Pilot.P.Constants.Obs → ℝ) : Prop :=
  ∀ c, Pilot.P.Constants.onFile c = false →
    Real.log (reading c) = dot (Pilot.P.Constants.row c) θ + offset c

/-- **O.** The 24 candidate observations of T506-512 (rows in `reports/pilot/P/tables/Constants.json`),
read at the point: each generated observable equals the value its measurement would read. -/
def O_candidates (θ : Pilot.P.Constants.Idx → ℝ) (w : Pilot.P.Constants.Obs → ℝ) : Prop :=
  ∀ c, Pilot.P.Constants.onFile c = false → dot (Pilot.P.Constants.row c) θ = w c

/-- **M.** The exact surviving flavour set is kept by the partners: for every constant other than
`κ_Q, s_Q, G`, every point that fits all observed data and lies in the exact set `passes` has a
partner that fits, lies in the exact set, and differs in that constant. -/
def exact_flavour_set : Prop :=
  ∀ x : Pilot.P.Constants.Idx, x ≠ .κQ → x ≠ .sQ → x ≠ .G →
    ∀ (v : Pilot.P.Constants.Obs → ℝ) (b : Pilot.P.Constants.Con → ℝ) (θ : Pilot.P.Constants.Idx → ℝ),
      Pilot.Fits.Constants v b θ → Patterns.Finite.Flavour.passes (Pilot.P.ManualFlavour.omegaF θ) →
      ∃ θ', Pilot.Fits.Constants v b θ' ∧
        Patterns.Finite.Flavour.passes (Pilot.P.ManualFlavour.omegaF θ') ∧ θ' x ≠ θ x

end Pilot.Leaf.P5

namespace Pilot.Split.P5
open Pilot.P.Constants

/-- P5 full rank: two points that both reproduce the three anchors on file and both read the same
values of the 24 candidate observations are equal in all 27 constants. -/
theorem constants (θ θ' : Idx → ℝ) (v w : Obs → ℝ)
    (h1 : Pilot.Leaf.P5.H_onFile θ v) (h2 : Pilot.Leaf.P5.H_onFile θ' v)
    (h3 : Pilot.Leaf.P5.O_candidates θ w) (h4 : Pilot.Leaf.P5.O_candidates θ' w) : θ = θ' := by
  have a : ∀ o, onFile o = true → dot (row o) θ = dot (row o) θ' :=
    fun o ho => (h1 o ho).trans (h2 o ho).symm
  have c : ∀ o, onFile o = false → dot (row o) θ = dot (row o) θ' :=
    fun o ho => (h3 o ho).trans (h4 o ho).symm
  funext x
  cases x with
  | LQ => exact Pilot.Fixes.Constants.LQ_by_candidates θ θ' (c .cQ_len rfl)
  | vQ => exact Pilot.Fixes.Constants.vQ_by_candidates θ θ' (c .cQ_len rfl) (c .cQ_mode rfl)
  | αQ =>
    exact Pilot.Fixes.Constants.αQ_by_candidates θ θ' (c .cQ_len rfl) (c .cQ_mode rfl) (c .cQ_energy rfl)
  | κQ => exact Pilot.Fixes.Constants.κQ θ θ' (a .voltage rfl)
  | sQ => exact Pilot.Fixes.Constants.sQ θ θ' (a .oil rfl) (a .voltage rfl)
  | aC => exact Pilot.Fixes.Constants.aC_by_candidates θ θ' (c .cC_len rfl)
  | νC => exact Pilot.Fixes.Constants.νC_by_candidates θ θ' (c .cC_mode rfl)
  | MC => exact Pilot.Fixes.Constants.MC_by_candidates θ θ' (c .cC_mode rfl) (c .cC_energy rfl)
  | LF => exact Pilot.Fixes.Constants.LF_by_candidates θ θ' (c .cF_len rfl)
  | vF => exact Pilot.Fixes.Constants.vF_by_candidates θ θ' (c .cF_len rfl) (c .cF_mode rfl)
  | IF => exact Pilot.Fixes.Constants.IF_by_candidates θ θ' (c .cF_mode rfl) (c .cF_energy rfl)
  | ΩS => exact Pilot.Fixes.Constants.ΩS_by_candidates θ θ' (c .cS_beat rfl)
  | sS => exact Pilot.Fixes.Constants.sS_by_candidates θ θ' (c .cS_flip rfl)
  | aI => exact Pilot.Fixes.Constants.aI_by_candidates θ θ' (c .cI_len rfl)
  | vI => exact Pilot.Fixes.Constants.vI_by_candidates θ θ' (c .cI_len rfl) (c .cI_mode rfl)
  | κI => exact Pilot.Fixes.Constants.κI_by_candidates θ θ' (c .cI_mode rfl) (c .cI_energy rfl)
  | C => exact Pilot.Fixes.Constants.C_by_candidates θ θ' (c .cI_clock rfl)
  | aG => exact Pilot.Fixes.Constants.aG_by_candidates θ θ' (c .cG_len rfl)
  | vG => exact Pilot.Fixes.Constants.vG_by_candidates θ θ' (c .cG_len rfl) (c .cG_mode rfl)
  | κG => exact Pilot.Fixes.Constants.κG_by_candidates θ θ' (c .cG_mode rfl) (c .cG_energy rfl)
  | lamG => exact Pilot.Fixes.Constants.lamG_by_candidates θ θ' (c .cG_tide rfl)
  | G => exact Pilot.Fixes.Constants.G θ θ' (a .torsion rfl)
  | RE => exact Pilot.Fixes.Constants.RE_by_candidates θ θ' (c .cE_len rfl)
  | cE => exact Pilot.Fixes.Constants.cE_by_candidates θ θ' (c .cE_len rfl) (c .cE_mode rfl)
  | κE => exact Pilot.Fixes.Constants.κE_by_candidates θ θ' (c .cE_mode rfl) (c .cE_energy rfl)
  | g => exact Pilot.Fixes.Constants.g_by_candidates θ θ' (c .cE_cycle rfl) (c .cE_force rfl)
  | η => exact Pilot.Fixes.Constants.η_by_candidates θ θ' (c .cE_cycle rfl)

end Pilot.Split.P5

namespace Pilot.Proof.P5

theorem exact_flavour_set : Pilot.Leaf.P5.exact_flavour_set :=
  fun x h1 h2 h3 v b θ h hp => Pilot.P.ManualFlavour.exact_set_kept x h1 h2 h3 v b θ h hp

end Pilot.Proof.P5

/-! ## P2: placements, signed components, flavour indices -/

namespace Pilot.Leaf.P2
open Pilot.P.ManualFlavour

/-- **H, IMPORT.** The four rate windows at their quoted widths (evaluated, IMPORT), the beat forward
equation (MX-P05, IMPORT) on the carried-clock branch (MX-P06, UNTRACED) and positive mode numbers
of the fixed-end interval (F0, UNTRACED): the point fits the four meson beats. -/
def H_alias (p : AliasPoint) : Prop := Pilot.Fits.FlavourAlias p

/-- **O.** Independently resolved indices `(m_i, n_i)` of the four systems (T708: "Resolve
`(m,n,τ)`"; contract P2: "For flavour resolve `m, n, τ` independently"). -/
def O_fl_indices (p : AliasPoint) (m n : Fin 4 → ℕ) : Prop := p.m = m ∧ p.n = n

/-- **O.** The kaon beat rate on the resolved indices, read as a value (T708: "test
`δω = |m-n|πv_F/L_F` on another pair"). -/
def O_fl_rate (p : AliasPoint) (ρ : ℝ) : Prop := rate p 0 = ρ

/-- **O.** A tagged placement: on one tagged preparation the reading `R_s(h_i)` lies in the cell
`D_is` (contract P2; T701). -/
def O_tagged_placement {X : Type} (reading : X) (D : Set X) : Prop := reading ∈ D

/-- **O.** An electric harmonic's signed circulation from both calibrated quadratures at a common
epoch, `J_i = det(X_i, P_i)` (T708; contract P2 "measure the signed moment `-J_k/2` or both
calibrated quadratures"). -/
def O_q_circulation (J : ℝ) (Xq Pq : ℝ × ℝ) : Prop := J = Xq.1 * Pq.2 - Xq.2 * Pq.1

/-- **O.** Neutral reversal: "resolve the nonzero signed tuple before and after, its recipients and
time distribution" (contract P2). -/
def O_neutral_reversal {α : Type} (model observed : α) : Prop := model = observed

/-- **O.** Spin placement: "obtain the registered turn or mechanical receipt" (contract P2, S714). -/
def O_spin_turn {α : Type} (model observed : α) : Prop := model = observed

/-- **O.** Equal printed keys (the 46 tied pairs, `Census.equality_classes`): "For an equality claim
resolve all required coordinates. For a difference one independently resolved incompatible reading
suffices" (T701). -/
def O_equal_keys {α : Type} (model observed : α) : Prop := model = observed

/-- **M.** The fits predicate of the four meson beats is not empty. -/
def alias_nonempty : Prop := ∃ p : AliasPoint, Pilot.Fits.FlavourAlias p

end Pilot.Leaf.P2

namespace Pilot.Split.P2
open Pilot.P.ManualFlavour

/-- P2 flavour: two points that fit the four beats, have the same independently resolved indices
and read the same kaon rate on them have the same gaps and the same spacing `Ω_F`. -/
theorem flavour (p p' : AliasPoint) (m n : Fin 4 → ℕ) (ρ : ℝ)
    (h : Pilot.Leaf.P2.H_alias p) (h' : Pilot.Leaf.P2.H_alias p')
    (o : Pilot.Leaf.P2.O_fl_indices p m n) (o' : Pilot.Leaf.P2.O_fl_indices p' m n)
    (r : Pilot.Leaf.P2.O_fl_rate p ρ) (r' : Pilot.Leaf.P2.O_fl_rate p' ρ) :
    gap p = gap p' ∧ p.Ω = p'.Ω :=
  ⟨Pilot.Fixes.FlavourAlias.gaps p p' h h' (o.1.trans o'.1.symm) (o.2.trans o'.2.symm),
   Pilot.Fixes.FlavourAlias.spacing p p' h h' (o.1.trans o'.1.symm) (o.2.trans o'.2.symm)
     (r.trans r'.symm)⟩

end Pilot.Split.P2

namespace Pilot.Proof.P2

theorem alias_nonempty : Pilot.Leaf.P2.alias_nonempty := Pilot.P.ManualFlavour.alias_nonempty

end Pilot.Proof.P2

/-! ## P1: the closing comparisons `G_s` (a free function, brief 6a) -/

namespace Pilot.Leaf.P1

/-- **R.** The closing comparison of space `s`: the complete physical packets are the locally
allowed waves that pass `G_s` (contract P1, T702: "derive or identify `G_s(x_s)`, its domain and
its physical comparison"). `G` is free: undetermined on colour, flavour, inertia, GC and EC, and on
spin windings other than the one with the stated lift. -/
def R_closing {X : Type} (Allowed Complete G : X → Prop) : Prop :=
  ∀ x, Complete x ↔ (Allowed x ∧ G x)

/-- **H, DERIVED.** A result the documents derive for every locally allowed wave of space `s` (mode
spectra, energy bounds, the colour cone, positive-amplitude families), on that space's Form.
Premise: B2 `C0`, `F0`, `I0`, `Gcentre/G0`, `E0`, `S0` (conditional identities DERIVED on their
UNTRACED selections). -/
def H_local {X : Type} (Allowed Local : X → Prop) : Prop := ∀ x, Allowed x → Local x

/-- **O.** Electric: "Q needs the signed action comparison on independently complete packets"
(contract P1). -/
def O_q_signed_action {α : Type} (model observed : α) : Prop := model = observed

/-- **O.** "then check a separately tagged boundary case" (contract P1; T702 "test a tagged packet
at a predicted boundary"). -/
def O_boundary_test {α : Type} (model observed : α) : Prop := model = observed

end Pilot.Leaf.P1

namespace Pilot.ForAll.P1

/-- For every closing comparison `G_s`, whatever it turns out to be, every local result the
documents derive for allowed waves holds on every complete packet. -/
theorem local_on_complete {X : Type} (Allowed Complete G Local : X → Prop)
    (hR : Pilot.Leaf.P1.R_closing Allowed Complete G) (hL : Pilot.Leaf.P1.H_local Allowed Local) :
    ∀ x : {x : X // Complete x}, Local x.val :=
  fun x => hL x.val ((hR x.val).1 x.property).1

end Pilot.ForAll.P1

namespace Pilot.Fits

/-- The only condition the documents state on a closing comparison `G_s`: it selects among the
locally allowed waves (T702: "Determines which locally allowed waves are complete products"). -/
def ClosingP1 {X : Type} (Allowed G : X → Prop) : Prop := ∀ x, G x → Allowed x

end Pilot.Fits

namespace Pilot.Unfixed.ClosingP1

/-- Two-value theorem (brief 6a, item 3): for every admissible `G_s` and every locally allowed wave
`x₀`, another admissible `G_s'` gives the opposite verdict on `x₀`. Which allowed waves are complete
is not fixed by anything on file. -/
theorem verdict {X : Type} (Allowed G : X → Prop) (h : Pilot.Fits.ClosingP1 Allowed G)
    (x0 : {x : X // Allowed x}) :
    ∃ G' : X → Prop, Pilot.Fits.ClosingP1 Allowed G' ∧ ¬ (G' x0.val ↔ G x0.val) := by
  classical
  by_cases hg : G x0.val
  · refine ⟨fun x => G x ∧ x ≠ x0.val, fun x hx => h x hx.1, ?_⟩
    simp [hg]
  · refine ⟨fun x => G x ∨ x = x0.val, fun x hx => ?_, ?_⟩
    · rcases hx with hx | hx
      · exact h x hx
      · subst hx; exact x0.property
    · simp [hg]

end Pilot.Unfixed.ClosingP1

/-! ## P3: one whole and one event (the common history, a free relationship) -/

namespace Pilot.Leaf.P3

/-- **R.** The common-history construction of contract P3 (T703): a single history `h` reading the
target `a` on all seven spaces, a permitted label `ℓ` on the history before the event, separately
typed component maps `x'_s = C_{s,ℓ}(h⁻)` (one map per space, the author's setup: one common time,
separately in each internal space), nonnegative recipient capacities, and `Δ_ℓ(E_owners + U) = 0`,
`Δ_ℓ P = 0` in one frame. The maps `C`, the history set and the permitted labels are free. -/
def R_common_history {H L : Type} {X : Fin 7 → Type} (coord : ∀ s, H → X s)
    (C : ∀ s, L → H → X s) (permitted : H → L → Prop) (before : H → H)
    (cap : L → Fin 7 → ℝ) (dE : L → ℝ) (dP : L → Fin 3 → ℝ) (a : ∀ s, X s) : Prop :=
  ∃ h ℓ, (∀ s, coord s h = a s) ∧ permitted (before h) ℓ ∧ (∀ s, coord s h = C s ℓ (before h)) ∧
    (∀ s, 0 ≤ cap ℓ s) ∧ dE ℓ = 0 ∧ ∀ j, dP ℓ j = 0

/-- **R.** Necessity from conservation (contract P3): the history is none of the intermediate
histories that (T) admits, and every equal-total alternative of (S) coincides with it (B2 `EV`:
"Necessity from conservation stops at (T) ... Necessity stops at (S)"). -/
def R_necessity {H : Type} (intermediate : H → Prop) (equalTotalAlt : H → H → Prop) (h : H) : Prop :=
  ¬ intermediate h ∧ ∀ h', equalTotalAlt h h' → h' = h

/-- **H, DERIVED.** Each coordinate of a history lies in its space's local domain `A_s` (T255-257).
Premise: B2 `EV` (restricted constructions I03-TIME/I03-SPACE DERIVED on their roots; the author's
setup OPL-0006, HINT) and `JOINT`. -/
def H_local_domains {H : Type} {X : Fin 7 → Type} (coord : ∀ s, H → X s) (A : ∀ s, Set (X s)) :
    Prop := ∀ s h, coord s h ∈ A s

/-- **O.** "Measure a repeatable tagged parent and its separated daughters" (T703). -/
def O_parent_daughters {α : Type} (model observed : α) : Prop := model = observed

end Pilot.Leaf.P3

namespace Pilot.ForAll.P3

/-- For every common history, whatever its maps turn out to be, the whole's seven readings lie in
the product of the local images (T257; certified `common_history_subset`). The two-value companion
is certified: `Patterns.Finite.Joint.three_space_fixture` (a fixed-total history admits 4 of the 8
sign triples that independent choices give). -/
theorem whole_in_product {H : Type} {X Y : Fin 7 → Type} (coord : ∀ s, H → X s)
    (R : ∀ s, X s → Y s) (A : ∀ s, Set (X s)) (hA : Pilot.Leaf.P3.H_local_domains coord A) (h : H) :
    ∀ s, R s (coord s h) ∈ R s '' A s :=
  Patterns.Finite.Algebra.common_history_subset coord R A hA h

end Pilot.ForAll.P3

/-! ## P4: detector and exposure -/

namespace Pilot.Leaf.P4

/-- **O.** The seven factors of one cell of the detectable yield, each supplied for the named
channel (contract P4; T704; SR534-538): the generated observable of each factor equals its value. -/
def O_factors (θ : Pilot.P.P4Yield.Idx → ℝ) (w : Pilot.P.P4Yield.Obs → ℝ) : Prop :=
  ∀ c, dot (Pilot.P.P4Yield.row c) θ = w c

/-- **O.** "CMS Chatrchyan 2013AR efficiencies" (contract P4). -/
def O_cms_efficiencies {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "Lee's residual-charge selection" (contract P4). -/
def O_lee_selection {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "Kinoshita's plastic-track acceptance" (contract P4). -/
def O_kinoshita_acceptance {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "ACHARD 2001B luminosities and efficiencies" (contract P4). -/
def O_achard_luminosities {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "AAD 2020T Fig. 7(b)" (contract P4). -/
def O_aad_fig7b {α : Type} (model observed : α) : Prop := model = observed

/-- **R.** The production map: the produced yield of the named channel is the value of a production
map `r` at the prepared whole (T380: "The unconstructed production, detector and admission maps are
functions"; T704). `r` is free. -/
def R_production_map {Prep : Type} (r : Prep → ℝ) (p : Prep) (rprod : ℝ) : Prop := rprod = r p

/-- **R.** A positive lower bound on the detectable rate over the proposed family (contract P4:
"establish a positive lower bound if uniform exclusion is claimed"; SR558: "the supplied wave
calculation gives no positive lower bound on `r_det`"). `r_det` and `r₀` are free. -/
def R_lower_bound {Fam : Type} (rdet : Fam → ℝ) (r0 : ℝ) : Prop := 0 < r0 ∧ ∀ f, r0 ≤ rdet f

/-- **M.** SR558-559: for every finite exposure and every positive rate, a smaller positive rate
gives a mean below `ln 10` (the illustrative zero-background 90% Poisson construction). -/
def no_finite_exposure : Prop :=
  ∀ X : ℝ, 0 < X → ∀ r : ℝ, 0 < r → ∃ r', 0 < r' ∧ r' < r ∧ X * r' < Real.log 10

end Pilot.Leaf.P4

namespace Pilot.Split.P4
open Pilot.P.P4Yield

/-- P4: two points that read the same seven supplied factors are equal in every factor, hence in
the cell's yield `s = X r_prod B P_survive a ε R_i`. -/
theorem yield (θ θ' : Idx → ℝ) (w : Obs → ℝ)
    (h : Pilot.Leaf.P4.O_factors θ w) (h' : Pilot.Leaf.P4.O_factors θ' w) : θ = θ' := by
  have c : ∀ o, dot (row o) θ = dot (row o) θ' := fun o => (h o).trans (h' o).symm
  funext x
  cases x with
  | X => exact Pilot.Fixes.P4Yield.X_by_candidates θ θ' (c .cX)
  | rprod => exact Pilot.Fixes.P4Yield.rprod_by_candidates θ θ' (c .cRprod)
  | Bf => exact Pilot.Fixes.P4Yield.Bf_by_candidates θ θ' (c .cBf)
  | Psurv => exact Pilot.Fixes.P4Yield.Psurv_by_candidates θ θ' (c .cPsurv)
  | acc => exact Pilot.Fixes.P4Yield.acc_by_candidates θ θ' (c .cAcc)
  | eff => exact Pilot.Fixes.P4Yield.eff_by_candidates θ θ' (c .cEff)
  | Rmig => exact Pilot.Fixes.P4Yield.Rmig_by_candidates θ θ' (c .cRmig)

end Pilot.Split.P4

namespace Pilot.Proof.P4

theorem no_finite_exposure : Pilot.Leaf.P4.no_finite_exposure := by
  intro X hX r hr
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hX0 : X ≠ 0 := hX.ne'
  refine ⟨min (r / 2) (Real.log 10 / (2 * X)), lt_min (by linarith) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  have e : X * (Real.log 10 / (2 * X)) = Real.log 10 / 2 := by field_simp
  calc X * min (r / 2) (Real.log 10 / (2 * X)) ≤ X * (Real.log 10 / (2 * X)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hX.le
    _ = Real.log 10 / 2 := e
    _ < Real.log 10 := by linarith

end Pilot.Proof.P4

namespace Pilot.ForAll.P4

/-- For every positive lower bound `r₀` on the detectable rate, whatever it turns out to be, the
finite exposure `ln 10/r₀` gives every member of the family a mean of at least `ln 10`. With the
M leaf `no_finite_exposure` (no bound: no finite exposure suffices), the exclusion depends on the
relationship `R_lower_bound`. -/
theorem exposure_excludes {Fam : Type} (rdet : Fam → ℝ) (r0 : ℝ)
    (hR : Pilot.Leaf.P4.R_lower_bound rdet r0) : ∀ f, Real.log 10 ≤ Real.log 10 / r0 * rdet f := by
  intro f
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hR.1]
  exact mul_le_mul_of_nonneg_left (hR.2 f) hl.le

end Pilot.ForAll.P4

/-! ## P6: precision of the historical inverses (missing primary products) -/

namespace Pilot.Leaf.P6

/-- **O.** "Millikan 1913 paired transit, radius, pressure and metrology readings for the remaining
drops" (contract P6; T706). -/
def O_millikan1913_transits {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "Millikan 1916 stopping-point and calibration covariance" (contract P6; T706). -/
def O_millikan1916_covariance {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "Cavendish pp. 480-508 extreme positions, timings and calibration errors"; a standardized
arm residual "needs its per-motion error and common covariance" (contract P6; T706). -/
def O_cavendish_raw {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "An independent elementary electric action test needs `E_circ/ω = |J_Q|` on the primitive
preparation" (contract P6; T706). -/
def O_action_receipt (Ecirc ω JQ : ℝ) : Prop := Ecirc / ω = |JQ|

end Pilot.Leaf.P6

/-! ## P7: monopole fall, apparatus shift and internal tide -/

namespace Pilot.Leaf.P7

/-- **O.** "Repeat the neutron transition-frequency comparison against an independent local gravity
reference with calibrated shifts" (contract P7; T707). -/
def O_neutron_reference {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "On a tagged receiver measure the external energy moments and tide, subtract their
contribution" (contract P7; G420-430). -/
def O_moments_tide {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "then test an oblique orientation": `(ω_45/ω_⊥)² = 1 + λ_G χ/2` (G435; contract P7). -/
def O_oblique (R45 lam chi : ℝ) : Prop := R45 ^ 2 = 1 + lam * chi / 2
/-- **R.** "A connection from the external `G` to overlap normalization separately requires the
OP-G1 relationship" (contract P7; T471): `G = f(N)` for the overlap normalization `N`. `f` is free. -/
def R_G_overlap (f : ℝ → ℝ) (N G : ℝ) : Prop := G = f N

end Pilot.Leaf.P7

namespace Pilot.ForAll.P7
open Pilot.P.Constants

/-- For every connection `f` of `G` to the overlap normalization, whatever OP-G1 gives, the torsion
anchor on file fixes `G` (T471: RP premise 1, OPL-0296 and a source normalization "do not enter the
torsion matrix rank"). -/
theorem torsion_fixes_G (f : ℝ → ℝ) (N N' : ℝ) (θ θ' : Idx → ℝ) (v : Obs → ℝ)
    (hR : Pilot.Leaf.P7.R_G_overlap f N (Real.exp (θ .G)))
    (hR' : Pilot.Leaf.P7.R_G_overlap f N' (Real.exp (θ' .G)))
    (h1 : Pilot.Leaf.P5.H_onFile θ v) (h2 : Pilot.Leaf.P5.H_onFile θ' v) : θ .G = θ' .G :=
  Pilot.Fixes.Constants.G θ θ' ((h1 .torsion rfl).trans (h2 .torsion rfl).symm)

end Pilot.ForAll.P7

/-! ## P8: external responses and the assignment of a whole difference to a store -/

namespace Pilot.Leaf.P8

/-- **R.** "Derive the separation-dependent comparison `Ω_0(d; q_s)` and its force derivative on the
claimed source branch" (contract P8): at fixed `q_s`, the force is `F = -∂Ω_0/∂d` (the E convention
`F_z = -dU/dz`, Algebra.lean `ec_force_derivative`). `Ω_0` is free. -/
def R_separation (Ω0 F : ℝ → ℝ) : Prop := ∀ d, HasDerivAt Ω0 (-(F d)) d

/-- **H, IMPORT (evaluated).** The two whole rest-energy differences on file (proton and neutron
against Delta(1232); S397, Algebra.lean `spin_owner_differences`) with the identity (8) for
distinct owned stores (S398-401, DERIVED by additivity). -/
def H_wholeDiff (θ : Pilot.P.SpinStores.Idx → ℝ) (v : Pilot.P.SpinStores.Obs → ℝ) : Prop :=
  ∀ o, Pilot.P.SpinStores.onFile o = true → dot (Pilot.P.SpinStores.row o) θ = v o

/-- **O.** "For a spin-energy inverse independently determine `Δ(Σ E_other + U)`" (contract P8;
S716), on each of the two pairs. -/
def O_other_stores (θ : Pilot.P.SpinStores.Idx → ℝ) (w : Pilot.P.SpinStores.Obs → ℝ) : Prop :=
  ∀ c, Pilot.P.SpinStores.onFile c = false → dot (Pilot.P.SpinStores.row c) θ = w c

/-- **O.** "For the external voltage comparison obtain the Williams/Ryan drive, dimensions,
differential voltages and calibration" (contract P8). -/
def O_williams_ryan {α : Type} (model observed : α) : Prop := model = observed

/-- **O.** "For a dipole comparison register the actual source setting, signed wave response and
mechanical or detector recipient" (contract P8). -/
def O_dipole_source {α : Type} (model observed : α) : Prop := model = observed

end Pilot.Leaf.P8

namespace Pilot.Split.P8
open Pilot.P.SpinStores

/-- P8 spin energy: two points that reproduce both whole differences on file and read the same
independently determined other-store differences agree on both spin-store differences
`ΔE_sp = Ω_S s_S (n_Δ√15 - n_p√3)` and on the other-store differences. -/
theorem spin_stores (θ θ' : Idx → ℝ) (v w : Obs → ℝ)
    (h1 : Pilot.Leaf.P8.H_wholeDiff θ v) (h2 : Pilot.Leaf.P8.H_wholeDiff θ' v)
    (h3 : Pilot.Leaf.P8.O_other_stores θ w) (h4 : Pilot.Leaf.P8.O_other_stores θ' w) : θ = θ' := by
  have a : ∀ o, onFile o = true → dot (row o) θ = dot (row o) θ' :=
    fun o ho => (h1 o ho).trans (h2 o ho).symm
  have c : ∀ o, onFile o = false → dot (row o) θ = dot (row o) θ' :=
    fun o ho => (h3 o ho).trans (h4 o ho).symm
  funext x
  cases x with
  | dEsp => exact Pilot.Fixes.SpinStores.dEsp_by_candidates θ θ' (a .wholeDiff rfl) (c .cOther rfl)
  | dOther => exact Pilot.Fixes.SpinStores.dOther_by_candidates θ θ' (c .cOther rfl)
  | dEsp2 =>
    exact Pilot.Fixes.SpinStores.dEsp2_by_candidates θ θ' (a .wholeDiff2 rfl) (c .cOther2 rfl)
  | dOther2 => exact Pilot.Fixes.SpinStores.dOther2_by_candidates θ θ' (c .cOther2 rfl)

end Pilot.Split.P8

namespace Pilot.Fits

/-- The only condition the documents state on the separation comparison `Ω_0`: it has a force
derivative at every separation on the branch (contract P8, "and its force derivative"). -/
def SeparationP8 (Ω0 F : ℝ → ℝ) : Prop := ∀ d, HasDerivAt Ω0 (-(F d)) d

end Pilot.Fits

namespace Pilot.Unfixed.SeparationP8

/-- Two-value theorem (brief 6a, item 3): for every admissible comparison `Ω_0` with force `F`,
another admissible comparison gives a different force at every separation. The external
electrostatic response is not fixed by anything on file. -/
theorem force (Ω0 F : ℝ → ℝ) (h : Pilot.Fits.SeparationP8 Ω0 F) :
    ∃ Ω0' F' : ℝ → ℝ, Pilot.Fits.SeparationP8 Ω0' F' ∧ ∀ d, F' d ≠ F d := by
  refine ⟨Ω0 - id, fun x => F x + 1, fun d => ?_, fun d => by simp⟩
  exact ((h d).sub (hasDerivAt_id d)).congr_deriv (by ring)

end Pilot.Unfixed.SeparationP8

/-! ## P9: detector-level recomputation (missing primary products) -/

namespace Pilot.Leaf.P9

/-- **O.** Electric: "Bressi's pressure calibration with Baumann's reversed-beam series, the Aaboud
signed lepton/recoil objects, or the H25-H27 daughter-pairing response" (contract P9). -/
def O_q_detector {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** Colour: "the numerator normalization and counted or calculated muon denominator for the
individual `R` series, TASSO cuts and momenta, scattered-electron bins, or S009T time/production
response" (contract P9). -/
def O_c_detector {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** Flavour: "CPLEAR/KTeV tagged kaon times, Belle/Belle II or LHCb charm bins and covariance,
LHCb/CDF bottom time, wrong-tag and resolution products, or KamLAND/Daya Bay spectra, baselines and
response" (contract P9). -/
def O_f_detector {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** Spin: "Werner turn counts and visibility, the Gerlach-Stern on/off scale and beam
preparation, S126CP, G021K, M210 or the reserved BESIII joint bins" (contract P9). -/
def O_s_detector {α : Type} (model observed : α) : Prop := model = observed
/-- **O.** "For the pion endpoint, the DAUM 2019 primary momentum determination and its units"
(contract P9; I394). -/
def O_pion_endpoint {α : Type} (model observed : α) : Prop := model = observed

end Pilot.Leaf.P9

#print axioms Pilot.Split.P5.constants
#print axioms Pilot.Proof.P5.exact_flavour_set
#print axioms Pilot.Split.P2.flavour
#print axioms Pilot.Proof.P2.alias_nonempty
#print axioms Pilot.ForAll.P1.local_on_complete
#print axioms Pilot.Unfixed.ClosingP1.verdict
#print axioms Pilot.ForAll.P3.whole_in_product
#print axioms Pilot.Split.P4.yield
#print axioms Pilot.Proof.P4.no_finite_exposure
#print axioms Pilot.ForAll.P4.exposure_excludes
#print axioms Pilot.ForAll.P7.torsion_fixes_G
#print axioms Pilot.Split.P8.spin_stores
#print axioms Pilot.Unfixed.SeparationP8.force
