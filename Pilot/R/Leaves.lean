import Patterns.Analysis.Flavour

/-!
# Pilot.R.Leaves: the premises of track R, as leaves of kind H (decomposition pilot, 29 November 2026)

Each definition is one premise that a source names for a repaired claim, stated as a proposition about the
objects of the claim, with its rule-7 label and its entry in the premise register (contract `LEAN-1`, section B2;
`reports/LEAN-2A_report.md` section 16). A faithful statement (`Pilot.Faithful.*`) takes such a leaf as an
explicit hypothesis; no leaf is built into a definition of a claimed step. None of them is assumed by any
theorem: each enters only as a hypothesis inside a statement, so every closure that uses one is conditional on it
at its label.
-/

namespace Pilot.Leaf

/-- **H · P5** (register B2, row `Q0, Qturn, Qref, Qadd`: "P5 identifies `q = κ_Q J_Q`"; Q245, I-q P5,
OPL-0148). Label **UNTRACED**. The measured charge of a wave is `κ` times its circulation. -/
def H_P5 (q κ J : ℝ) : Prop := q = κ * J

/-- **H · MX-P05 with RP premise 2/H2** (register B2, row `F0, Fport, Fcarry`: "MX-P05 and RP2/H2 L3-USED
IMPORT"; F497). Label **IMPORT**. The external moving-body comparison `γ(V) = (1 − V²/c²)^{−1/2}`. -/
def H_MX_P05 (c : ℝ) (γ : ℝ → ℝ) : Prop := ∀ V, |V| < c → γ V = 1 / Real.sqrt (1 - V ^ 2 / c ^ 2)

/-- **H · MX-P06** (register B2, row `F0, Fport, Fcarry`: "MX-P06 selects the smooth carried clock and
momentum condition"; F497). Label **UNTRACED**. The carried store is occupied, its laboratory energy is
`H_F = γE_F`, and its centre momentum is zero at rest. -/
def H_MX_P06 (r : Patterns.Analysis.Flavour.MX05Clock) (a : Patterns.Analysis.Flavour.CarriedAction r)
    (γ : ℝ → ℝ) : Prop :=
  (∀ V, |V| < r.c → a.storeEnergy V ≠ 0) ∧
    (∀ V, |V| < r.c → a.hamiltonian V = γ V * a.storeEnergy V) ∧ a.momentum 0 = 0

/-- **H · C-JUMP** (OPL-0046/0047; register B2, row `S0, Slift, Sport`: "OPL-0040–0050 select the worked CE
apparatus"; `work/I-sp.md` 390-397, `work/I-03.md` 500: "C-JUMP gives recoil and the physical reset"). Label
**UNTRACED**. The reset keeps the centre position `X` and momentum `P`, gives the top the compensating recoil
`L′ = L − (S′ − S)`, and refills the phase-keeping buffer to `B′ = B + E_R − D_σ`. -/
def H_C_JUMP (X P X' P' S L S' L' : Fin 3 → ℝ) (B ER D B' : ℚ) : Prop :=
  X' = X ∧ P' = P ∧ L' = L - (S' - S) ∧ B' = B + ER - D

/-- **H · IP3 clock** (register B2, row `I0, Icarry`: "IP3 clock ... L3-USED IMPORT"; I324, local special
relativity). Label **IMPORT**. `q = dτ/dt = √(1 − V²/C²)` at speeds below `C`. -/
def H_IP3_clock (C : ℝ) (q : ℝ → ℝ) : Prop := ∀ V, |V| < C → q V = Real.sqrt (1 - V ^ 2 / C ^ 2)

/-- **H · G2 with IP3, the common centre coupling** (register B2, rows `Gcentre, G0, Gdrive`: "spin G2 ... L2
UNTRACED" and `I0, Icarry`: "IP3 coupling L2 UNTRACED. Centre variation uses `L = qL_*(u, u_t/q)`"; S406). Label
**UNTRACED**. The action of a whole on its common centre clock `f` is the sum, over its distinct terms `a`, of
`f L₀ₐ(yₐ, ẏₐ/f)`, each term counted once. -/
def H_G2_IP3_centre {ι : Type*} [Fintype ι] {W : Type*} (Lw : ℝ → ℝ) (L0 : ι → W → W → ℝ) (y ydot : ι → W)
    [SMul ℝ W] : Prop :=
  ∀ f : ℝ, 0 < f → Lw f = ∑ a, f * L0 a (y a) ((1 / f) • ydot a)

/-- **H · HG's two-store inventory** (register B2, row `I0, Icarry`: "HG's bounded scalar and the identified
two-store inventory are additional conditions on assigning `D_H`"; I349). Label **UNTRACED**. The rest energy of
the elementary scalar is the sum of its spin store and its inertia store, each counted once. -/
def H_HG_inventory (DH Esp EI : ℝ) : Prop := DH = Esp + EI

/-- **H · MG-P9** (register B2, row `E0, Ecan, Edrive`: "MG-P7/P8/P9 UNTRACED apply to their external path,
doublet or registered sampler respectively"; E427, OP-R[MG] 275-283). Label **UNTRACED**. A common signed
sampler of strength `Λ` gives each preparation `h` the moment `μ_h = (Λ/2) W̄_h`. -/
def H_MG_P9 (Λ : ℝ) (μ Wbar : ℝ) : Prop := μ = Λ / 2 * Wbar

/-- **H · EQP4** (register B2, row `E0, Ecan, Edrive`: "EQP4 specifies `U`"; E318-321). Label **UNTRACED**. The
single interaction `U = B sin(ηz)` with `B = g q q_s λ C`. -/
def H_EQP4 (U : ℝ → ℝ) (g q qs lam C η : ℝ) : Prop := ∀ z, U z = g * q * qs * lam * C * Real.sin (η * z)

/-- **H · C-LIFT** (OPL-0031; register B2, row `S0, Slift, Sport`: "OPL-0031/0032 are C-LIFT/C-DOMAIN"; S304-306).
Label **UNTRACED**. The physical complete-packet test compares phases with curvature `Q da_c/s_*`: a closed loop of
period (holonomy integral) `P` passes exactly when `e^{iP/s_*} = 1`. -/
def H_C_LIFT (test : ℝ → Prop) (s : ℝ) : Prop :=
  ∀ P : ℝ, test P ↔ Complex.exp (((P / s : ℝ) : ℂ) * Complex.I) = 1

/-- **H · spin G1, the moving-clock comparison** (register B2, row `Gcentre, G0, Gdrive`: "Spin G1 L3-USED IMPORT";
G283-291). Label **IMPORT**. The fixed carried store of rest energy `E_s` has, at monopole order, the centre action
`L(X, V) = −E_s q`, `q = √(f(X)² − |V|²/c²)`. -/
def H_G1_action {E : Type*} [NormedAddCommGroup E] (L : E → E → ℝ) (Es c : ℝ) (f : E → ℝ) : Prop :=
  ∀ Y W, L Y W = -Es * Real.sqrt (f Y ^ 2 - ‖W‖ ^ 2 / c ^ 2)

/-- **H · spin G2, the store's proper-time action varies with its centre** (register B2, row `Gcentre, G0, Gdrive`:
"spin G2 and WM carriage L2 UNTRACED"; G279-305). Label **UNTRACED**. The centre history obeys the Euler–Lagrange
equation `d/dt ∇_V L = ∇_X L` at the instant `t₀`. -/
def H_G2_EL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E → E → ℝ) (X V : ℝ → E) (t₀ : ℝ) : Prop :=
  HasDerivAt (fun t => gradient (fun W => L (X t) W) (V t)) (gradient (fun Y => L Y (V t₀)) (X t₀)) t₀

end Pilot.Leaf
