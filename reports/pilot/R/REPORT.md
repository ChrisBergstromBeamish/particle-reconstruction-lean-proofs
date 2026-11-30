# PILOT-R · The repair round: the 43 formalization mismatches of LEAN-3 and the two L11 goals

29 November 2026. Lean project `~/lean\patterns` (Lean `v4.37.0-rc1`, mathlib `v4.37.0-rc1`). Track folders: `Pilot/R/` (19 modules, about 4,900 lines including the read driver) and `reports/pilot/R/` (register, generator, deps, logs).

**Result.** Each of the 43 claims that the independent audit found to be formalization mismatches (`reports/LEAN-3_audit.md`, section 0 (a) and (b) and the section 3 rows) now has a faithful statement `Pilot.Faithful.<claim>` and a closure `Pilot.Closed.<claim>` with no hypothesis. So do the two L11 goals. Nothing is split.

Every premise a source names enters in one of two ways:
- as one of 13 leaves of kind H, an explicit hypothesis inside the statement at its contract-B2 label;
- or, for a Form (an action or energy), as the definition being varied or evaluated, with its label in the docstring.

No claimed step sits in a hypothesis or a definition. Nothing frozen was changed.

All 261 theorems of the track rest on `propext`, `Classical.choice` and `Quot.sound` only. There is no `sorry`, no axiom and no `native_decide`.

**What "closed" means (rule 9).** A closure proves the mathematics of its faithful statement. The physical reading stays conditional on the premises at their labels (section 2).

**Naming.** A claim ID's dots and hyphens become underscores, because Lean identifiers admit no hyphen: `T.PAIR.fl-sp` → `T_PAIR_fl_sp`, `T.EXTRA.284-287` → `T_EXTRA_284_287`.

## 1. The 43 claims and the two L11 goals

Module abbreviations: Rect, Alg (`Algebra`), Alg2 (`Algebra2`), Ev (`Events`), Samp (`Sampler`), Rec (`Receiver`), Int (`Integrals`), HD (`Analyser`), Cen (`Census`), Cent (`Centre`), SC (`SpinChart`), SS (`SpinScalar`), Chg (`Charge`), ME (`ModeEq`), L11. Each closure is `Pilot.Closed.<same name>` and has no hypothesis. "Premises (label)" are the ones inside the statement.

| Claim | Faithful statement | Premises (label) | What changed from the audit's finding |
|---|---|---|---|
| Q.VAR.euler | `Q_VAR_euler` (Rect) | Q0 Form (UNTRACED) | The state is given on the closed rectangle only (`RField`: one-sided derivatives at the edges, continuous up to the boundary) and is not extended. The first variation is `−α∫∫(ü − v²u″)·δu` for every variation vanishing on the four sides. `ü = v²u″` holds on the closed rectangle, from stationarity along smooth product variations. `π = αu̇`. |
| Q.VAR.Jdot | `Q_VAR_Jdot` (Rect) | Q0 | On closed-rectangle solutions with fixed ends, `J̇_Q = αv²∫ε(u,u″) = αv²[ε(u,u′)]₀ᴸ = 0` at every interior reading, and `J_Q` is constant on `[0,T]`. |
| Q.SCALE.family.general | `Q_SCALE_family_general` (Alg2) | P5 `H_P5` (UNTRACED) | General Cauchy data on every mode (determinant form), read at equal phase. `J_n, I_n, E_n` scale as printed at every reading; so do `J_Q` (all modes) and the P5 charges of any finite set of wholes. Ratios, linear charge balances and `J/s_*` are unchanged. The two restrictions are kernels of dimension 4 and 3 in logarithmic scale coordinates. |
| C.SPECT.freq | `C_SPECT_freq` (Alg) | C0 (UNTRACED) | The second derivatives of `a e^{i(mθ−ωτ)}` are computed. The free equation holds exactly when `ω = ν\|m\|` (half-odd `m`). `m ≠ 0`, and `−m` lies in the same band. |
| C.SPECT.twosquares | `C_SPECT_twosquares` (Int) | C0 | The integral identities hold for every square-integrable `p, w_θ` on the normalized loop, with `E_± ≥ 0` and `E ≥ \|νJ\|` on the whole function space. |
| C.LIFT.scale | `C_LIFT_scale` (Alg) | C0 | For every `0 < λ < 1`: the free equation is preserved; `E` and `J` (as integrals) and the band action `I` (from the data's Fourier coefficients) scale by `λ²`; the scaled positive band action is strictly smaller. |
| C.COMP.det | `C_COMP_det` (Alg) | none (the group assignment is comparison-side QCD, IMPORT) | `Σ U_{ia}U_{jb}U_{kc}ε_{abc} = det U · ε_{ijk}` for every complex `3×3` matrix `U`; the tensor is invariant when `det U = 1`; `ε` is alternating. |
| F.WAVE.var | `F_WAVE_var` (Rect) | F0 (UNTRACED) | Closed-rectangle states. The first variation keeps the spatial term `−(𝓘v²/L)∫[u_ξδu]₀ᴸ` for variations vanishing at the time ends; the term vanishes for fixed ends; then the Euler equation. |
| F.WAVE.modalE | `F_WAVE_modalE` (Rect) | F0 | `q̇_n = r_n` and `ṙ_n = −ω_n²q_n` are derived from the field equation (two integrations by parts). `Ė_n = 𝓘r_n(ṙ_n + ω_n²q_n) = 0` for **each** `n`, every `E_n` is constant, and a pure reading persists. |
| F.PORT.copy | `F_PORT_copy` (Rect) | F0, Q0 | The copy is a fixed-end solution of the electric wave equation on `[0,T]×[0,L_Q]` (the whole history). It has the same energy and zero circulation at every reading. |
| F.PORT.reflect | `F_PORT_reflect` (Rect) | F0 | `C = Re(z₁²z̄₂)` is constant for every solution (`ω₂ = 2ω₁`). The reflected state is again a solution. The projections are transported by `(−1)^{n+1}` (the coefficient transport), so `z₁` is kept and `z₂` and `C` are reversed at every reading. |
| F.CLOCK.phase | `F_CLOCK_phase` (Alg) | MX-P05 `H_MX_P05` (IMPORT), MX-P06 `H_MX_P06` (UNTRACED) | The clock `√(1−V²/c²)` is derived from MX-P06 through `carried_flavour_clock`. `τ_F = ℓE_*/(VH) = ℓE_*/(c²p)` and both phase forms follow. |
| F.PREP.neutrino | `F_PREP_neutrino` (Samp) | S067DM3, S067DM1 (evaluated, IMPORT), read from the evidence | 32.17, 33.16 and the four endpoints 31.17, 33.22, 31.92, 34.45 are derived from the evidence values. No gap ratio of three consecutive lines lies in either window; the ratio 32 of `(a, a+1, a+33)` lies in both. |
| F.PREP.bij | `F_PREP_bij` (Alg) | none | For any two six-element sets: 720 bijections, and 36 for any groups of three on each side. Infinitely many six-index sets exist. |
| S.CHART.forms | `S_CHART_forms` (SC) | S0 (UNTRACED) | `a_N` and `a_S` are computed by differentiating `u_N` and `u_S = e^{−iφ}u_N`; `a_N − a_S = dφ`. |
| S.CHART.curv | `S_CHART_curv` (SC) | S0 | The density `Q(∂_θa_φ − ∂_φa_θ) = (Q/2)sinθ` is computed in both charts, and its integral is `2πQ` for every `Q > 0`. |
| S.CHART.orbit | `S_CHART_orbit` (SC) | C-LIFT `H_C_LIFT` (UNTRACED) | The orbit's `a_φ = 3sin²(θ/2)`, `a_θ = 0` are computed; its period is `3·2πQ` and the line's is `2πQ`. The tests hold exactly when `3Q/s_* ∈ ℤ` and `Q/s_* ∈ ℤ`; `Q = s_*/3` shows the orbit test is weaker. |
| S.CHART.scalar | `S_CHART_scalar` (SS) | S0; equation (1) in the Hopf chart | Invariance under all left turns, equation (1) and boundedness give: `Φ` constant, `Φ̈ = 0`, `Φ̇ = 0`, `Q = E_sp = 0`, and the axis reading `S = 0` for every left-turn family. Witness (7) has `Q = ns_* ≠ 0`. |
| S.EVENT.momentum | `S_EVENT_momentum` (Ev) | C-JUMP `H_C_JUMP` (UNTRACED) | The buffers are `3/2` and `1/2`, both positive. `ΔH = 0`, `ΔP = 0` and `Δ(S+L) = 0` hold for both signs and every data. |
| S.OWNER.eq8 | `S_OWNER_eq8` (Cent) | G2/IP3 centre coupling `H_G2_IP3_centre` (UNTRACED) | `−∂_fL_whole = Σ_aE_a` is derived ("derivatives add") over any finite family of distinct terms; (8) follows for two configurations. |
| V.I.sign | `V_I_sign` (Cen) | listings (IMPORT) | The printed central value is read in Lean from the verbatim cell, minus sign included. It is positive on all 78 frozen and 622 wider point rows (kernel). |
| I.TEST.heldout.roots | `I_TEST_heldout_roots` (Alg) | relation `K` (IMPORT, comparison side) | `K = 2/3` holds exactly when `3(b+x²) = 2(u+x)²`, which holds exactly when `x = 2u ± √(6u²−3b)`: these are all the solutions. The discriminant is nonnegative. |
| I.MODE.cycles | `I_MODE_cycles` (Int) | I0 (UNTRACED) | Both loop integrals are computed: the common rotation gives `ΣJ_j`, one period gives `Σn_jJ_j = E_*/ν_I`; the instance gives `3s/4` and `s`. |
| I.OWNER.coherent | `I_OWNER_coherent` (Int) | I0 | The integral identity holds for square-integrable data, and `E_*[2u] = 4E_*[u]`. |
| I.OWNER.carriage | `I_OWNER_carriage` (Alg) | IP3 clock `H_IP3_clock` (IMPORT) | `P` is **derived** as the derivative of each centre term, with `H = PV − L`. Both invariants hold for all `\|V\| < C`; at `V = 0.9C` they are `6.36631` (to `5·10⁻⁶`) and `5`. |
| I.OWNER.higgs.occupancy | `I_OWNER_higgs_occupancy` (SS) | HG inventory `H_HG_inventory` (UNTRACED); scalar-branch hypotheses | `E_sp = 0` is derived from the scalar branch. `E_*` of mode (1) is computed from the field, `κA²n²ν²/2`. Hence `e_H = D_H` (occupied) and `nν√κ\|A\| = √(2D_H)`. |
| G.CENTRE.proper | `G_CENTRE_proper` (Cent) | none (G1/G2 are the ground of the clock reading) | The internal velocity lies in any normed space; `∂_q[qL₀(y, ẏ/q)] = L₀ − D(ẏ/q) = −H₀`. |
| G.CENTRE.vector | `G_CENTRE_vector` (Cent) | G1 `H_G1_action` (IMPORT), G2 `H_G2_EL` (UNTRACED) | In any real inner product space, `∇_VL` and `∇_XL` are derived from `L = −Eq`. At a release instant, `Ẍ = −c²f∇f`, `a_mono = −c²∇ln f`, `g_hold = −a_mono` and `F_hold = E∇ln f`, for every `E ≠ 0`. |
| E.VAR.modeeq | `E_VAR_modeeq` (ME) | EQP4 `H_EQP4` (UNTRACED); E0 Form | The first variation of the coupled action is stated along every periodic variation. Stationarity along smooth products gives `κ(w_tt − (c/R)²w_θθ) = F_zh_r` on the closed loop at interior readings. The projection gives `κ(z̈ + ω_n²z) = F_z`, and every orthogonal harmonic obeys the free equation. |
| E.VAR.phase | `E_VAR_phase` (Chg) | `H_canonical_EQP4` (evolution IMPORT; with EQP4, UNTRACED) | `∂_{J_Q}U = Ω`. **Every** `J_n` is constant, so `J_Q` is; the other receiver harmonics are free. A free motion rotated by `Φ` with `Φ̇ = Ω` solves the coupled equations, and the rotation keeps each `J_n`. |
| E.VAR.power | `E_VAR_power` (Chg) | same, plus P5 | For the full electric wave and the full finite-energy receiver field: `H_Q` is constant, `Ḣ_E = F_zż`, and `d/dt(H_Q+H_E+U) = gqq_sC sin(ηz)λ̇`. |
| E.EXT.witness | `E_EXT_witness` (Rec) | EQP4 | `F_z = −∂_zU` is derived. Over the whole family `z_{k,±}` (every `k`, both signs): `F_z/q_s = f`; the data `w = h_rz`, `P_E = 0` have field energy `κω_n²z²/2` and `I_n = H_E/ω_n`. The `K = 0` case and `(U/B)² + (F_z/(Bη))² = 1` follow. |
| E.IMAGE.energies | `E_IMAGE_energies` (Rec) | EQP4 | `F_z` at the three angles; the turning-point energies computed from the field; the equal-energy family `A = π/η`, with different momenta and responses. |
| E.IMAGE.twomode | `E_IMAGE_twomode` (Samp) | none (MG's units) | The printed wave equals the modal superposition. `J = +1, −1` and `E = 1, 2` are derived. `J_Q = 0`, so `F_z = 0`. `W̄₂ = −1/2` and `W̄₄ = +1/2` come from the certified readout. Reflection reverses `J` and `W̄₂`; a linear wave has zero density. |
| E.IMAGE.ratio | `E_IMAGE_ratio` (Samp) | MG-P9 `H_MG_P9` (UNTRACED); S016MM, S017MM (IMPORT) | The three readings come from the readout. The ratios `−a²` and `−3a²/2` hold for every `Λ ≠ 0` and `a > 0`. From the evidence values, `−0.684979365` and `a = 0.827634802`. |
| T.EXTRA.242.positive | `T_EXTRA_242_positive` (Cen) | listings (IMPORT) | The same sign test as `V.I.sign`. |
| T.PAIR.fl-sp | `T_PAIR_fl_sp` (HD) | HD analyser (UNTRACED) | The certified `F_fi` integral is composed with the faithful analyser sum. |
| T.EXTRA.284-287 | `T_EXTRA_284_287` (Chg) | as E.VAR.phase and E.VAR.power | The conjunction of the two, with every mode and every harmonic. |
| T.CONNECT.HD | `T_CONNECT_HD` (HD) | HD (UNTRACED) | `h` is real; `Π_±` are complementary Hermitian projectors; a complete analyser (`VV† = 1`) gives `\|F\|²[\|a₊\|²(1+h) + \|a₋\|²(1−h)]/2`, hence `W(h) − W(−h)`. |
| T.EVENT.momentum | `T_EVENT_momentum` (Ev) | C-JUMP (UNTRACED) | Four owners, each counted once. Totals are `27/4` and the printed final energies follow. The owners' momenta sum to the centre momentum that C-JUMP keeps; `S+L` is kept, and is zero when `L = −S`. |
| T.PARTNER.squeeze | `T_PARTNER_squeeze` (Alg2) | AS-P11 assignment (UNTRACED/IMPORT at source) | The circulations `−J_*, J_*, 2J_*` are kept by squeezing. The energy `E_*(3 + 8cosh 2u)` comes from the modal formulas. It equals `12E_*` exactly when `\|u\| = arcosh(9/8)/2`, which is `0.24746646` to within `5·10⁻⁹` (validated exponential bounds). |
| E2.P3.T.endstate | `E2_P3_T_endstate` (Ev) | C-JUMP; the fixtures' own premises | The frozen subset, fixed-total, three-space and capacity statements (stated exactly, by `type_of%`), together with the faithful CE balances. |
| T.REG.blocks | `T_REG_blocks` (Alg) | none | A map `spaceOf` from the 27 constants to the 7 spaces is defined. Its fibres are `5,3,3,2,4,5,5`; 25 constants are intrinsic, `C` sits with inertia, `G` with gravitational coupling, and there are 28 registered entries. |
| **L11** `sigma_c_spacing_goal` | `I_TEST_sigmac` (L11) | B104D13, B104D14 (IMPORT; track MF's generated values) | `D₊₊ + D₀ − 2D₊ = d13 − 2·d14 = 2.420` for every energy triple with those differences. Over the error boxes the combination ranges exactly over `[2.420−0.333, 2.420+0.173]`, both ends attained. The frozen goal is false on the literal entries (MF's theorem, reused). |
| **L11** `spin_metric_family_goal` | `S_FIN_metric` (L11) | the family's dispersion at `\|k\| = 1` (I-sp 693-698), as the hypothesis | The two printed frequencies; any `ω₁` reproduced; `D = Ω_λ²`; the `λ⁻²` inverse; `ω₅²−ω₃² = 20D`; and the frozen goal at `D = (ω₃²−ω₁²)/12`. |

**Shared steps, written once (`msg_810`):**
- the closed-rectangle carrier and its integral and variation lemmas (`Rect`: projection onto the box, integration by parts with one-sided derivatives, first variation, Euler) for six claims;
- the modal equations for `F.WAVE.modalE` and `F.PORT.reflect`;
- `avg_quad` for `C.SPECT.twosquares` and `I.OWNER.coherent`;
- `centre_deriv` for `G.CENTRE.proper` and `S.OWNER.eq8`;
- `conn_phi_term`/`conn_theta_term` for the three chart claims;
- `HE_eq`, the receiver field energy, for `E.EXT.witness` and `E.IMAGE.energies`;
- the certified `signed_cosine_readout` for `E.IMAGE.twomode` and `E.IMAGE.ratio`;
- the Lean decimal parser for `V.I.sign`, `T.EXTRA.242.positive` and the evidence data.

## 2. Premise table and law list (rule 7)

| Premise | Label | Where it enters |
|---|---|---|
| P5, `q = κ_QJ_Q` | UNTRACED | `H_P5`: Q.SCALE.family.general, E.VAR.power |
| MX-P05 with RP2/H2, `γ` | IMPORT | `H_MX_P05`: F.CLOCK.phase |
| MX-P06 | UNTRACED | `H_MX_P06`: F.CLOCK.phase |
| C-JUMP (OPL-0046/0047) | UNTRACED | `H_C_JUMP`: S.EVENT.momentum, T.EVENT.momentum, E2.P3.T.endstate |
| IP3 clock | IMPORT | `H_IP3_clock`: I.OWNER.carriage |
| G2 with IP3 centre coupling | UNTRACED | `H_G2_IP3_centre`: S.OWNER.eq8 |
| HG two-store inventory | UNTRACED | `H_HG_inventory`: I.OWNER.higgs.occupancy |
| MG-P9 | UNTRACED | `H_MG_P9`: E.IMAGE.ratio |
| EQP4 | UNTRACED | `H_EQP4`: E.EXT.witness, E.IMAGE.energies, E.VAR.modeeq |
| C-LIFT (OPL-0031) | UNTRACED | `H_C_LIFT`: S.CHART.orbit |
| Spin G1 | IMPORT | `H_G1_action`: G.CENTRE.vector |
| Spin G2 | UNTRACED | `H_G2_EL`: G.CENTRE.vector |
| Canonical evolution (IMPORT) with EQP4 (UNTRACED) | UNTRACED as a conjunction | `H_canonical_EQP4`: E.VAR.phase, E.VAR.power, T.EXTRA.284-287 |
| Forms Q0, F0, C0, S0 (round Geometry, metric of S238), I0, E0 | UNTRACED | as the actions and energies of the statements |
| Listing values (S067DM1/DM3, S016MM/S017MM, B104D13/14, the census cells) | evaluated, IMPORT | `Pilot/R/Data.lean` (generated, each value kernel-checked against its verbatim text), MF's data, the frozen census |
| Comparison-side relations (the lepton relation `K`; the QCD group of C722) | IMPORT, comparison side | nothing rests on them |

**Law list.** No law beyond mathematics is used inside any proof. The closures rest on exactly the IMPORT and UNTRACED premises above, each a named leaf or a labelled definition. No premise was added.

## 3. Premises of general relativity touched (rule 8)

No statement contains a metric, a geodesic, an equivalence principle, a horizon, a continuation across `L`, a body held at rest, or a propagation speed for the collapse update.

- **`G.CENTRE.vector`.** Equal fall `a_mono = −c²∇ln f` is a conclusion for every `E ≠ 0`, from `L = −Eq` (G1 IMPORT, G2 UNTRACED), in any number of directions. It is read at the release instant of the free history, not on a held body.
  - The premise it touches: general relativity's universal coupling of all matter to one metric. That premise is unproven by observation for the kinds with no fall determination (G756).
  - Deciding observations: a matched differential release after a measured change of carried storage (G756); a tagged fall of an unmeasured kind (G335).
- **`I.OWNER.carriage`.** On the local special-relativity clock (IMPORT), the two carriages give `6.36631` and `5` at `0.9C`.
  - The premise it touches: that every internal energy runs on the body's proper time (`H = γD`).
  - Deciding observation: energy and momentum at known speed of a varied carried preparation (I347).
- **`F.CLOCK.phase`** uses MX-P05's `γ` (IMPORT) only. The laboratory-clock alternative `g = 1` is not formalized.
- **`S.EVENT`, `T.EVENT`, `E2.P3`.** No update time, no merged internal spaces, no independent draws. The author's setup stands (HINT, `msg_714`).
- The step under attack, merging the frames' values into one horizon, is not touched by any statement.
- Agreement with general relativity is counted nowhere.

## 4. Where a faithful statement is still weaker or stronger than its source (rule 9)

**Weaker**, with reason:
1. **Q.VAR.euler, Q.VAR.Jdot, F.WAVE.var, F.WAVE.modalE, F.PORT.copy, F.PORT.reflect** are stated for smooth states on the closed rectangle. The finite-energy states of `H¹₀ × L²` are not covered.
   - The source derives the variation and `J̇_Q = 0` "for smooth states". For finite energy it appeals to the modal argument; that is the L1/L2 bridge, mathematics not yet in the package.
2. **E.VAR.modeeq** is stated for agent B's smooth `2π`-periodic fields (exact on the loop), not for finite-energy data `H¹_per,0 × L²`. The field equation is on the closed loop at interior clock readings.
3. **E.VAR.phase, E.VAR.power, T.EXTRA.284-287.** Hamilton's equations are taken mode by mode over countably many modes (the canonical evolution, IMPORT).
   - `J_Q` is a `tsum`. Lean gives `0` for a non-summable family; physical finite-energy data are summable. Summability of the receiver energies is assumed.
   - "Rotation of the wave by `Φ`" is proved in the existence direction: the rotated free motion solves the coupled equations.
4. **I.OWNER.carriage** is stated for motion along one axis. The invariant depends only on `|V|`.
5. **S.FIN.metric.** The family's dispersion is the statement's hypothesis, as the brief asked. I-sp derives it from `Δ_λ = Δ_K + (λ⁻²−1)V²` and the round spectrum. That derivation is L3 mathematics, not formalized (track MF's open leaf `smf_dispersion`).
6. **S.EVENT.momentum, T.EVENT.momentum.** `ΔP = 0` is the C-JUMP premise itself; the source names no other ground for it. `D_σ` and the initial energies are the CE example's data (I-sp 449-455); their derivation is outside these claims.
7. **V.I.sign, T.EXTRA.242.positive** test the printed central values, as I197 states, not an evaluated `D_i` beyond its printed text.

**Readings of mine**, labelled as such:
8. **C.LIFT.scale.** The band action is `I = Mω_h(|a_h|² + |a_{−h}|²)`, that is `b_m = √(Mω_m)a_m`. The source does not print `b_m`; the `λ²` law holds for any quadratic normalization.
9. **S.CHART.orbit.** The orbit vector in the weight basis `e^{ikφ}`, `k = 0..3`, and the line spanned by the first two basis vectors are my explicit choices.
10. **S.CHART.scalar.** Equation (1) is written through the coordinate Laplace–Beltrami operator of S238's metric. `S` is formalized as the axis reading of every one-parameter left-turn family.

**Stronger** (wider classes or extra conjuncts):
- `RField` needs no mixed partials.
- Stationarity is assumed only along smooth product variations.
- Any group and chart (S.CHART.scalar); any normed space or inner product space (G.CENTRE.*); every `3×3` matrix (C.COMP.det); any six-element types (F.PREP.bij).
- Added conjuncts: the bound `E ≥ |νJ|` (C.SPECT.twosquares); `Ḣ_Q = 0`; the frozen goal at the faithful instance (S.FIN.metric).

No result was weakened below what its source derives. No caveat was added to a derived result.

## 5. What is not yet understood (rule 10)

- Whether the 13 premises of section 2 follow from the three objects is not shown either way by this run.
- The finite-energy versions of the variation and modal claims (items 1-3 above): mathematics, the L1/L2 bridges.
- The metric family's dispersion from the round spectrum: mathematics, L3.
- No R or O leaf arose: every missing step was mathematics and was proved.

## 6. Guard, logs and disclosures

- **Guard.** `check` exits 0 (36 frozen files unchanged). `audit` exits 0 (515 declarations, 13 leaves, 0 problems). No `Pilot.Closed` theorem has a hypothesis.
- **Logs** (`reports/pilot/R/logs/`): `build_<Module>.log` for all 18 modules, each exit 0; `Read.log`; `gen_data.log` (with the sha256 of both evidence files, matching `SHA256SUMS.txt`); `guard_check.log`; `guard_audit.log`.
- **Agent B's files.** Your message says both "do not read or change its files" and that agent B's share is built (`FREEZE_analysis.json` freezes it). I read the frozen `Patterns/Analysis/*` statements to compose with them, and changed nothing.
- **Track MF's module.** I imported `Pilot.MF.DataClosures` for its generated `Σ_c` values and its falsity theorem. No MF, MA or P file was changed.
- **Generator.** `reports/pilot/R/scripts/gen_data.py` wrote `Pilot/R/Data.lean`, as track MF's generator did for its data.
- **Scratch and refusals.** A scratch module used for lemma-name checks was deleted. One shell-based edit attempt was refused by the permission system; every file was written with Write or Edit.
- **No outside service** was contacted. The token cost is not known to me.

Files are in `~/lean\patterns`:
- the modules, in `Pilot\R\` (`Rect.lean`, `Algebra.lean`, `Algebra2.lean`, `Events.lean`, `Sampler.lean`, `Receiver.lean`, `Integrals.lean`, `Analyser.lean`, `Census.lean`, `L11.lean`, `Centre.lean`, `SpinChart.lean`, `SpinScalar.lean`, `Charge.lean`, `ModeEq.lean`, `Leaves.lean`, `Parse.lean`, `Data.lean`, `Read.lean`);
- `reports\pilot\R\register.json` and `reports\pilot\R\deps.json`;
- the generator, `reports\pilot\R\scripts\gen_data.py`;
- the logs, in `reports\pilot\R\logs\`.
