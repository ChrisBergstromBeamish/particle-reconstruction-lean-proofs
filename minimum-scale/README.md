# MIN-1 · Minimum action, minimum separation and the scale of a vibration

## The author's setup

**HINT**, 30 November 2026, msg_864. The message numbers on this page are passage locators. No individual ruling ID was supplied for these messages.

> We chose a minimum positive action before, and this twas derived from the wave function interferring with itself in thre past and future. We needed a minimum distance in space and time so that the internal spaces of the particle didn't interfere with themselves. Codex can find the derivation and we can convert it into lean.
>
> Here's another way of looking at it the requirement of a minimum size or scale. Any measurement is reall relative. There's nothing fundamental about what small is. So, we need an anchor to say "what small is, which is what everything is based off of." Whatever the vibrations is our "minimum size". Everything else is based on that. It's also based on the planks constant.
>
> So, you're looking at the scale.
>
> I could also say that "the units of measurement and time are fixed by these values." Does that logic make sense?

**HINT**, 28 November 2026, msg_714, OPL-0006.

> A record isn't anything. It's just an observation that collapses the wave function"
> Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension

**HINT**, 30 November 2026, msg_865.

> The science can tell us, but we need a standing wave in all internal dimensions, and it can't interfere with itself in the past and future. There's a (very unlikely) chance that a pattern in a single dimension or space (a subset of the full standing wave)  can exist if and only iff it's part of a larger standing wave (frequency components cancel in that one wave but are carried by other internal spaces), but it doubt it. But, we need to allow for this idea.

One observer compares the same particle's previous configuration with one candidate configuration. The previous wave supplies the comparison and carries its energy once. In the spacetime proof the fourth coordinate is $ct$. In the modal proof each application uses one pattern, one internal space, one registered basis and that wave's positive energy. A correlated outcome may enter several separate maps.

The agreed **I03-TIME** input of 28 November constructs the CE point-laboratory event at one $T_*$ on COL-P08–P16, GT C-LIFT, C-DOMAIN and the worked preparation. Conservation requires a compensating change at the same time for an otherwise uncompensated jump on a closed account. Its universal necessity test stops at balanced intermediate readings and changes invisible to those readings. **I03-SPACE** constructs separate typed interfaces with shared support on GEO-E06, LT-P04–P09, FC57 and COL-P17. The sector-initiated case also uses COL-P14 and DY §9. Its necessity test stops at the equal-total endpoint set, which supplies neither the initiating support nor the component maps. MIN-1 bounds displacement between configurations. The author's common-time update and its separate event maps retain these I-03 end states. [Source and premise findings](reports/sources_found.md)

## What the two proofs establish

**The geometric manuscript proves, on its premises P1–P4, a separation in all four directions. The published manuscript proves, on A1–A7, an observer-scoped displacement bound from a finite positive energy cap. Planck's constant anchors the action floor.** The first manuscript measures occupied overlap with a squared-gradient tensor. The second measures a canonical phase pairing with its first positive frequency moment. Their respective physical applications have different premises.

Both working manuscripts are dated 28 November 2026, version 1.0. The first is *Minimum Collapse Separation in $M^{3,1}$*, §§3–6. The second is *Minimum Collapse Step in an Accessible Region*. Comparison with release v2.8.0 locates the entire textual change in four references in §4. The released equations and numerical code match the second manuscript. The agreed restatements are *II-collapse*, §II-M, and *II-granularity*, “What admission passes to Collapse and to the minimum-step theorem”. [Manuscripts, hashes and premise registers](reports/sources_found.md) · [Published proof](https://chrisbergstrombeamish.github.io/general-relativity/Bridge/Minimum-Collapse-Step/)

### Occupied overlap in past and future directions

**PROVED ON P1–P3**, in the common affine chart. Let $f\ge0$ be a normalized $H^1(\mathbb R^4)$ comparison profile, $f_a(X)=f(X-a)$, $B(a)=\int f f_a$ and $K_{ij}=\int\partial_i f\,\partial_j f$. Then

$$
2[1-B(a)]=\|f-f_a\|_2^2\ \le\ \int |a\cdot\nabla f|^2
           =\sum_{i,j}a_i a_j K_{ij}.
$$

For a smooth compact profile, integration along $X-sa$, $0\le s\le1$, gives the translated difference. For the directional derivative $g(s)$, integrating $(g(s)-\bar g)^2\ge0$ gives the mean-square bound. Fubini and translation invariance then give the middle inequality. The formal proof passes to the $L^2$ limits of the profile and all four partial derivatives. The integral defining $K$ is part of the proof. `of_component_limits`, `segment_bound`, `smooth_bound`, `tensor_integral` and `geometric_bound` carry the chain. [Geometric module](MinimumScale/Geometric.lean)

**PROVED ON P4** as well, literal occupied nonoverlap gives $a^TKa\ge2$. For a nonzero normalized profile on all of $\mathbb R^4$, manuscript §5.2 also shows that $K$ is positive definite. A zero directional derivative along a nonzero direction would make the profile constant on almost every parallel line. A nonzero constant there is incompatible with its finite squared integral. The excluded sublevel of $a^TKa$ is therefore an ellipsoid (manuscript §5.2, (15) and (23); positive definiteness is not formalized here, and `excluded_near_zero` carries the open neighbourhood). The equivalence $B(a)=0\iff f(X)f(X-a)=0$ almost everywhere uses nonnegativity. **PROVED ON P4b**, $B(a)\le\eta<1$ gives $a^TKa\ge2(1-\eta)$ and excludes an open neighbourhood of zero. $B(-a)=B(a)$. A pure fourth-coordinate shift gives $c^2\Delta t^2 K_{44}\ge2(1-\eta)$ for either time direction. Cross terms enter the full contraction on a mixed step. `nonoverlap_iff`, `overlap_neg`, `literal_separation`, `excluded_near_zero` and `axis_separation` establish these statements. [Geometric module](MinimumScale/Geometric.lean)

**PROVED ON P5–P6** in addition, $K_f\preceq\Lambda^2 h$ and $\eta_f\le\eta_{\max}<1$ across the class give $d_h(a)\ge\sqrt{2(1-\eta_{\max})}/\Lambda>0$. On a **nonempty closed** set of passing placements, the least distance in a positive ruler is attained. `ruler_floor` and `attained_on_closed_set` give the two conclusions. The source's compact sine packet illustrates the difference in their values. Its exact minimum is $\min_i L_i$, while the guaranteed lower bound is $\sqrt2\,\min_i L_i/\pi$. For the four example widths these are $0.8$ and $0.3601265265$. The source's Gaussian has positive occupied overlap at every finite shift. P7 is the separate physical existence question. The manuscript also proves three further results, not formalized here. For every $0<\eta<1$ the passing set $\{B\le\eta\}$ is nonempty and closed, since $B(a)\to0$ as $|a|\to\infty$ for every $L^2$ profile (§5.8; `continuous_overlap` gives the continuity). The contraction $a^TKa$, with the ruler transformed alongside, is unchanged under affine coordinate changes (§5.10, (54)–(56); checked numerically in the reports). A general candidate with $\|f-g_a\|_2\le L\,d_h(a)$ obeys the same kind of bound (§6.5, (64)–(65)); the estimate (64) itself is not yet derived for actual candidates. [Geometric module](MinimumScale/Geometric.lean) · [Numerical example](reports/numeric.json)

### The published pairing and MS (26)

**PROVED ON A2–A5** for one positive-action, positive-energy packet. Set $Q=\sum_j|b_j|^2$, $p_j=|b_j|^2/Q$, $E=\sum_j\omega_j |b_j|^2$ and $\theta_j=\mathbf k_j\cdot\Delta\mathbf x-\omega_j\Delta t$. A3 identifies the candidate coefficients in the same basis. Thus $A=Q^{-1}\sum_j\bar b_j b'_j=\sum_j p_j e^{i\theta_j}$, $\sum p_j=1$ and $\sum p_j\omega_j=E/Q$. A4 gives the first inequality and A5 gives the last spatial estimate,

$$
1-\eta\le1-|A|\le|1-A|\le\sum_j p_j|\theta_j|
\le \frac{E}{Q}\left(\frac r c+|\Delta t|\right),\qquad r=\|\Delta\mathbf x\|.
$$

Here $|1-e^{i\theta}|\le|\theta|$. The proof applies to finite sums, countable sums with finite action and first positive moment, and a corresponding mode measure. No second frequency moment enters. Rearranging gives MS (25),

$$r+c|\Delta t|\ \ge\ (1-\eta)Qc/E.$$

**PROVED ON A1–A7**, substituting $Q\ge\hbar$, $0<E\le E_D^{\rm cap}$ and $\eta\le\eta_{\max}<1$ proves MS (26) and its Euclidean consequence MS (29),

$$
r+c|\Delta t|\ge\frac{(1-\eta_{\max})\hbar c}{E_D^{\rm cap}}>0,\qquad
\sqrt{r^2+c^2\Delta t^2}\ge\frac{(1-\eta_{\max})\hbar c}{\sqrt2\,E_D^{\rm cap}}.
$$

In pure time the spatial term drops out before A5, giving $|\Delta t|\ge(1-\eta)Q/E$. In pure space put $\Delta t=0$ in (25). A common-frequency packet has $|A(0,t)|=1$ at every delay. Two phase contributions can cancel despite occupied overlap. The support implication requires the same canonical functions and measure. The earlier proof's restriction to all-space translates cannot be assumed for a fixed observational window (MS (16) and (45); not formalized). The manuscript also shows that a fixed bounded domain with $Q=\hbar$ admits phase zeros at $t_n=L/(2nc)\to0$ as the positive energy grows (MS (37)–(40)), so a bounded domain and $Q=\hbar$ alone fix no uniform phase-separation time. Bounded positive energy density and bounded volume suffice for a finite cap (MS (35)–(36)). MS (46) gives a separate finite-domain profile route.

`canonical_pairing`, `counting_pairing`, `phase_estimate`, `packet_step`, `ms26`, `euclidean_step`, `pure_time` and `common_frequency` carry these results. `observer_class` puts the cap and the common margin outside the quantifier over accepted comparisons. Actual occurrence requires A8. [Pairing module](MinimumScale/Pairing.lean) · [Class theorem](MinimumScale/Bridge.lean)

### Which action has a least positive value?

**HINT**, 30 November 2026, msg_855.

> If it's not a proper stanging wave, then you have constructive and destructive interference. The wave function can't exist. Is this the question you were asking?

**PROVED ON C-LIFT and C-DOMAIN** for the complete spin family. GT G17–G21 gives the period $2\pi Q$ and the closing $e^{2\pi iQ/s_*}=1$. The positive closing spectrum has least element $s_*$, and any nonzero difference of independently closing actions has magnitude at least $s_*$. The 7 November standing ruling fixes $s_*=\hbar$ by **CAL**, the Planck anchor. The orientation-sphere period at that floor is $2\pi\hbar=h$. The packet action, the turn integral and the calibrated numerical value have distinct roles. `least_sector` and `action_difference` use the certified `CollapseFromObservation.wholeTurn_iff` and `wholeTurn_pos_ge`. [Action module](MinimumScale/Action.lean)

**PROVED ON the TRIP-1 premises.** One lossless circuit of action $2\pi J$ has multiplier $e^{2\pi iJ/s}$. The wave left by the trips exists exactly when $J\in s\mathbb Z$. The positive mathematical trip readings have an attained least value $s$. The same selection holds, in the limit, for the equal-weight mean over the signed trip counts $-N,\dots,N-1$ (`signed_trip_limit`). Read with the negative counts as the wave's returns before the comparison and the positive counts as its returns after it, this is the formal form of the wave interfering with itself in the past and the future (msg_864): on TRIP-1's premises only whole turns survive, and the least positive reading is $s$. Reading signed counts as past and future returns is an identification of the cycle, UNTRACED, with ROUTE-TURN and TRIP-DOMAIN. The bilateral result uses the certified `tendsto_tripAvg` for $x$ and $-x$. A physical identification of these circuits with particular histories requires the actual comparison. Simultaneously multiplying $J,s$ by any positive factor preserves TRIP-PHASE. If the complete positive spectrum of these readings is the calibrated spectrum, uniqueness of its least element gives $s=\hbar$. If that packet's $J=Q$, `step_from_trips` uses the calibrated whole-turn result directly as MS A1. Lean uses `Trips.wave_exists_iff_wholeTurn` by name in `trip_least` and `calibrated_packet`. [Action module](MinimumScale/Action.lean) · [Bridge](MinimumScale/Bridge.lean) · [TRIP-1](../collapse/collapse-from-observation/WHOLE_TURN.md)

**PROVED** on the mathematical free-mode domain, scaling $b\mapsto d b$ multiplies $Q,E$ by $d^2$ and preserves $A$ for **every** displacement. For every positive $Q$ and every $\epsilon>0$ there is such a packet with $0<Q'<\epsilon$. **STOPPED AT** the physical implication from past/future overlap to a complete primitive positive-action cycle. The archived geometric proof contains no action in its comparison norm. Its separation result and the conditional least-action result above both stand. In electric space the designated whole turn reads signed $J_q$. A complete electric wave with $J_q=s_q$ can carry positive oscillator action $5s_q/3$ (*II-granularity* (9)). Identifying a signed turn with $Q$ requires its own derivation. This also leaves open the correlated whole-wave domain of msg_865. [Free-action scaling](MinimumScale/Pairing.lean) · [Physical targets](MinimumScale/Targets.lean)

## Which scale a vibration fixes

**HINT**, 30 November 2026, msg_860.

> Yeah, what sets the length and frequency of an internal wave? My intuition is that the wave is vibrating at a speed of C, but this is just a guess.

**PROVED ON each specified free Form.** At fixed dimensionless index and factor $f$, $\omega=fv/r$. Under $r'=\lambda r$, $v'=\sigma v$, the transformed frequency is exactly $(\sigma/\lambda)\omega$. Choosing $\lambda=\sigma>0$ preserves every indexed frequency and the fractional-position profile. Rescaling the raw amplitude by $u>0$ and the storage coefficient by $1/u^2$ also preserves the modal action and energy at that same frequency. For electric Cauchy data the Pilot theorem gives $L'=\lambda L$, $v'=\lambda v$, $\alpha'=\alpha/(\lambda u^2)$, with both quadratures multiplied by $u$. At $u=1$ this gives $\alpha'=\alpha/\lambda$, unchanged amplitudes and unchanged $J_n,I_n,E_n$. The full Pilot amplitude factor is $\sqrt{\lambda_s/(\lambda_\alpha\lambda_v)}$. [Forms module](MinimumScale/Forms.lean) · [Pilot general electric scaling](../Pilot/R/Algebra2.lean)

| Space | $f$ in $\omega=fv/r$ | Conditions on the scaling |
|---|---|---|
| Electric | $n\pi$ | Fixed ends, two value directions, $\mu_q=\alpha_qL_q/2$. |
| Colour | $\lvert k+1/2\rvert$ | Marked sign-reversing seam, $\nu_C=v_C/a_C$. |
| Flavour | $n\pi$ | Fixed ends and normalized interval measure. |
| Spin | $\sqrt{\ell(\ell+2)}$ | Admitted degrees on the unit round space give the rate $\Omega$. A physical radius in $\Omega=v/a$ needs SIZE-S. |
| Inertia | $n$ | Mean-zero free circle. |
| Gravitational coupling | $n\sqrt{F_G}$ | Same frozen positive tidal factor on the receiver clock. |
| Charge coupling | $n$ | Free receiver on the apparatus clock. |

`dispersion_iff` proves the transformation in both directions for all seven mode constructors. `shape_symmetry`, `amplitude_symmetry` and `electric_symmetry` specify what happens to the wave itself. **PROVED ON** LEDGER and the original premises of the frozen edition-1 observation predicate, `observation_partner` gives every agreeing point a second point at the same $C,s_Q$ and with all seven sizes increased, while retaining the named nonnegative floors. This uses the stronger fixed-speed partner of SPEED-1. At fixed $C$ an independently identified frequency with known factor $f$ instead gives $r=fC/\omega$. [Forms module](MinimumScale/Forms.lean) · [SPEED-1](../internal-wave-speed/README.md)

### Units table

Write $(L_0,T_0,E_0)$ for three positive reference units. The forward observations for action and speed are $E_0T_0=s$ and $L_0/T_0=C$. The action and speed fix two **combinations**. At $s=\hbar$, any $L_0>0$ gives $(L_0,L_0/C,\hbar C/L_0)$.

| Anchors present | Fixed quantity or inverse | Remaining freedom |
|---|---|---|
| Planck action | $E_0T_0=\hbar$ | Choose positive length and time. |
| Action and registered speed | $L_0/T_0=C$, $E_0T_0=\hbar$ | Every $(dL_0,dT_0,E_0/d)$ agrees for $d>0$. |
| Plus a length reading $y=f_L L_0$ | $L_0=y/f_L$ | One positive unit triple. |
| Or a period reading $y=f_T T_0$ | $L_0=Cy/f_T$. For $\omega=fC/L_0$, $f_T=2\pi/f$. | One positive unit triple. |
| Or a mode-energy reading $y=f_E E_0$ | $L_0=f_E\hbar C/y$. A pure mode with known action $n\hbar$ has $f_E=n f$. | One positive unit triple. |

**PROVED**, `classify` and `scale_orbit` give all solutions and a partner at every positive length multiplier. `indexed_vibration` derives the period and energy factors from the mode dispersion and its specified action. `three_anchors` proves **existence and uniqueness** for every positive third reading with known factor. Taking the vibration's size as the reference makes $L_0=\text{size}$, $T_0=\text{size}/C$, $E_0=\hbar C/\text{size}$. This fixes a unit system. Sizes of other internal spaces still require their dimensionless ratios to that reference. A measured pure-mode energy gives an equality in this table. The regional energy cap in MS (26) gives a lower bound on displacement. [Units module](MinimumScale/Units.lean)

**Measured action.** Millikan's 1913 oil-drop timings and 1916 stopping-potential series are the primary observations. The Table XX columns already contain an apparatus reduction. With primitive charge spacing $\Delta=\kappa_Qs_Q$ and sodium slope $S=600\pi/\kappa_Q$ in the historical conventions, $\kappa_Q=600\pi/S$, $h=\Delta S/300$ and $s_Q=h/(2\pi)$. The published-charge route gives $1.04549264\times10^{-27}$ erg s. Drops 1–57 and the reported sodium slope give $1.04587872\times10^{-27}$ erg s, with propagated uncertainty $0.00568\times10^{-27}$ erg s under the stated apparatus assumptions. The reserved drop-58 prediction is $84.83188518$ against $84.83$, and the reserved lithium mean slope differs from sodium by $+0.2301\%$. Stokes drag with slip, stopping work, the historical unit conversion and physical electric identification retain their premise labels. The modern SI definition gives $\hbar=6.62607015\times10^{-34}/(2\pi)$ J s. The two historical routes lie below the SI value, by 0.86% (published charge) and by 0.82% (drops 1–57 with the sodium slope); the second difference is 1.5 times its stated propagated uncertainty. `millikan_inverse`, `millikan_training` and `millikan_action` reuse the certified historical arithmetic. [1913 primary source](https://doi.org/10.1103/PhysRev.2.109) · [1916 primary source](https://doi.org/10.1103/PhysRev.7.355) · [Historical reductions](../Patterns/Finite/Historical.lean)

**HINT**, 30 November 2026, msg_856.

> It's not a requirement to be able to read one internal space directly all the time. Check my logic, but we can only observe things by bouncing particles off them, and look at how the particle changed. So, our observations are limited by the particles that we can bounce off internal waves. Particles are standing waves in all the internal spaces, and I don't think we've often be able to observe just one interal wave or space.

**Third-anchor test.** A measured change in a probe can supply the third reading when its calibrated response identifies the indexed vibration in the complete preparation. Register the indexed mode, its positive factor, clock, ruler and, for energy, its action count and energy ownership. With exact factors and fixed $\hbar,C$, the relative uncertainty of $L_0$ has the magnitude of that of the third reading to first order. The sign of the energy inverse is negative. More generally $\delta\log T_0=\delta\log L_0-\delta\log C$ and $\delta\log E_0=\delta\log\hbar+\delta\log C-\delta\log L_0$, with covariances retained for correlated readings (first-order propagation; not formalized). Test an independently timed second indexed harmonic or a separate energy preparation against the inferred size. No eligible third reading for a particular physical internal mode was supplied to MIN-1. [Units and inverses](MinimumScale/Units.lean)

## Premise table and law list

| Premise and source | Label or status | What rests on it and disposition |
|---|---|---|
| msg_714, msg_855, msg_856, msg_860, msg_864 and msg_865 | HINT | Setup and questions. Criterion 2 for the words. |
| P1, P2, P3, geometric §3 | UNTRACED as physical identifications | Common affine comparison, finite normalized $H^1$ event profile and fixed-shape translation. The analytic theorem passes criterion 1 on its specified mathematical domain. |
| P4 and optional P4b | UNTRACED; HINT behind it: msg_864, msg_865 | Literal occupied exclusion or a specified threshold, a formal reading of those hints. On the law list for the author's review. Whether actual admission implies it is not yet understood; the actual event comparison (G1, G9) or an observation that constrains it would settle it. |
| P5, P6, P7 | UNTRACED as physical inputs | Positive registered ruler, a class-wide tensor/margin bound and an actual successor respectively. P7 enters existence. On the law list for the author's review; their physical source is not yet understood (G1, G2, G5). |
| A1, GT G17–G21 | Conditional | DERIVED on UNTRACED C-LIFT and C-DOMAIN, with CAL, the Planck anchor, for the numerical unit (an OBSERVED value used as the anchor under the 7 November ruling; II-collapse files CAL as IMPORT, II-granularity OPL-0381 files the identification as UNTRACED). Travelling spin adds FC-SECTOR, optical A1 needs PH-P09 and optical CAL. No general A1 for the remaining spaces follows from their free Forms. |
| A2, OPL-0054 | DERIVED on each named free positive-frequency family | Positive wave energy $E=\sum\omega_j\lvert b_j\rvert^2$. Maxwell is IMPORT in the optical example. Interacting phase/energy ownership is UNTRACED. |
| A3, OPL-0055 | UNTRACED generally | Same-mode external comparison. Free time, matched FX translations and the optical comparison retain their own domains. |
| A4, OPL-0056 | UNTRACED generally; HINT behind it: msg_864, msg_865 | Actual admission implies $\lvert A\rvert\le\eta<1$ in the registered pairing. |
| A5, OPL-0057 | UNTRACED generally | External spectral inequality $c\|\mathbf k_j\|\le\omega_j$. Used on spatial displacements. |
| A6, OPL-0058 | UNTRACED generally | Finite common cap on the same positive phase-governing energy, including required driving resources. |
| A7, OPL-0059 | UNTRACED generally | Common $\eta_{\max}<1$. Literal disjointness in the same pairing gives $\eta_{\max}=0$. |
| A8, OPL-0060 | Separate physical claim, UNTRACED | A supported successor on the same preparation. A3–A8 are on the law list for the author's review outside the restricted derived cases; what fixes them physically is not yet understood (G3–G5, G9). |
| TRIP-1 Part B and the cycle identification | OBSERVED provisional external interference, IMPORT PAP1-1 summation (premise 1 of the all-paths run AP1; not paper 1), UNTRACED ROUTE-TURN, TRIP-PHASE, EXIST-READING | The physical trip interpretation and its internal domain. TURN-Q names the electric cycle, TRIP-DOMAIN decides which wave makes the trips. $J=Q$ and a common calibrated primitive spectrum are separate identifications. |
| Seven Forms, SPEED-C and SIZE-S | UNTRACED physical Form selections and SPEED-REG clock/ruler identification, HINT for the candidate speed | Q P1–P4, CC-P01/02, F P1–P3, spin A1–A3, IP1/2/4, GP2–4, EQP2 and SIZE-S have the domains in the table above. The dilations pass criterion 1 on those Forms. |
| Millikan 1913 and 1916, SI and the third reading | OBSERVED apparatus readings, IMPORT reductions and SI definitions, UNTRACED physical registrations | The historical action uses CU-P01/P12, CU-P02/P13 and electric P5 for primitive charge. A mode reading needs its own registered factor. |
| $L^2$ estimates, turn arithmetic and positive-unit algebra | DERIVED | Criterion 1 on stated mathematical hypotheses. Unreviewed laws and physical imports for the mathematics alone are **none**. |

The machine-readable law list names the origin, dependent result and disposition of each item. Each claim in the receipt identifies its physical inputs. [Premise register](reports/register.json) · [Law list](reports/laws.json) · [Receipt](reports/receipt.json)

## Appendix C. GR comparison, differences from established physics, and obligations

**GR premises touched.** No step uses a premise of general relativity, and no result identifies a horizon across frames. The calculations use one observer's positive rulers. Three results touch premises of general relativity.

1. *One metric shared by every observer, with each length a frame-independent invariant.* MS (26) is scoped to one observer's accessible class, with that observer's own cap $E_D^{\rm cap}$. The manuscript states that a common minimum for every observer and epoch is not derived (MS §6.3). Nothing in MIN-1 merges different observers' floors into one value.
2. *The light-cone spectral condition*, $c\|\mathbf k_j\|\le\omega_j$ on the external light speed. It enters MS (25)–(26) only as A5 (UNTRACED), and only in the spatial term; `pure_time` needs no such condition. Timing an indexed mode and measuring its wavelength on independently registered rulers tests A5 for that mode.
3. *A body's history as a continuous curve, with arbitrarily small displacements between its positions.* On P1–P6, or on A1–A7, successive collapse configurations of one particle have a positive least displacement. Where the two part, the burden is on that premise. The observation that bears on it: successive collapse configurations of one registered particle, their displacement measured on one observer's registered rulers, compared with the floor for its class. No such observation was supplied to MIN-1.

MS (34)'s forward-trajectory condition $r\le c\Delta t$ (OPL-0062, IMPORT from special relativity) is not used.

**Differences from established physics** (comparison only, IMPORT; they decide nothing).

1. Standard quantum theory sets no least displacement between one particle's successive collapse configurations. MS (26) and geometric (34) give one on their stated premises.
2. The pure-time bound $|\Delta t|\ge(1-\eta)Q/E$ has the form of the standard quantum speed limits (Mandelstam–Tamm, Margolus–Levitin), which standard physics obtains from a Hamiltonian and its evolution. MS obtains it from the mode-sum pairing with no Hamiltonian, commutator or uncertainty relation (MS §2). Its energy is the whole positive mode energy, with coefficient one, where Margolus–Levitin has $\pi/2$ on the mean energy above the ground level.
3. The standard Planck length $\sqrt{\hbar G/c^3}$ contains $G$. MIN-1's lengths are $\hbar c/E_D^{\rm cap}$ and the size of one registered vibration; no $G$ enters.
4. The SI fixes its units of time, length and energy by an action $h$, a speed $c$ and one atomic vibration, the caesium-133 hyperfine transition frequency. The units table has the same three-anchor structure, with an indexed internal vibration of the particle's own standing wave as its third anchor.

**Obligations.** Requiring the internal speed $C$ to equal the registered external light speed would add the physical clock/ruler comparison identified in SPEED-1 and RP premise 2. To test that identification, time an indexed mode and measure its wavelength on independently registered rulers. Conservation supplies no obligation here to propagate the complete update at that speed, convert an accessible boundary into a wall or a resource ceiling, assign one quantum to each coherent component, or require each component of a correlated whole to make independent trips. [SPEED-1 comparison](../internal-wave-speed/README.md) · [Dispositions](reports/laws.json)

## Appendix D. Open Gaps and What Is Required to Close Each

| Exact gap | Why it matters | Current result | What closes it |
|---|---|---|---|
| G1. Finite physical history pair, geometric §§4, 6 | Applies the tensor to an actual transition. | Complete translated-profile inequality. G24 alone has infinite integrated whole-time norm. | Derive a finite event profile, common measure, translated candidate and its occupied-support criterion. |
| G2. Physical ruler and common tensor cap, (33) | Gives a common distance in that ruler. | Each profile excludes a neighbourhood. Compact widths can shrink across the class. | Bound $a^TK_fa/d_h(a)^2$ uniformly over the specified physical pairs. |
| G3. External phase and physical separation, MS (13)–(24) | Controls actual displacement by the same pairing. | Exact canonical bound, with phase zeros possible on occupied support. | Identify the actual old/new canonical basis, phase, energy and external wavenumber, and derive the admission implication there. |
| G4. Uniform energy cap and margin, MS (26) | Gives an observer-scoped numerical lower bound. | The packet and uniform symbolic bounds are certified. | Establish $E\le E_D^{\rm cap}$ and $\eta\le\eta_{\max}<1$ on the same class, interval and driving resources. |
| G5. Physical existence, P7 and A8 | Determines whether a physical successor realizes the comparisons. | Closed nonempty mathematical sets attain a minimum. The sine example realizes one. | Exhibit a supported branch meeting the physical closing, separation, resources and balances. Show physical attainment separately if claimed. |
| G6. Action from past/future overlap alone | Identifies the action selected by history comparison. | Rescaling preserves the normalized pairing. Complete whole-turn families have a least positive sector on their named premises. | Derive the complete physical cycle, its phase and $J=Q$ on the family, and identify its primitive spectrum with the Planck-anchored one. |
| G7. Physical third anchor and speed registration | Selects an actual internal size. | A unique unit triple for each eligible third reading, a partner at every length with only two anchors. | Register $C$ and an indexed length, period or known-action mode energy. Test a second preparation. |
| G8. Correlated wave domain, msg_865 | Determines which waves must close on their own turns. | The whole may contain fractional or cancelling components. | Derive the supported whole and the turn made by each independently complete wave, then test isolated and joint preparations. |
| G9. The agreed CE event as a displacement, *II-collapse* Interface 2, geometric §6.5 | Decides whether MS (25)–(26) and the geometric bound apply to the agreed collapse event itself. | The agreed M-change verdict stops A3 for CE's nontrivial reset at changed modal magnitudes at fixed event coordinates: $\Delta T=\Delta\mathbf X=0$ with $\|b'-b\|/\sqrt Q=\sqrt{2(1-\sqrt{p_\sigma})}>0$. The CE wave passes the numerical A4 predicate only for $\eta\ge1/2$ or $\eta\ge\sqrt3/2$ by branch, and fails literal disjoint internal support. | Derive the physical comparison between the CE event's incoming and outgoing complete pattern, and the displacement bound or replacement bound it obeys (geometric (64)–(65) gives the form). |

[Machine-readable gaps](reports/gaps.json) · [Uncertified target statements](MinimumScale/Targets.lean)

## Producer checks

`MinimumScale`, the separate `MinimumScale.Targets` module and `Quarks` built. Direct Lean kernel replay passed. The 68 authored theorems and two generated extensionality lemmas use only `propext`, `Classical.choice` and `Quot.sound`. The dependency reader found 274 declarations across the seven piece and target modules. All 194 frozen files matched their manifest. The Quarks guard returned `G5 unknown unit MIN-1` before its own kernel stage because its contract has no MIN-1 entry. The numerical checks passed for 10,000 modal families, 1,000 geometric displacements, 121 overlap integrals, 1,000 coordinate changes, the two historical inverses, 256 exact scale cases and two trip sums. [Build and kernel log](reports/build.log) · [Axiom output](reports/axioms.txt) · [Guard output](reports/guard.json) · [Numerical results](reports/numeric.json)

## Integration and review

In the receiving project, `MinimumScale` and `MinimumScale.Targets` were rebuilt, the 70 axiom printouts were rerun (identical, only `propext`, `Classical.choice` and `Quot.sound`), the kernel checker replayed all eight modules, and the numerical checks were rerun (identical results). One independent Claude review under the Iron Man protocol and the author's audit text returned PASS WITH EDITS, with no blocking finding; its edits were applied in one round. [Review](reports/review.json) · [Disposition](reports/review_disposition.json)

## Why every derivation rests on an observation, and what cannot be forced

**HINT**, 30 November 2026, msg_876. Message numbers here are archive locators. No ruling ID was supplied for these passages.

> Sure, but I think we need to explain this anchors are anchors, not proofs
> Let's explain why all proofs and derivations needs to fundamentally rest on an observed quantity. Let's prove that these are fundamental quantities.

**HINT**, 13 November 2026, msg_75.

> It's not going to be derived. Instead, it will be anchored on observations and it can be used to help contruct Geometry, Granularity and Collapse.

And:

> It should also be noted that all derivations need to be anchored to an anchanor. Otherwise, we get into an infinite derivation loop.

**HINT**, 30 November 2026, msg_872.

> C can be the units that all speed is expressed as. It defines speed as a measure between "stopped" and "the fastest possible speed".

Follow the prerequisites of a physical calculation back to their sources. A well-founded derivation reaches inputs. To see which inputs give a ruler its size, make every length and time twice as large and halve the energy unit. Every like-dimensional ratio gives the same reading. Even the action and speed units keep their old values. A measured period of an identified vibration distinguishes the two rulers because the second period is twice the first. The observation supplies the scale. The proof tells us exactly what that observation fixes. An anchor is an observed value, not a proof: no theorem here derives the value of Planck's action, of $C$ or of a vibration. The theorems prove that a derivation fixing a scale needs an observed dimensional value (on the scope premise stated below), that these three are enough, that none of them follows from the other two, and what each one fixes once it is read. On the registered Forms, ratio readings, however many, fix no unit. In the author's words of 27 November 2026 (**HINT**): "The observations above can be one of two things. 1. Constraints used to help us choose geomery, or 2. observations that can be used as anchors to fully numerically define the geometry." Among observations, FUND-1 proves that only one whose reading changes when the units are rescaled can anchor a unit.

### Where a dimensional result gets its scale

All short Lean names below belong to `MinimumScale.Fundamental`, except where a different namespace is written. [FUND-1 proofs](MinimumScale/Fundamental.lean)

| Statement | Lean theorem | Premises and status |
|---|---|---|
| From any quantity in a well-founded prerequisite relation, a finite path reaches an underived quantity. No infinite descending path starts there. If every quantity has a prerequisite, an infinite descending path starts at **each** chosen quantity. | `reaches_underived`, `derivation_terminates`, `no_underived_infinite_chain` | **PROVED**, DERIVED mathematics. The relation may branch infinitely. For one quantity: if no underived quantity is reachable from it, an infinite descending path starts there (`no_reachable_underived_infinite_chain`). An infinite descending path either returns to a quantity, a loop, or passes through distinct quantities without end: msg_75's "infinite derivation loop" in either form. |
| In MIN-1's inverse calculation the underived dimensional inputs are exactly action, speed and the registered vibration. The length comes from the channel inverse, time from length and speed, and energy from action and time. | `units_underived`, `unit_derivation_ends_at_anchor`, `calibrated_units` | **PROVED**, DERIVED on the positive unit equations and known vibration factor. |
| If each derivation step follows from its stated prerequisites and the conclusion fixes a dimensional value that changes under rescaling, at least one **reachable underived input** accepts the first point and rejects the rescaled point. | `dimensional_derivation_has_anchor`, `fixing_requires_distinguishing_observation` | **PROVED**, DERIVED mathematics. The step to an observation is **PROVED ON** the scope premise KINDS: every underived input of a physical derivation is mathematics, a Form or an observation, the load-bearing kinds of rule 7 (**HINT**). Then the distinguishing input is an observation whose reading changes under the rescaling: a dimensional observation (`distinguishing_input_is_observation`). |

The third statement supplies the link to observation. Its proof starts at the rescaled point. The dimensional conclusion fails there. If every prerequisite held, the conclusion of a sound step would hold too. Following a failed prerequisite therefore reaches an input at which the two points differ. A statement of mathematics does not mention the units, so it has the same truth value at both points and cannot be that input. The Forms and every ratio reading keep their truth under the rescaling (`forms_at_units`, `ratio_invariant`), so neither can be that input. On the scope premise KINDS, that every underived input of a physical derivation is mathematics, a Form or an observation (the author's rule 7, **HINT**: "only math/physics can be load bearing"), the input is therefore an observation whose reading changes under the rescaling: a dimensional observation, an anchor. `distinguishing_input_is_observation` proves this step in Lean, with KINDS as its explicit hypothesis. A number assigned to the unit by convention, with no observation behind it, would also separate the two points. It is none of those kinds: it names the unit without identifying the scale of any physical preparation.

### What survives every rescaling

The comparison uses one observer and the same mode on the same space. Let $l,t,e>0$ multiply the length, time and energy units. A mode's radius, speed, frequency and normalized amplitude become $lr,(l/t)v,\omega/t,\sqrt{et}\,b$. The equation $\omega^2=v^2\lambda/r^2$, the shape at fractional position and the clock phase survive. Mode action $|b|^2$ gains the factor $et$ and energy $\omega|b|^2$ gains $e$ (reading $|b|^2$ as the mode's action and $\omega|b|^2$ as its wave's energy is **UNTRACED**, AMPL). The dimensionless index, seam and gravity factor stay fixed. The spin zero mode has zero frequency. Registration of a positive period requires a positive frequency. **PROVED ON** the seven free Forms (**UNTRACED** as physical selections). `forms_at_units`, `forms_inhabited`, `phase_profile_at_units`, `modal_rescaling`. [Seven Forms and their domains](../internal-wave-speed/InternalWaveSpeed/Dispersion.lean) · [MIN-1 wave symmetries](MinimumScale/Forms.lean)

At fixed ruler and tick, any positive free mode action can be changed to half of **any** proposed positive bound by scaling its amplitude. Scaling its action reference with it preserves every ratio, including the turn phase on the same routes. A physical packet identified with the calibrated closing spectrum retains MIN-1's least sector. At fixed speed and action, **every** $d>0$ gives the partner $(dL,dT,E/d)$, with radii multiplied by $d$ and frequencies divided by $d$. MIN-1 also constructs a larger-size partner on the original frozen observation predicate with its named energy floors. **PROVED ON** the free Forms for physical modes. The unit algebra has no physical import. `small_action_partner`, `turn_at_units`, `fixed_action_speed_orbit`, `MinimumScale.Forms.observation_partner`. [Action and calibration](MinimumScale/Action.lean) · [Fixed-speed partner](MinimumScale/Forms.lean)

A ratio compares two quantities that acquire the same positive multiplier. Division cancels it. A zero denominator stays zero and supplies no reading. The proof permits any number of ratios, an infinite family, any joint acceptance condition, and mathematical constants. From **every agreeing point**, it constructs another at **any prescribed positive unit triple**. When at least one point agrees with the Forms and the readings (the family of readings may itself be empty, finite or infinite), a function of the units is forced to have a value exactly when it already has that value at every positive triple. In particular, length, time and energy each admit different values. **PROVED**, DERIVED by cancellation and the scale transformations. The physical scope is the registered Forms (**UNTRACED**). `ratio_invariant`, `ratio_partner`, `ratios_force_iff_constant`, `no_ratio_forces_unit`. A length divided by an independently calibrated laboratory metre carries that metre as a dimensional input.

### Why these three are fundamental

Let $s=ET$, $C=L/T$ and $y=fU$, where the measured channel $U$ is length, period or pure-mode energy and its registered factor $f$ is positive. For a **length** reading, $L=y/f$. For a **period**, $L=Cy/f$. For an **energy**, $L=fsC/y$. In every case $T=L/C$ and $E=s/T$. On a pure indexed mode with $r=L$, $v=C$ and positive factor $g$, the period factor is $2\pi/g$. For known action $ns$, the energy factor is $ng$. `indexed_registration` and `vibration_rescaling` carry the actual mode radius, period and energy through the comparison. [MIN-1 classification, scale orbit, unfixed length, three anchors and indexed vibration](MinimumScale/Units.lean)

| Result | What Lean proves | Premises |
|---|---|---|
| **Enough** | `unique_units` gives exactly one positive triple for every positive $(s,C,y)$ by `MinimumScale.Units.three_anchors`. | **PROVED**, DERIVED algebra. Physical action is **OBSERVED, used as the anchor** (msg_874). Choosing $C$ as the speed unit is **HINT** (msg_872); its value is a dimensional reading like the other two: `NotForced.C` shows the observations on file do not force it, and T510 names a reading that would, on IP3 (**IMPORT**). An actual $y$ needs its own calibrated reading. |
| **Needed** | `Needed`: with any one reading dropped, the agreeing points that share the other two readings do not force the unit triple (from `anchor_partner`, inside `fundamental_of_rescaling`). `without_action`, `without_speed` and `without_vibration` give the partner for each, with the other two readings identical and a different omitted value. | **PROVED** for every agreeing point, in **all three** channels, with any body of ratio readings and a known positive factor $f$. |
| **Independent** | `Independent`: for each reading, two agreeing points share the other two readings and differ in it (`DifferentAnchor`), so none follows from the other two together with the Forms and the ratio readings. `replace_anchor` realizes **any prescribed positive replacement** for one reading at fixed values of the other two. `IsFundamental` means needed, enough and independent. `three_fundamental` and `registered_three_fundamental` prove all three clauses, including for a specified indexed mode and channel. | **PROVED ON** a nonempty agreeing family and a known positive factor. The physical identification of the mode, channel and factor is **UNTRACED** until independently registered. A mode travelling at $C$ is an explicit hypothesis when deriving the period and pure-mode factors above. |

For a numerical example, take a length reading with $f=1$ and $(L,T,E)=(6,2,5)$. The three readings $(s,C,y)$ are $(10,3,6)$. Drop action, and $(6,2,10)$ gives $(20,3,6)$. Drop speed, and $(6,1,10)$ gives $(10,6,6)$. Drop the vibration, and $(12,4,5/2)$ gives $(10,3,12)$. Each comparison changes exactly the omitted reading. These numbers illustrate the theorem and are not observations.

These are three independent scale readings for the three base units. "Fundamental" means exactly the three clauses of `IsFundamental` for this set of readings; it does not say that no other set could serve. Three dimensional readings related to these by an invertible map fix the same unit triple (that map composed with `unique_units`; not formalized separately). With known $s,C,f$ and a positive measured interval $[y_-,y_+]$, the length inverse uses the endpoints in their measured order for length and period. For energy it gives $[fsC/y_+,fsC/y_-]$ (monotone arithmetic; not formalized). A second indexed harmonic or separately prepared pure mode tests the calibration. The original reading alone gives a read-back. MIN-1 gives the historical action calibration of the Planck anchor (**OBSERVED, used as the anchor**; its Millikan route carries the apparatus reductions, **IMPORT**, and the primitive-step identification $\Delta=\kappa_Qs_Q$, **UNTRACED**), its uncertainty and its reserved oil-drop and lithium checks above.

### Which statements the observations force

**HINT**, 30 November 2026, msg_876, second passage.

> internal waves at C are allowed by every observation on file, but not forced;
> We can also prove that some things cannot be force, and this is one of them.

`Forced` means that a statement holds at every point agreeing with the specified observations. For an inconsistent set this universal statement holds vacuously. The results here use explicit agreeing points. At **each** chosen $C>0$, frozen edition 1 admits common internal speed $C$. It also admits an electric mode with $v_Q=2C$ at the **same** $C$ and the same $v_Q/L_Q$. Both satisfy all three historical rows, four individual flavour windows, 41 charge rows and five reported spins. Edition 1 has no tagged rest-energy value. **PROVED ON** the edition-1 forward maps. The partner exists at every agreeing common-speed point of **every** data set of the ledger's row kinds: any values of the historical rows, windows, charges and spins, and any rest energies supplied through the ownership map. So no values of these rows force common internal speed wherever such a point exists (`ledger_cannot_force_speed`, from `InternalWaveSpeed.speed_not_forced`). No row of these kinds reads an electric speed: $v_Q$ enters no forward map, and $2C$ is one explicit witness. The witness shows which speed the rows do not read. It does not show that an internal wave moves faster than $C$, and it decides nothing about msg_872's "the fastest possible speed" or msg_860's guess. The historical reductions and evaluated windows are **IMPORT**, the primitive-step identification $\Delta=\kappa_Qs_Q$ and the modal and carried-clock identifications are **UNTRACED**, and the roster charges and reported spins enter as **OBSERVED** at the scope of the edition. `speed_allowed_not_forced`, `double_speed_partner`, using `InternalWaveSpeed.speed_not_forced`. [Frozen rows and missing maps](../quarks/reports/observations.json) · [SPEED-1 witnesses](../internal-wave-speed/InternalWaveSpeed/Identification.lean)

The following are the suffixes of the 24 theorems `MinimumScale.Fundamental.NotForced.<name>`. Each uses its named `Pilot.Unfixed.Constants.<name>` proof on the Pilot's data, for **every** value of the three historical readings and **every** flavour-spacing bound (`pilot_not_forced`). `frozen_replace_constant` also moves that constant to **any prescribed value** on the full ledger predicate, at every agreeing point of **every** data set of the ledger's row kinds, rest energies supplied through the ownership map included (`ledger_cannot_force_constant`). No row of these kinds reads the 24 constants, except the four windows, which read $\log v_F-\log L_F$. For flavour the change preserves $\log v_F-\log L_F$ exactly. Every other affected coordinate leaves the historical and beat combinations intact. **PROVED ON** those observation maps at the labels above. The candidate readings and their forward maps below come from the documents (III-patterns T506–T512) and are **UNTRACED** (CAND) until registered; T510 uses IP3 and T512 uses Ecan, both **IMPORT**. `candidates_force_constants` proves joint uniqueness of all 27 constants if the three historical rows and the 24 candidates are read. Each cell gives, in order, readings that fix each constant on its forward map (`Pilot.Fixes.Constants.<name>_by_candidates`). [Individual forward equations, inverses and separate tests](../reports/pilot/P/REPORT.md) · [Named Lean proofs](../Pilot/P/Constants.lean)

| Source | Constants by Lean name | Readings that fix them on their stated forward maps |
|---|---|---|
| T506 electric | `LQ`, `vQ`, `αQ` | Endpoint separation. Separation and indexed timing. Both, with the energy delivered to that wave on a calibrated circular reference of equal axes. |
| T507 colour | `aC`, `νC`, `MC` | Circumference at the registered seam. Directed indexed timing. Timing and the directed wave's energy at known amplitude. |
| T508 flavour | `LF`, `vF`, `IF` | Endpoint separation. Separation and indexed timing. Timing and the turning-point energy at measured amplitude. |
| T509 spin | `ΩS`, `sS` | Degree-three/degree-one beat. Mechanical angular impulse of a complete axial flip on a one-action doublet. |
| T510 inertia | `aI`, `vI`, `κI`, `C` | Circumference or indexed wavelength. Size and indexed timing. Timing, owned energy and amplitude. External speed and a moving-clock ratio on IP3 (**IMPORT**). |
| T511 gravitational coupling | `aG`, `vG`, `κG`, `lamG` | Circumference. Size and zero-tide indexed timing. Timing, known work and normalized amplitude. Orientation-dependent frequency ratio at independently measured tide after the stated external-moment subtraction. |
| T512 charge coupling | `RE`, `cE`, `κE`, `g`, `η` | Circumference. Size and indexed timing. Timing, wave energy and calibrated amplitude. Full cycle and signed force at a registered source. Full display cycle. The force interpretation uses Ecan (**IMPORT**). |

### Premise table and law list (FUND-1)

| Claim | Premises and labels | Unreviewed laws and imports it rests on |
|---|---|---|
| F1, F1-UNIT. Derivations end at inputs; MIN-1's inputs | WF, UNIT (DERIVED) | none |
| F2-ROOT. A distinguishing input, and the step to an observation | WF, SOUND, UNIT, RATIO (DERIVED); KINDS (**HINT**, rule 7) for the step | none for the mathematics; L-FORMS for the physical scope |
| F2, F2-FORMS. Ratio readings fix no unit | UNIT, RATIO (DERIVED); FORMS, AMPL (**UNTRACED**) | L-FORMS, L-ACTION; L-TURN only for a physical cycle |
| F3, F3-REG. Needed, enough, independent | UNIT, RATIO (DERIVED); PLANCK (**OBSERVED, used as the anchor**); C-UNIT (**HINT**); VIB (**UNTRACED**) | L-FORMS, L-VIB; L-ACTION for the pure-mode energy |
| F4-SPEED, F4-PILOT. Not forced on file | ROSTER, HIST-RAW (**OBSERVED**); HIST-RED, WINDOWS (**IMPORT**); HIST-STEP, MAPS (**UNTRACED**) | L-PRIMITIVE, L-MAPS; imports L-HISTORY, L-WINDOW |
| F4-CAND. The T506–T512 readings force all 27 | CAND, HIST-STEP (**UNTRACED**); HIST-RED, IP3, ECAN (**IMPORT**) | L-CAND, L-PRIMITIVE; imports L-HISTORY, L-IP3 (T510), L-ECAN (T512) |

**GR comparison.** The point of contact is the universal locally invariant optical speed in local inertial frames (**IMPORT**, comparison only). SPEED-2 (reviewed and integrated on 30 November 2026) gives the signed coordinate $\beta=V/C$. On IP3 (**IMPORT**) and the energy coupling $Hq=E$ (**UNTRACED** for a specified carried energy), finite positive-rest-energy speed magnitudes fill $[0,C)$. The FUND-1 witnesses concern the phase speed of an indexed internal wave. IP3 supplies the moving-clock relation in the T510 inverse. RP premise 2 identifies that clock's $C$ with locally timed light (**IMPORT**). Compare an independently timed optical speed with $|V|/\sqrt{1-q^2}$ at measured $0<q=d\tau/dt<1$. Testing $v_Q=C$ separately requires electric timing, an indexed wavelength or ruler and an independent $C$. The ratio proof and the 24 partners use neither the clock law nor the optical identification. FUND-1 makes no cross-frame horizon comparison. Two further premises are touched. *No wave or signal is faster than $c$* (the light-cone bound of special and general relativity): no row on file reads an internal wave's speed, so the rows neither use nor test that bound there; on IP3 (**IMPORT**) the bound $[0,C)$ holds for carried positive-rest-energy speeds. Electric timing with an indexed wavelength or ruler and an independent $C$ would decide $v_Q$ against $C$. *One metric shared by every observer*: each anchor here fixes one observer's units, and no step carries one observer's anchored units to another, so the step under attack is neither used nor supported. **Difference from established physics** (comparison only, **IMPORT**): Planck units take the third unit from the gravitational constant $G$ with $\hbar$ and $c$; here the third anchor is one registered internal vibration, and $G$ is one of the 27 constants, read by the torsion row. [SPEED-2 clock and optical comparison](../internal-wave-speed/README.md)

### What is shown, and what is not yet shown

**Shown, in Lean.** Every well-founded derivation reaches underived inputs; without any underived quantity an infinite descent starts at every quantity. The seven registered Forms and every ratio reading, mathematical constants included, keep their truth under every positive change of the length, time and energy units, so from every agreeing point every positive unit triple is reached and no set of ratio readings forces a unit. A sound derivation of a scale-changing value has an underived input whose truth changes under the rescaling; on the scope premise KINDS it is a dimensional observation. Planck's action (**OBSERVED, used as the anchor**), $C$ as the speed unit (**HINT**, msg_872) and one registered vibration are needed, enough and independent. Edition 1 allows common internal speed $C$ at each $C>0$. On every data set of the ledger's row kinds with an agreeing point (for the speed, an agreeing common-speed point), neither common internal speed nor any of the 24 Pilot constants is forced. The three historical readings with the 24 T506–T512 readings force all 27 constants on their stated forward maps.

**Not yet shown.** That the underived inputs of a particular physical derivation are only mathematics, Forms and observations, and which observations select the Forms themselves; a dimensionless result of the Forms rests on that selection (D-KINDS). A measured third reading for an identified internal vibration (D-VIB). The speed of a named internal wave (D-SPEED). The values of the 24 constants (D-CONSTANTS). The moving clock in the objects' own variables (D-CLOCK). Whether census observations without a forward map read these constants (D-CENSUS).

### Appendix D. Open Gaps and What Is Required to Close Each (FUND-1)

| Location and open question | Why it matters | Present result | What would close it |
|---|---|---|---|
| Three anchors (D-VIB). Which measured $y,f$ identify one physical internal vibration? | Supplies numerical length, time and energy units in a named preparation. | Unique inverse for each positive tagged reading. | Register its mode index, clock, ruler or pure-mode action and energy ownership, calibrated probe response, reading and uncertainty. Test a second preparation. |
| Internal speed (D-SPEED). Which speed does the named mode have? | Distinguishes the two agreeing speed assignments. | Both $C$ and $2C$ pass every row of the edition-1 agreement predicate at the same $C$, and the partner exists on every data set of the ledger's row kinds. | Measure $r,\omega$ and the index factor $g$ independently to obtain $v=\omega r/g$, then compare with an independent $C$. An all-mode claim additionally needs a relation covering its entire domain. |
| Pilot constants (D-CONSTANTS). Which candidate readings have physical values? | Determines the numerical constants of the selected Forms. | All 24 have agreeing partners. The candidate inverses certify identification once the readings are supplied. | Supply the T506–T512 preparations, dimensional calibrations, uncertainty and separate tests. Deriving the IP3 clock from the objects is OP-G2. |
| Clock and optical speed (D-CLOCK). Is the T510 clock's $C$ the locally timed optical speed, and what gives the moving clock in the objects' own variables? | Decides whether a kinematic T510 reading fixes the same $C$ as the optical comparison. | On IP3 (**IMPORT**), measured $V$ and $0<q<1$ give $C=\lvert V\rvert/\sqrt{1-q^2}$; RP premise 2 (**IMPORT**) identifies it with optical $c$. Neither enters the three-anchor theorem, the ratio proof or the 24 partners. | Derive the moving clock in the objects' own variables (OP-G2), or use the T510 route at its IMPORT label. Compare a second speed and an independently timed optical transit in the registered units, carrying both uncertainties. |
| Which inputs a derivation rests on (D-KINDS). The step from a distinguishing input to an observation, and the Forms. | KINDS carries that step. A dimensionless result of the Forms rests on their selection. | Mathematics, the seven Forms and every ratio reading keep their truth under every rescaling, so none is the distinguishing input. The step to an observation is **PROVED ON** KINDS. The Forms carry no dimensional constant of their own (`forms_at_units`); their selection is **UNTRACED**. | For a named derivation, show that each underived input is mathematics, a Form or a registered observation. Derive the Forms from the Geometry; a Form with its own dimensional constant would add a constant needing its own anchor. |
| Observations on file without a forward map (D-CENSUS). Do the census rows read $v_Q$, $C$ or the 24 constants? | The not-forced results cover the rows with a forward map; msg_876 says every observation on file. | The partners exist on every data set of the ledger's row kinds, rest energies through the ownership map included. Listings of rest energies, decays, lifetimes and searches, and R-ratio and structure-function data, enter no agreement row. | Derive each listed quantity's forward map from the seven waves of a tagged whole (a rest energy with each store energy written in the constants), add the row, and test whether a partner survives. |

[Premise register and anchor details](reports/FUND-1/register.json) · [Law list](reports/FUND-1/laws.json) · [Gap details](reports/FUND-1/gaps.json) · [Producer receipt](reports/FUND-1/receipt.json)

**Producer checks.** Both libraries built. Direct kernel replay passed, and the 69 theorem axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The dependency reader found 403 declarations in the new module. All 194 frozen files matched. Numerical checks passed for 243 exact inverses, 2,187 two-anchor partners and the 24 candidate-row omissions, among the checks listed in the report. The Quarks guard returned `G5 unknown unit FUND-1` before its kernel step because its frozen contract has no entry for this side unit. [Build and kernel log](reports/FUND-1/build.log) · [Axiom output](reports/FUND-1/axioms.txt) · [Numerical checks](reports/FUND-1/numeric.json) · [Guard output](reports/FUND-1/guard.json)

**Integration and review (FUND-1).** In the receiving project, `MinimumScale` was rebuilt, the axiom printouts were rerun, the kernel checker replayed all nine modules, and the numerical checks were rerun (identical results). One independent Claude review under the Iron Man protocol and the author's audit text returned PASS WITH EDITS, with no blocking finding; its edits were applied in one round. The round added four theorems (`no_reachable_underived_infinite_chain`, `distinguishing_input_is_observation`, `ledger_cannot_force_speed`, `ledger_cannot_force_constant`). After it, the 73 theorem axiom reports use only `propext`, `Classical.choice` and `Quot.sound`, and the dependency reader finds 407 declarations, all inside that set. [Review](reports/FUND-1/review.json) · [Disposition](reports/FUND-1/review_disposition.json)
