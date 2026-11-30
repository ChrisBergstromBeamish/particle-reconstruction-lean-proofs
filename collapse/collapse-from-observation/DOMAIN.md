# The domain of the whole-unit test

**HINT · the author, 30 November 2026, msg_865.** Asked whether the test applies to the whole wave or to each mode separately, he wrote

> The science can tell us, but we need a standing wave in all internal dimensions, and it can't interfere with itself in the past and future. There's a (very unlikely) chance that a pattern in a single dimension or space (a subset of the full standing wave) can exist if and only iff it's part of a larger standing wave (frequency components cancel in that one wave but are carried by other internal spaces), but it doubt it. But, we need to allow for this idea.

**HINT · the author, 30 November 2026, msg_855.**

> If it's not a proper stanging wave, then you have constructive and destructive interference. The wave function can't exist. Is this the question you were asking?

For the proton preparation, **HINT · msg_112, 16 November 2026, OPL-0108.** The author quoted the session's sentence and called it an important point, then wrote his own:

> This is an important point... Only afterwards do we look at it and ask whether it looks like three smaller patterns inside
>
> I don't think it has the three patterns, just what is observed. That said, you might see the patterns if you take the fourier transform (or the equivalent for the internal space).  The stability comes from the small amount of admissable possibilities that are passed from granularity to collapse.

The observer prepares one whole at one place. Each transform acts on its own internal wave. For the Collapse calculation, **HINT · msg_714, 28 November 2026, OPL-0006**, “Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension”. The message and register IDs are passage locators. No separate ruling ID was supplied. [Unit brief](../../reports/quarks/RUN_DOMAIN-1.md)

The distinction is measurable in the calculations. At its first positive time-repeat step, the up flavour wave has two fractional modal actions and returns in one whole unit. For one unit split between photon-tagged parts, giving each occupied part its own repeat leaves exactly one occupied part. Giving the correlated wave one repeat preserves even the split $(3/4,1/4)$. A detector that counts a whole unit at one place places a further condition on what the detector receives.

## 1. What makes the repeat

**PROVED** as predicates and equivalences. Let $u_a$ be the multiplier of one repeat of the whole wave of space $a$. The seven entries are electric, colour, flavour, spin, inertia, gravitational coupling and charge coupling. Let $U$ be the multiplier of the complete joint repeat.

| Reading of msg_865 | Lean predicate | Condition |
|---|---|---|
| D-SPACE, main HINT | `DSpace u` | $u_a=1$ for each of the seven spaces |
| D-JOINT, allowed HINT | `DJoint U` | $U=1$ for the whole particle |

TRIP-1 sums the open routes with successive amplitudes $A_0u^n$. For $A_0\ne0$ and $|u|=1$, their average has a nonzero limit exactly when $u=1$. Traversing the repeat backwards gives the inverse multiplier. Both averages survive exactly when the forward multiplier is one. Reading msg_865's “in the past and future” as the forward and the reversed repeat is the session's reading, carried by TRIP-PHASE's reversal clause (UNTRACED). The author's msg_864 (HINT) points to the same self-interference for the earlier minimum positive action: “this twas derived from the wave function interferring with itself in thre past and future”. With $u_a=\exp(2\pi iJ_a/s_a)$ and $s_a>0$, D-SPACE therefore tests $J_a\in s_a\mathbb Z$ once per space. A supplied joint multiplier of the same form has the same lattice test on its own cycle. Each space retains its own unit. Physical trip survival is **PROVED ON** the opened-route sum (PAP1-1, IMPORT, motivated by ANCHOR-EXT, OBSERVED) and ROUTE-TURN, TRIP-PHASE and EXIST-READING (UNTRACED). The choice of which wave owns a repeat is the point at issue. Lean gives `both_repeats_iff`, `dSpace_iff_trip_waves`, `dJoint_iff_trip_wave`, `dSpace_iff_lattices` and `dJoint_iff_lattice`. [DomainReadings.lean](CollapseFromObservation/DomainReadings.lean) · [TRIP-1, Parts A and B](WHOLE_TURN.md)

## 2. The flavour wave on its time repeat

**PROVED ON D-SPACE** (the HINT's main reading) **and FLAVOUR-TIME** (UNTRACED) for the QS-05 fixed-end flavour wave on FLAVOUR-FORM, QS-05's P1–P3 (UNTRACED), with UP-N1 (UNTRACED) for the up example; physical survival adds Part 1's trip premises. On a finite set of positive indices, $\omega_n=n\omega_1$ and $T_F=2\pi/\omega_1$. The free wave has the same value at $\tau-T_F,\tau,\tau+T_F$. In one such interval mode $n$ traverses its orbit $n$ times. The integrated wave energy equals the sum of the modal energies $E_n=\omega_n J_n$. Hence the one reading compared with $s_F>0$ is

$$
\frac{E_F}{\omega_1}=\sum_{n\in S} nJ_n\ \in s_F\mathbb Z .
$$

The whole wave passes while the single-mode tests on their own periods fail exactly when this weighted sum is on the lattice and at least one $J_n$ is off it. The converse class is empty. If $J_n=z_ns_F$ for every occupied mode, then $\sum nJ_n=(\sum nz_n)s_F$. Testing every contribution $nJ_n$ over the *shared* period also implies the whole test by addition. These statements concern the selected period $T_F$, including preparations with shorter repeats. Lean gives `flavour_repeats`, `flavour_wave_lattice`, `modes_imply_weighted_turn` and `flavour_domain_difference`.

| Up preparation on indices 1 and 2 | Compared action | Values of $Q_F\ge0$ that pass |
|---|---|---|
| Whole time repeat | $2Q_F/3+2(Q_F/3)=4Q_F/3$ | $Q_F=3m s_F/4$, $m\ge0$ an integer |
| Each mode on its own period | $2Q_F/3,\ Q_F/3$ | $Q_F=3z s_F$, every fourth whole-wave step |
| Each mode over the shared period | $2Q_F/3,\ 2Q_F/3$ | $Q_F=3z s_F/2$, every second whole-wave step |
| Whole common-phase rotation, QS-05's other cycle | $Q_F$ | $Q_F=z s_F$ |

At $Q_F=3s_F/4$ the orbit actions are $s_F/2,s_F/4$. They contribute $s_F/2$ each to the time repeat and the wave passes. At $Q_F=s_F$ the common-phase rotation passes and the time repeat reads $4s_F/3$. The up shares and time-repeat lattice come from the energy of the actual two-mode wave for every pair of phases and every clock reading. The use of the up label inherits QS-05's UP-N1. No numerical calibration of $s_F$ enters. Lean gives `up_flavour_time`, `up_modal_lattice`, `up_modes_at_step`, `up_shared_period_modes` and `up_first_step`. [DomainWaves.lean](CollapseFromObservation/DomainWaves.lean) · [QS-05](../../quarks/Quarks/Up/Flavour.lean) · [QS-05 gaps D1–D2](../../quarks/reports/QS-05/gaps.json)

## 3. The proton's electric thirds

**PROVED ON D-SPACE** (the HINT's main reading), **TURN-Q and ELECTRIC-FORM**, QS-03's P1–P6 (UNTRACED), for the QS-03 preparation, in its electric unit $s_Q=1$; physical survival adds Part 1's trip premises. At every clock reading the three oriented circles give $J_1=2/3,\ J_2=2/3,\ J_3=-1/3$. On the electric value-plane turn the whole wave has signed circulation $J_Q=1$, so its return is $+1$. All three signed modal values are off the integer lattice. All three occur together in this passing electric wave. This establishes the electric coordinate of the proton's test. On the same premises, an electric wave whose whole circulation is $2/3$ or $-1/3$ fails its own test (`proton_modal_thirds_fail` with `dSpace_single_iff`): a third passes only as a mode of a passing whole wave. The author's msg_112, quoted above, is the HINT that points to this reading of the thirds. Lean embeds the coordinate with six unit spectator returns and reuses `Quarks.Up.Electric.Closed.thirds_proton_closed` in `proton_electric_dSpace`. The separate modal result is `proton_modal_thirds_fail`. [DomainWaves.lean](CollapseFromObservation/DomainWaves.lean) · [QS-03](../../quarks/Quarks/Up/Electric.lean) · [QS-03 gaps D1–D2](../../quarks/reports/QS-03/gaps.json)

## 4. What D-JOINT adds, including the colour sign

**PROVED ON PRODUCT-RETURN** (UNTRACED) for the classification; the worked colour example adds COLOUR-CIRCUIT and CC-P01 for colour and TURN-Q and ELECTRIC-FORM for the electric half turn (UNTRACED). Suppose the identified joint traversal has $U=\prod_a u_a$. Every D-SPACE pass then passes D-JOINT. Exactly the extra waves satisfy

$$
\prod_a u_a=1,\qquad \exists a\quad u_a\ne1.
$$

Writing $u_a=e^{2\pi i x_a}$, the equivalent condition is $\sum_a x_a\in\mathbb Z$ with some $x_a\notin\mathbb Z$. The $x_a$ count dimensionless turns. This calculation combines neither actions nor energies of different spaces. Lean gives `dSpace_imp_dJoint`, `product_joint_only_iff` and `phase_joint_only_iff`. [DomainReadings.lean](CollapseFromObservation/DomainReadings.lean)

For the electric half-unit, $u_Q=e^{\pi i}=-1$. On the single marked colour circuit, QS-04 gives $u_C=e^{2\pi im}=-1$ exactly at $m=b+1/2$, $b\in\mathbb Z$. Set the other five returns to one. Then $U=-u_C$. Exactly those half-integer colour lines restore the joint return to $+1$, while both local returns fail. For $m=1/2$ the actual tuple is $(-1,-1,1,1,1,1,1)$. Each negative return alternates on successive trips and has mean zero in the limit. Their joint return stays in step on every trip.

The colour exponent labels a line. Using this circuit's boundary sign as its entire contribution to the selected joint repeat is COLOUR-CIRCUIT (UNTRACED), a physical identification. QS-04 proves the sign on a *spatial* circuit. The common temporal traversal and its physical product return still require a derivation. The sign here is used once. TRIP-1's separate candidate $\sigma e^{iA/s_C}$ would also require the dynamical action phase on its chosen cycle. Lean gives `colour_line_sign`, `electric_colour_joint_only` and `two_negative_returns`; the last two take PRODUCT-RETURN as the hypothesis `hp`. [DomainWaves.lean](CollapseFromObservation/DomainWaves.lean) · [QS-04](../../quarks/Quarks/Up/Colour.lean) · [TRIP-1, Part C](WHOLE_TURN.md)

## 5. The Collapse with the photon

**HINT · msg_714.** “Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension”. The common-time complete configuration has a component map on each participating space and shared supported outcomes. The following calculation tests endpoints in that setup. It uses the agreed 28 November copies of `work/I-03.md` and `work/OP-02.md` bound in the plan. [Event input bindings](../../reports/quarks/QS-01_plan.md)

The two I-03 claims, at full strength, as the plan's event-input binding gives them:

- **I03-TIME.** The complete CE point-apparatus update is conditionally constructed on COL-P08–P16, C-LIFT, C-DOMAIN and the CE preparation. What I-03 derives, at full strength: no jump that changes an energy or momentum reading occurs alone; on every closed account it is paired at its own $T$ with compensating jumps of opposite total, wherever these are, unless a continuous exchange carries it. So a changing part of the correlated configuration with no other store at its own place and no continuous exchange changes at the same $T$ as a compensating store elsewhere. The necessity of one $T_*$ for the entire correlated configuration is stopped at [equation (T) admits balanced intermediate physical-store readings and assigns no time to changes invisible to those readings]. The stop rests on (T), from RP’s laws (**IMPORT**), and on CE’s stores and branch update (C-APP, C-END, **UNTRACED**); by rule 7 it decides nothing against the author’s setup.
- **I03-SPACE.** Separately typed maps with one permitted correlated outcome are conditionally constructed on GEO-E06, LT-P04–P09, FC57 and COL-P17 on their CE/DY domains, with the further initiating premises where used. Equation (S) fixes an equal-total locus. The sector-initiated support and component maps require further construction. Necessity from conservation is stopped at [equation (S) fixes a set of equal-total endpoints and does not supply the sector-initiated support or any component event map]; by rule 7 the stop decides nothing against the author’s setup.

OP-02 E2/P2 carries the complete CE energy and momentum accounts on their event and apparatus premises. The action total $\sum_\ell Q_\ell=s$ in this calculation is the separate Q-KEPT hypothesis. For the observed fibre and its photon tags, COLLAPSE-1 supplies $\Psi(i,r)=\sum_\ell b_\ell(i)\phi_\ell(r)$. The assumptions are orthogonal parts, normalized orthogonal tags and their retention at the endpoint. With those tags the observed fibre's data are $M=\sum_\ell b_\ell b_\ell^\dagger$. [COLLAPSE-1](README.md) · [Joint.lean](CollapseFromObservation/Joint.lean)

**D-SPACE · PROVED ON PART-OWNS-TRIP** (UNTRACED), with the photon setup's JOINT, TAGS, TAG-KEPT, PARTS, Q-KEPT and GT-TURN (UNTRACED) and the I-03 inputs above. For each occupied $b_\ell$, the domain supplies that very wave as a tested whole on the observed space, with return $e^{2\pi iQ_\ell/s}$. Applying D-SPACE to its return profile gives a whole turn in that coordinate. Enumerate the nonzero parts. They are mutually orthogonal, they sum in outer products to $M$, and each survives its own trips. These are the witnesses for ORTH-TRIPS. TRIP-1 then gives

$$
\text{ORTH-TRIPS}\ \Longleftrightarrow\ \text{FibreDataOrth}\ \Longleftrightarrow\ \text{WHOLES-ARE-PARTS}\ \Longrightarrow\ \text{FIBRE-DATA}.
$$

For $s>0$ and a total of one unit, exactly one part carries $s$. The rest are zero. Conversely, every one-bin placement passes the tagged-part test. For the canonical $k$ separated tags the **cardinality of the passing action vectors is exactly $k$**, including zero for $k=0$. This is a support count. Counting it needs no odds or event-occurrence law.

The exact content of this branch: for orthonormal tags and orthogonal parts, ORTH-TRIPS splits exactly into two pieces, which waves own their trips (PART-OWNS-TRIP) and the test those waves meet (D-SPACE). Some tested domain with both exists exactly when ORTH-TRIPS holds (`partOwns_dSpace_iff_taggedPass`, `partOwns_dSpace_iff_orthTrips`). D-SPACE supplies the whole units. TRIP-1's open question TRIP-DOMAIN is therefore carried here as the one named premise PART-OWNS-TRIP: which photon-separated waves own their trips is not yet understood (Appendix D, ownership row). Lean gives `tagged_pass_of_dSpace`, `orthTrips_of_tagged_pass`, `dSpace_collapse_chain`, `dSpace_one_unit`, `tagged_pass_iff_orthTrips`, `partOwns_dSpace_iff_taggedPass`, `partOwns_dSpace_iff_orthTrips`, `tagged_placements_iff` and `tagged_placement_count`. [DomainCollapse.lean](CollapseFromObservation/DomainCollapse.lean) · [TRIP-1's equivalences](CollapseFromObservation/TripsFibreData.lean)

**D-JOINT · PROVED ON PHOTON-JOINT-RETURN** (UNTRACED), with the same photon setup. In the photon experiment, the further identification is $U=e^{2\pi i Q_{\rm joint}/s}$ on the observed fibre with its photon. For orthonormal tags, $Q_{\rm joint}=\sum Q_\ell$. Every nonnegative split of one unit therefore passes. At CE's exact actions $(3/4,1/4)$ the joint wave passes while ORTH-TRIPS, WHOLES-ARE-PARTS and FIBRE-DATA all fail. `ce_joint_split` names this particular wave and its two actions. `dJoint_photon_iff` and `dJoint_all_shares` give the general result. A photon tag labels a correlated outcome. PRODUCT-RETURN for seven internal cycles provides no identification of a particle–photon trip by itself. msg_865 names the other internal spaces of the particle as the carriers (“frequency components cancel in that one wave but are carried by other internal spaces”); the photon is not one of them. Applying the allowed reading to the particle–photon whole is the further identification PHOTON-JOINT-RETURN (UNTRACED), which the task asked to test. [DomainCollapse.lean](CollapseFromObservation/DomainCollapse.lean) · [Bridge.lean](CollapseFromObservation/Bridge.lean)

## 6. One whole detection at one place

**HINT · msg_856, 30 November 2026.**

> It's not a requirement to be able to read one internal space directly all the time. Check my logic, but we can only observe things by bouncing particles off them, and look at how the particle changed. So, our observations are limited by the particles that we can bounce off internal waves. Particles are standing waves in all the internal spaces, and I don't think we've often be able to observe just one interal wave or space.

The event setup is msg_714 above. The comparison is at finite detector resolution in the single-particle preparation.

* **OBSERVED · AP1 A08.** The extract: “an electron microscope equipped with an electron biprism and a position-sensitive electron-counting system. ... This article reports an experiment that successfully recorded the actual buildup process of the interference pattern with a series of incoming single electrons in the form of a movie.” Reading the counting system's output as one localized count per electron is the row's reading (UNTRACED). The supplied extract is the primary abstract. Its result is qualitative and supplies no numerical uncertainty or underlying bin counts. [Tonomura et al., 1989](https://doi.org/10.1119/1.16104)
* **OBSERVED · AP1 A09.** The extract: “The first experiment shows a strong anticorrelation between the triggered detections on both sides of a beam splitter. ... The same source and detection scheme were used in a second experiment, where we have observed interferences”. The supplied abstract gives no numerical coincidence bound or visibility for this calculation. The observation constrains coincidence behaviour at that apparatus. [Grangier et al., 1986](https://doi.org/10.1209/0295-5075/1/4/004)

The theorems below use the idealized form of these constraints: exactly one registered place per single-particle preparation. A08 and A09 support it qualitatively, A09 as a strong, not a strict, anticorrelation.

LOCAL-UNIT-READOUT identifies each resolved place with a terminal recipient and says that bin $i$ registers exactly when its received action $q_i=s$. This **UNTRACED** premise contains no single-click clause. For $s>0,\ q_i\ge0,\ \sum q_i=s$, one registered bin is **equivalent** to $q=s\,\mathbf e_j$ for some $j$. Indeed one full bin exhausts the total, so nonnegativity sets every other entry to zero. The same condition is equivalent to every terminal $q_i$ being on the local lattice. Lean gives `one_click_iff_placement` and `terminal_units_iff_one_click`.

| Reading | Resolved-bin prediction on LOCAL-UNIT-READOUT |
|---|---|
DIRECT-DELIVERY (**UNTRACED**) says that each incoming part reaches its bin unchanged, so the bin's terminal action is the part's own action. It is the identity transfer $q=p$, and it meets DETECTOR-TRANSFER's integrality at an incoming one-unit vector exactly when that vector is already a one-place vector (`identity_transfer_iff_placement`).

| Reading | Resolved-bin prediction on LOCAL-UNIT-READOUT |
|---|---|
| D-SPACE with tagged parts owning their trips and the parts as recipients | **PROVED ON** the Part 5 premises, PART-OWNS-TRIP and DIRECT-DELIVERY. Every supported one-unit endpoint has exactly one registered place (`dSpace_one_click`). |
| D-SPACE with no photon-separated part a tested whole | **PROVED ON** DIRECT-DELIVERY. D-SPACE holds on every tested profile, PART-OWNS-TRIP fails, and CE's split on the direct readout has no single registered place (`dSpace_without_ownership_no_click`). |
| D-JOINT with the unchanged CE split delivered to those bins | **PROVED ON** PHOTON-JOINT-RETURN and DIRECT-DELIVERY. The whole passes and there are zero full-unit bins (`ce_direct_readout`). |
| D-JOINT with an interaction between the incoming split and the terminal recipients | **PROVED ON DETECTOR-TRANSFER** and the readout. Each supported transfer keeps the unit and leaves integral terminal actions. Exactly one bin registers. A concrete relation allows either occupied CE bin to receive the unit. Thus D-JOINT meets the constraint while its incoming split survives (`dJoint_transfer_one_click`, `supported_transfer_example`). |

Neither reading alone implies the localized-count constraint. Each meets it through one further premise: PART-OWNS-TRIP with DIRECT-DELIVERY for D-SPACE, DETECTOR-TRANSFER for D-JOINT. On LOCAL-UNIT-READOUT, each of these premises, taken with its reading's test, is equivalent at the terminal recipients to whole terminal actions, which is the constraint itself (`terminal_units_iff_one_click`, `partOwns_dSpace_iff_taggedPass`, `identity_transfer_iff_placement`). Which object owns the trip at the photon interaction, and the transfer to the recipients, are not yet understood (Appendix D, ownership and readout rows). One-bin incoming vectors already pass D-JOINT. The source extracts give counts at a position-sensitive detector and accumulated fringes. They supply neither the terminal internal actions nor their relation to the incoming split. An independently resolved, tagged fractional part persisting as an incoming complete wave, with its measured transfer to the terminal recipients, would bear on the trip-ownership alternatives. Predicting the fringe histogram would also need odds for the different places. No odds or detector efficiency were inferred from these extracts. [DomainObservation.lean](CollapseFromObservation/DomainObservation.lean)

## Premise table

| ID and source | Label | What depends on it |
|---|---|---|
| D-SPACE, D-JOINT, msg_865. Self-interference, msg_855. Whole preparation, msg_112. Probe, msg_856. Collapse, msg_714. Minimum action from self-interference in the past and future, and the scale anchor, msg_864. | HINT | The quotations set the questions. The Lean predicates are the session's mathematical readings. msg_864 is a pointer for the local units, not yet used. |
| ANCHOR-EXT, AP1 OQ1–OQ4. Opened external routes exhibit interference. | OBSERVED | External motivation for TRIP-1, at the level of the supplied primary extracts. |
| PAP1-1, the sum of complex route amplitudes, AP1 law L1. | IMPORT | Physical interpretation of the route sum in Part 1 and its physical downstream applications. |
| ROUTE-TURN, TRIP-PHASE, EXIST-READING, TRIP-1 Part B. Every internal repeat is open, its multiplier is constant and lossless with action phase, and a nonzero limiting normalized amplitude signifies survival. | UNTRACED | Reading the proved whole-turn tests as physical survival throughout. |
| Fixed-end interval, quadratic action and boundary data (flavour P1–P3), UP-N1 for the named indices, FLAVOUR-TIME for the choice of repeat. | UNTRACED | Physical flavour application in Part 2. The positive unit remains explicit. |
| Electric Form P1–P6 at QS-03's status, TURN-Q on the specified oriented turn. | UNTRACED | Part 3's physical circulation on the prepared whole. |
| CC-P01 (marked loop), COLOUR-CIRCUIT (use its single-loop sign as the compared return), PRODUCT-RETURN (one common traversal with multiplicative return). | UNTRACED | Part 4's physical two-sign example. Only PRODUCT-RETURN enters the general classification for specified returns. |
| GT-TURN, GT spin A1–A3 and C-LIFT/C-DOMAIN. JOINT, TAGS, TAG-KEPT, PARTS and Q-KEPT from COLLAPSE-1. | UNTRACED | Physical photon setup in Parts 5–6. PARTS is derived for eigenchannels and tag orthogonality follows from disjoint normalized supports in that domain. |
| PART-OWNS-TRIP and PHOTON-JOINT-RETURN. | UNTRACED | Alternative identifications of the object tested at a correlated endpoint in Parts 5–6. |
| OPL-0005, OPL-0007 and the CE/DY event premises specified under I03-TIME and I03-SPACE. | UNTRACED | Common-time and separate-map implementations. Their source conservation comparisons start from RP energy and momentum (IMPORT). |
| AP1 A08 and A09, `PATH_OBSERVATIONS_ON_FILE_2026-11-13.md`, with `AP1_RESULT_FOR_CHRIS_v0.1.md`. | OBSERVED | Part 6's qualitative constraints. Neither fixes an internal action unit. |
| LOCAL-UNIT-READOUT, including bin registration; DIRECT-DELIVERY, each part reaching its bin unchanged (the identity transfer); DETECTOR-TRANSFER for the joint branch. | UNTRACED | Connecting model endpoints with detector counts. |
| Lattice and phase algebra, QS wave identities, tagged decomposition, cardinality and terminal equivalence. | DERIVED | The mathematical conclusions in Parts 1–6 on the named hypotheses. |

## Law list

| Law or physical identification | Label and disposition | Dependent result |
|---|---|---|
| Each space owns the test, or the complete joint wave owns it | HINT (msg_865). Which reading the physics selects is not yet understood; Appendix D, first row, names the derivation from the three objects and the comparison that would decide. Listed for the author's review (rule 7). | All conditional comparisons |
| Sum of external route amplitudes extended to internal trips, action per trip and survival reading | PAP1-1 IMPORT. ROUTE-TURN, TRIP-PHASE and EXIST-READING UNTRACED. Listed for the author's review. Not yet understood: the trip sum's derivation from the three objects for internal repeats. | Physical wave existence from a whole turn |
| Flavour P1–P3, UP-N1 and FLAVOUR-TIME. Electric P1–P6 and TURN-Q. CC-P01 and COLOUR-CIRCUIT. | UNTRACED as physical identifications. Listed for the author's review. Not yet understood: each cycle's derivation from its own wave and clock (Appendix D, second row). | The respective worked wave and cycle identifications |
| PRODUCT-RETURN | UNTRACED. Listed for the author's review. Not yet understood: the joint return on a timed common traversal (Appendix D, third row). | Which local failures cancel on an actual joint traversal |
| GT-TURN, C-LIFT/C-DOMAIN, JOINT, TAGS, TAG-KEPT, PARTS and Q-KEPT | UNTRACED on the general physical domain. Listed for the author's review. The stated support and spectral special cases have mathematical proofs. | Correlated wave and conserved one-unit endpoint |
| CE common-time event and DY component maps | UNTRACED at I-03's named conditional end states. Listed for the author's review. RP balances are IMPORT in I-03; by rule 7 I-03's stops decide nothing against the author's setup. | Interpretation of a supported endpoint at one common time |
| PART-OWNS-TRIP or PHOTON-JOINT-RETURN | UNTRACED. Listed for the author's review. Not yet understood: which waves own their trips at the photon interaction (Appendix D, fourth row). | ORTH-TRIPS and the placement count, or survival of every incoming split |
| LOCAL-UNIT-READOUT, DIRECT-DELIVERY and DETECTOR-TRANSFER | UNTRACED. Listed for the author's review. Not yet understood: the bin response and the transfer from incoming parts to recipients (Appendix D, fifth row). | Direct and transfer-mediated localized counts |
| Whole-turn equivalences, flavour lattice inclusion, product classification, orthogonal decomposition and count | DERIVED mathematics on the stated Forms and hypotheses. Criterion 1 for these implications. | Parts 1–6 as stated |
| Textbook measurement postulate and composite quantization prescriptions | IMPORT, comparison only. Criterion 2. | None |
| Comparison: DETECTOR-TRANSFER and the definite-outcome clause of the textbook measurement postulate | DETECTOR-TRANSFER states at the recipients what that clause states, one definite outcome, without its odds. The textbook clause is IMPORT, comparison only, and enters no proof. Here DETECTOR-TRANSFER is a named UNTRACED premise, not derived from the three objects. | None beyond DETECTOR-TRANSFER's own row |
| Comparison: PRODUCT-RETURN and the textbook composition of phase factors of independent parts | PRODUCT-RETURN has that form. The textbook composition is IMPORT, comparison only, and enters no proof. Here PRODUCT-RETURN is a named UNTRACED premise. | None beyond PRODUCT-RETURN's own row |

The proofs of the implications use no imported measurement or composition law. The import for a *physical sum of trip amplitudes* is PAP1-1. The RP imports above belong to I-03's conservation analysis. The proofs of the endpoint support in this unit use the explicit action total Q-KEPT.

The III-up physical identification retains the source's document-level SW-II-H/U-II handover, pending agreement. The present wave calculations use the individual Forms in their own units. No step invokes an RP gravity premise or a provisional Pilot closure. [Frozen claim conditions](../../quarks/reports/claims.json)

## Appendix C. Comparison premises

**Parts 1–4 touch no premise of general relativity.** Their tests are on the actions and dimensionless returns of internal cycles. For flavour, QS-05's `Lemma.clock_registration` shows every flavour action reading the same at every registration of the flavour clock, so Part 2's time-repeat reading $E_F/\omega_1$ does not rest on general relativity's premise of one proper time for every clock of a body (comparison only), which QS-05 names.

**Parts 5–6 sit against general relativity's premise that a change moves at the speed of light** (OPL-0658, comparison only: A4, A9, A10, and A19 at first order; the unfounded objection 2). The endpoints here are complete configurations at the common time of msg_714 (HINT), carried at I03-TIME's end state above. The common-time update stands in the place of that premise, and no equation here gives the update, the detector transfer or the readout a speed. The burden is on the premise. The deciding observations: the collapse document's, as COLLAPSE-1 gives it, on a prepared correlated configuration to compare the onsets of the local physical changes at separated participants on registered clocks, with instrument latencies removed ([README](README.md)); and I-03's for I03-TIME, “a branch-resolved measurement of the top or probe response, oscillator energy and pointer, with separate instrument latencies and clock conversions, could distinguish the stated simultaneous reset from a resolved balanced intermediate state. ... A finite time resolution bounds a lag on the tested preparation.” Conservation is not written here as requiring the common time: I-03 stops that necessity, and by rule 7 the stop decides nothing against the author's setup.

Neither a projection at detection nor a prescribed quantum composition law is an obligation derived here from conservation. The exact observation-side condition is the one-unit terminal equivalence in Part 6.

## Appendix D. Open Gaps and What Is Required to Close Each

| Exact gap and location | Why it matters | Current status | What would close it |
|---|---|---|---|
| Physical domain of the repeat, Parts 1–2 | Selects which configurations survive and which orbit supplies the flavour reading | Both HINT readings are carried. TRIP-1 gives survival on its internal route, phase and existence premises. | Derive the return of each tested preparation under past and future repeats and identify the surviving wave from the three objects. Compare differently classified preparations with a registered probe. |
| Physical cycles and units, Parts 2–4 | Sets the flavour spacing, the electric signed turn and the use of a colour sign on the same traversal | QS-05's time repeat and QS-03's signed turn give the stated results. QS-04's single-loop sign is exact on its marked loop. Each local unit $s_a$ is left free. The author's msg_864 (HINT) points to where the unit comes from: the minimum positive action from the wave's self-interference in the past and future, and an anchor for “what small is”, tied to Planck's constant; not yet used here. | Identify each repeat from its own wave and clock, register their periods for a proposed joint traversal, and independently fix the relevant local unit on tagged preparations, following msg_864's pointer. |
| Joint return, Part 4 | Determines whether two negative returns restore physical survival | PRODUCT-RETURN gives the complete classification | Obtain $U$ on the shared repeat independently of the seven $u_a$, then derive or test $U=\prod_a u_a$ on that domain. |
| Ownership at the photon interaction, Parts 5–6 | Distinguishes exactly $k$ placements from a continuum of incoming actions when $k\ge2$ | PART-OWNS-TRIP and PHOTON-JOINT-RETURN yield their conditional results. With D-SPACE, PART-OWNS-TRIP is equivalent to ORTH-TRIPS (TRIP-1's TRIP-DOMAIN, carried as one premise). | Derive the trip-bearing waves of a supported correlated state from the tagged component maps. Resolve the endpoint actions in the same event. |
| Readout and transfer, Part 6 | Connects terminal whole units to localized counts and distinguishes an internal split from its response | One-click equivalence and an explicit supported response relation. DIRECT-DELIVERY is the identity transfer. AP1 supplies qualitative counts. | Derive the supported relation $(p,q)$ between incident and recipient actions and establish the bin response independently. A resolved coincidence/transfer experiment needs calibrated gain, efficiency and uncertainties for both recipients. |

The open physical statements have Lean types in the uncertified target module. The build, axiom scan, guard result and numerical checks are available with the unit reports. [DomainTargets.lean](CollapseFromObservation/DomainTargets.lean) · [Receipt](../../quarks/reports/DOMAIN-1/receipt.json) · [Numerical results](../../quarks/reports/DOMAIN-1/numeric.json)

## Verification

The four certified modules contain 49 declared theorems and 14 definitions. The separate target module states six open propositions. `CollapseFromObservation` builds. Direct kernel replay passed for each of the five new modules. The axiom scan checks all 49 theorems and all 25 generated theorem helpers. Its complete axiom set is `propext`, `Classical.choice` and `Quot.sound`. No module contains `sorry`, `admit`, an `axiom` declaration or `native_decide`. [Build and replay](../../quarks/reports/DOMAIN-1/build.log) · [Axiom output](../../quarks/reports/DOMAIN-1/axioms.txt)

Eight numerical check groups pass. They include the flavour energy of QS-05's wave by midpoint quadrature in unit constants and by Simpson quadrature at non-unit constants, where both rules are exact to rounding for this trigonometric integrand and a negative control with a misplaced constant fails; the proton's circulations computed from QS-03's circles; the colour sign by the complex exponential; 16,384 seven-space phase profiles; and the one-unit placements for zero through eight bins. The frozen quark guard returned **G5, unknown unit DOMAIN-1**, before its kernel step; its contract has no policy for this side proof. One independent Claude review under the Iron Man protocol found no blocking point; its findings are addressed in one consolidated round of edits. [Numerical checks](../../quarks/reports/DOMAIN-1/numeric.json) · [Guard output](../../quarks/reports/DOMAIN-1/guard.json) · [Review](../../quarks/reports/DOMAIN-1/review.json) · [Disposition](../../quarks/reports/DOMAIN-1/review_disposition.json)
