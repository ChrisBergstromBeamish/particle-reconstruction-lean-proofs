# Can the outgoing pion distinguish spin 3/2 from spin 1/2?

**HINT · 30 November 2026 · msg_870.** “Can you discuss this one with me? Let's solve it together”

**HINT · 28 November 2026 · msg_714, the author's setup for collapse.**

> A record isn't anything. It's just an observation that collapses the wave function"
> Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension

**HINT · 30 November 2026 · msg_871, on obtaining the angular measurements and on the direction of the pieces.**

> 1. yes
> 2. The collapse happens on either (a) every space, or (b) every dimension. So, if we have 26 dimensions, there would be 26 different collapses.
>
> Finally, remember that it happens in all times as well. This is how motion is carried to the next frame (t+1). When we collapse at t, we also collapse at t+1, t-1, etc. This allows collapse to know where to use as a center of mass for t+1. Otherwise, there's no way to encode motion in the geometry.  So, collapse is a massive event.
>
> I think we might need to include this other premsise (how collapse encoded velicity vectors) via collasing at all points in time. This also shapens the idea that the wave function cannot interfere with the past and future versions of itself.

These are message locators. No ruling ID was supplied. In III-19 a positive pion meets a proton at rest in the laboratory. Pavan measures the outgoing pion angle $\theta$ from the incident beam in the centre-of-momentum frame. The proposed intermediate $\Delta^{++}$ is one up-only whole.

**Verdict.** The calibrated angular measurements close the observation part of QS-06-D1. A turn of the winding-one cubic gives a middle-pair action share $(1+3\cos^2\theta)/4$. The doublet gives 1. The degree-five middle pair gives $(1-2\cos^2\theta+5\cos^4\theta)/4$. A degree-one reading has no $\cos^2\theta$ term on any registration diagonal in the axial characters. The measured $\cos^2\theta$ coefficient is positive in all 18 sets, by at least 30 point errors in each two-arm set. So the measured elastic yield is not the readout of degree-one amplitudes alone: **PROVED ON** A1, A2, M1, AXIAL-ENTRANCE, CENTRE-ANGLE, SPIN-MAP-ALL and the Pavan rows. At the peak $c/a=3.05\pm0.09$ (LH₂) and $2.95\pm0.12$ (CH₂), the pure degree-three value 3. Of the three pure sectors, degree three has the smallest discrepancy in every set. The linear coefficient $b$ differs from 0 by 11 and 8 point errors, so the pure degree-three reading is not the whole yield. The magnitude $\ell=3$ is **STOPPED AT** the physical relationship between the incoming waves, the spin sector of the intermediate whole and the joint distribution of the daughters' new centres, and at the contribution that interferes with the higher-degree amplitude (R1–R3). The data constrain that relationship on both readings of collapse. [QS-06-D1](../quarks/reports/QS-06/gaps.json) · [Pavan evidence and provenance](../quarks/evidence/III-delta/sources.md)

## 1. What a turn does to the wave

On A1 the internal point is $(z,w)\in\mathbb C^2$, $|z|^2+|w|^2=1$, with the round metric and unit Haar measure. A2 selects right winding $k=1$. A3 supplies the wave dynamics when interpreting the harmonics as free waves. For bidegree $(p,q)$, $\ell=p+q$ and $k=q-p$. The harmonic dimension at this winding is $(p+1)(q+1)-pq=\ell+1$. Under M1 a physical turn acts by $T_g\Phi(U)=\Phi(g^{-1}U)$. Thus $j=\ell/2$. Both $(0,1)$ and $(1,2)$ acquire a minus sign under $g=-1$. The sign is exact for both candidates. [Spin Form, equations (1)–(3)](https://github.com/ChrisBergstromBeamish/general-relativity/blob/HEAD/Internal-Spaces/Spin-from-Internal-Geometry/Patterns.md) · [QS-06 spin proof](../quarks/Quarks/Up/Spin.lean)

Write the linear basis as $\sqrt2\,\bar z,\sqrt2\,\bar w$. The four cubic polynomials below are in axial order.

$$
U=w\bar z^2,\qquad P=2w\bar z\bar w-z\bar z^2,\qquad
M=w\bar w^2-2z\bar z\bar w,\qquad V=-z\bar w^2 .
$$

$U$ is the source's highest harmonic $Y_{3,1}$ up to normalization. All four have one ordinary and two conjugate factors, hence the same right character $e^{-i\xi}$. They are harmonic. In $\Delta/4=\partial_z\partial_{\bar z}+\partial_w\partial_{\bar w}$ the two terms give $-2\bar z+2\bar z$ on $P$, and $-2\bar w+2\bar w$ on $M$. Each derivative pair annihilates $U$ and $V$. Under the axial substitution $(z,w)\mapsto(hz,\bar h w)$ with $h=e^{i\theta/2}$ their characters are $\bar h^3,\bar h,h,h^3$. The four distinct characters give orthogonality and exhaust the dimension. The inner two coincide with the two linear axial characters.

With $t=|z|^2$ the Haar radial measure is $dt$ on $[0,1]$. The squared norms of $P,M$ are $\int_0^1t(2-3t)^2dt=\int_0^1(1-t)(1-3t)^2dt=1/4$. Those of $U,V$ are $\int_0^1t^2(1-t)dt=1/12$ and its reflection. The normalized middle modes are consequently $2P,2M$. The normalized outer modes are $\sqrt{12}\,U,\sqrt{12}\,V$.

For a meridian turn let $u=\cos(\theta/2)$, $v=\sin(\theta/2)$. Substitute $(uz+vw,-vz+uw)$ in the wave. Define $d=u(u^2-2v^2)$ and $e=v(2u^2-v^2)$. Direct expansion gives

$$
\begin{aligned}
T_gP&=-3u^2v\,U+dP+eM+3uv^2\,V,\\
T_gM&=\phantom{-}3uv^2\,U-eP+dM+3u^2v\,V .
\end{aligned}
$$

The matrix taking the two incident middle coefficients to the two outgoing middle coefficients is $B_3=\left(\begin{smallmatrix}d&-e\\e&d\end{smallmatrix}\right)$. For the doublet, the same substitution gives $B_1=\left(\begin{smallmatrix}u&-v\\v&u\end{smallmatrix}\right)$. For **any complex incident pair** $\alpha$,

$$
\|B_1\alpha\|^2=\|\alpha\|^2,\qquad
\|B_3\alpha\|^2=(d^2+e^2)\|\alpha\|^2
=\frac{1+3x^2}{4}\|\alpha\|^2,\qquad x=u^2-v^2=\cos\theta .
$$

Indeed $d^2+e^2=u^6+v^6$, and the complementary share is $3u^2v^2$. Summing all four outgoing cubic components gives 1. Axial turns on either side of the meridian multiply the corresponding basis components by unit phases. The squared middle share therefore depends only on the polar angle. Lean checks the substitution, the middle radial integrals and the share algebra. The harmonicity, the orthogonality of the four characters and the reduction of the Haar integral to $dt$ are the hand calculations above. [Harmonics.lean](DeltaSpin/Harmonics.lean)

**Degree five.** The spin Form admits every odd degree at $k=1$. At bidegree $(2,3)$ the same construction gives six harmonics, one for each axial character $\bar h^5,\bar h^3,\bar h,h,h^3,h^5$. The middle pair carries the doublet's two characters:

$$
P_5=z^2\bar z^3-6zw\bar z^2\bar w+3w^2\bar z\bar w^2,\qquad
M_5=w^2\bar w^3-6zw\bar z\bar w^2+3z^2\bar z^2\bar w .
$$

With $t=|z|^2$ these are $\bar z(10t^2-12t+3)$ and $\bar w(10t^2-8t+1)$, each of Haar squared norm $1/6$. The same substitution gives the middle block $B_5=\left(\begin{smallmatrix}d_5&-e_5\\e_5&d_5\end{smallmatrix}\right)$, with $d_5=u(u^4-6u^2v^2+3v^4)$ and $e_5=v(3u^4-6u^2v^2+v^4)$, and

$$
\|B_5\alpha\|^2=\frac{1-2x^2+5x^4}{4}\|\alpha\|^2 .
$$

The four outer components carry the rest, and the six shares sum to 1. [Quintic.lean](DeltaSpin/Quintic.lean)

## 2. What a collapse would have to register

The agreed input is **`work/I-03.md`**, 28 November 2026, SHA-256 `3af32c82a3fabfbd2e627d3d6b971c0fb629a8dfd2b2590232c636605185e3f7`. Its two results have different domains.

| Claim | Demonstrated domain and end state from conservation |
|---|---|
| **I03-TIME** | In CE's complete point laboratory, one common $T_*$ is constructed on COL-P08–P16, GT C-LIFT, C-DOMAIN and the specified preparation. Equation (T) excludes a stagger leaving an uncompensated transfer. Balanced intermediate states and changes invisible to the balances leave universal timing **STOPPED AT** their admissible evolution. |
| **I03-SPACE** | In DY's participating spaces and the CE/FX examples, typed component maps and common supported outcomes are constructed on GEO-E06, LT-P04–P09, FC57, COL-P14 and COL-P17, with the specified dynamics of each example. Equation (S) restricts endpoints to equal totals. Universal necessity is **STOPPED AT** the support and the component maps on that set. |

Use a shared outcome $\lambda$ at the common event, and write the action on component $i$ at history time $T$ as $F_{i,\lambda}(T)$. On reading (a), $i$ ranges over spaces. On reading (b), it ranges over individual dimensions in each space. Each reading can have its own maps and its own joint support. A shared $\lambda$ permits correlations. The event updates the time-indexed configuration, including $T-1,T,T+1$ as in msg_871. The label of the common event requires no additional physical clock.

For the pion at two successive times define $\Delta X_\pi=X_\pi(T+1)-X_\pi(T)$. For a nonzero step, $\hat n_\pi=\Delta X_\pi/\|\Delta X_\pi\|$ and $x=\hat b\cdot\hat n_\pi$, where $\hat b$ is the incident beam direction. The velocity over a frame of duration $\Delta T>0$ is $\Delta X_\pi/\Delta T$. Thus an all-times choice of centres carries an actual direction and velocity. In the elastic centre-of-momentum account, $p^*\hat n_\pi$ and $-p^*\hat n_\pi$ sum to zero for **every** $\hat n_\pi$. Rotating both at fixed magnitude also preserves the two elastic energies in III-19. The MS displacement test concerns each participating pattern on its own space.

For a bin $B$, integrate over the histories whose outgoing pion enters that bin.

$$
\sigma_{\ell,E}(B)=\int {\bf1}_B\!\left(\hat b\cdot
      \frac{\Delta X_\pi(\lambda)}{\|\Delta X_\pi(\lambda)\|}\right)
      d\mu_{\ell,E}(\lambda\mid\text{incoming waves, preparation}) .
$$

**Why the odds remain undetermined.** Take the same directions $(\sqrt{1-x^2}\cos\phi,\sqrt{1-x^2}\sin\phi,x)$, the same paired momenta, and the same typed component histories under either reading. Give each centre its incident step up to the encounter and its outgoing step thereafter. By construction, each difference $X(T+1)-X(T)$ recovers the step on its side, including the first outgoing step. Two possible mathematical weightings on this domain, uniform in azimuth, have densities $1/2$ and $(1+3x^2)/4$ with respect to $dx$. Both integrate to 1. The bin $|x|\le1/2$ has share $1/2$ under the first and $5/16$ under the second. The timing, component indexing and kinematic specifications, as written, carry no measure on the directions: the same histories serve both weightings. Realizing either weighting in the encounter requires the wave dynamics to supply its support and measure (R2). [Histories.lean](DeltaSpin/Histories.lean)

| Physical relationship tested | What would give the angular formula |
|---|---|
| **Entrance** · UNTRACED | Formation prepares a single $k=1$ sector from the scalar pion and the proton doublet. If the formation map intertwines axial turns and the incoming channel carries only the two doublet characters, its image lies in the middle pair. A nonzero outer coefficient would have to carry two different characters for every axial turn. An unpolarized doublet has density $I_2/2$ in any rotated basis. The beam still singles out an axis in the formation process. The resulting parent preparation needs the physical formation map. |
| **Centre readout** · UNTRACED | The inclusive daughters at direction $\hat n$ register the squared norm of the **two middle components about that direction**, at equal response for both components, with a common angular conversion per $d\Omega$. This identifies a turn of the daughter direction with the rotated projection under M1. I-sp V1/V2 give quadratic port volumes and their sampling in a constructed analyser. Extending that registration to the two outgoing centres is the missing physical step. |
| **Single component** · UNTRACED | An isolated amplitude accounts for the entire elastic sample at a fixed energy. On this additional premise the two candidates give $K_1$ and $K_3(1+3x^2)$ in mb/sr, and degree five gives $K_5(1-2x^2+5x^4)$. The factor $1/4$ is absorbed in $K_3$ and $K_5$. |
| **Coherent components** · UNTRACED | Two amplitudes on the same entrance and exit channels, with angle-independent relative complex coefficients, add before the outgoing readings. The unpolarized cross section is the equal incoherent mean of the two incident column norms. This gives the separate comparison below. The amplitudes are identified channel by channel as $\bar z\leftrightarrow P$ and $\bar w\leftrightarrow M$ in the bases of section 1, so the infinitesimal meridian turn acts with the same sign on both middle pairs (**CHANNEL-ID**, UNTRACED). The axial intertwining of the entrance does not fix this: it allows any relative factor between the two components in each sector. |

For example, collecting all cubic components would give a constant reading on the same incident middle pair. A uniform ensemble on the entire cubic space would likewise give $\mathrm{tr}(\Pi_2 I_4/4)=1/2$ at every angle for a rank-two readout. The choice between these physical registrations has a measurable consequence. [Source premise register](reports/laws.json)

The $\cos^2\theta$ test of section 4 uses less than the table. **AXIAL-ENTRANCE** is the intertwining part of the entrance, with unpolarized incidence $I_2/2$: formation commutes with turns about the beam. **CENTRE-ANGLE** identifies the internal turn angle with the pion angle in the centre-of-momentum frame, and takes the readout at that direction to be diagonal in the axial characters, with any weights. **SPIN-MAP-ALL** takes the angular dependence of the whole elastic yield to be the readout of $k=1$ spin amplitudes, in any number of sectors, coherent or not. All three are UNTRACED. The test needs none of the equal-response middle-pair readout, SINGLE, COHERENCE or CHANNEL-ID.

## 3. What interference contributes on the common-channel comparison

Let $s,p$ denote the **linear and cubic wave amplitudes**, respectively, absorbing the common conversion to mb/sr. These letters label the internal harmonics here. The two columns of $sB_1+pB_3$ have equal squared norms. The mean is therefore

$$
\begin{aligned}
F(x)&=|su+pd|^2+|sv+pe|^2\\
    &=|s|^2+2\,\mathrm{Re}(\bar s p)x+|p|^2(1+3x^2)/4
      =a+bx+cx^2 .
\end{aligned}
$$

The interference term follows directly from $ud+ve=u^4-v^4=x$. The common axial characters of the two central pairs give identical entrance and exit phase factors for both matrices under a change of azimuth. Three real combinations survive in the angular distribution.

$$
|p|^2=4c/3,\qquad |s|^2=a-c/3,\qquad \mathrm{Re}(\bar s p)=b/2 .
$$

For $c>0$ the exact realizability condition is $a-c/3-3b^2/(16c)\ge0$. Choose $p=\sqrt{4c/3}$ real, $\mathrm{Re}\,s=b/(2p)$, and $\mathrm{Im}\,s=\pm\sqrt{a-c/3-3b^2/(16c)}$. The common phase is free. At $c=0$ one needs $b=0$ and $a\ge0$. A positive quadratic coefficient cannot come from degree-one amplitudes alone on any registration diagonal in the axial characters (section 4). By itself it does not say which contribution carries the higher degree: a formation through the whole, or another contribution with such a response (R3). [Response.lean](DeltaSpin/Response.lean)

**The channel identification.** The form above rests on CHANNEL-ID. On it, $16c^2+9b^2\le48ac$, so $c\le3a$ and $c/a\le3/(1+9b^2/16c^2)$. With the reflected identification for the degree-one amplitude, $s\,\mathrm{diag}(1,-1)B_1\mathrm{diag}(1,-1)+pB_3$, the same calculation gives

$$
|s|^2+\mathrm{Re}(\bar s p)(3x^2-1)+|p|^2(1+3x^2)/4 ,
$$

since $ud-ve=(3x^2-1)/2$. With general diagonal factors the reading also acquires an $x^3$ term, proportional to the imbalance of the degree-three factors. [scalar_coherent_ratio, reflected_quadratic](DeltaSpin/Response.lean)

**Degree one on any diagonal registration.** On every registration diagonal in the axial characters, a degree-one reading has no $x^2$ term. Every entry of $B_1$ is $u$ or $\pm v$. For any entrance and exit weights and any number of coherent degree-one couplings, the reading is $D\,u^2+O\,v^2=(D+O)/2+(D-O)x/2$. [degree_one_no_square](DeltaSpin/Response.lean)

## 4. What the primary measurements fix

**OBSERVED.** Pavan et al., TRIUMF M11, Tables III–IX, measured $\pi^+p$ elastic differential cross sections. The 193.15 ± 0.7 MeV setting has six two-arm coincidence angles for each target. The angular position uncertainty is ±0.1° in the centre-of-momentum frame. The published angle-dependent errors include counting and background statistics, solid-angle simulation statistics, hadronic losses and distance uncertainty. The peak normalization uncertainty is a common 2.5% per set. CH₂ exceeds LH₂ by 3.29–6.36% at matched peak angles. The authors give the cause as unclear. The calculations retain the two normalizations. [Primary paper](https://doi.org/10.1103/PhysRevC.64.064611) · [Tables and apparatus](../quarks/evidence/III-delta/sources.md)

Pavan calibrated the beam momentum by pion–electron time of flight, and computed the energy loss to the target centre with Bethe–Bloch. The geometrical solid angle was $2.646\pm0.013$ msr. GEANT supplied the effective acceptance for the beam spot, scattering and decay, with hadronic losses corrected separately. The authors applied no radiative correction and report no Coulomb subtraction. Here the rows constrain the published differential shape at the tabulated effective angles. The energy uncertainty is common to each run. A conversion of it into per-angle cross-section errors would require the energy dependence at fixed angle. Bethe–Bloch and detector transport enter the reduction, so the unit uses these values for the published shape and its dimensional coefficients only. The secondary Bussey corrections and reconstruction, the Mukhin compilation and the SAID listing carry their source labels and have zero weight here.

Electrodynamic theory enters the reduction in two places. Bethe–Bloch energy loss sets the energy label (typically 2 MeV, taken as uncertain by 10% of the loss). GEANT's multiple Coulomb scattering and decay enter the effective solid angle at each angle; deliberately varied setups at 168.8 MeV agree at about the 1% level, which the point errors do not include. The pion–proton electric interaction is inside the measured yield; the two secondary Bussey versions differ by at most 1.0% near 194 MeV (comparison only). The centre-of-momentum angle comes from the laboratory angle through the special-relativistic two-body transformation (RP premise 2, see Appendix C). A worst-case independent 1% shift of each anchor row moves the peak $c/a$ by up to $\pm0.12$ and can make the LH₂ peak margin of section 3 positive. It leaves unchanged in sign the degree-one exclusion, the peak cubic miss and every margin above the peak ([review check](reports/review_work/review_check3.json)). The arm-set labels A and B are the transcribing agent's identification from the angle pattern. [Evidence edition and 12 checked hashes](../quarks/evidence/III-delta/MANIFEST.txt)

### Peak shapes and their residuals

The point nearest $90^\circ$ fixes the single scale, $K=y_r/f(x_r)$, in each pure shape. The other five points test it. At the peak this reference is $91.0^\circ$. The reference gives $(K_1,K_3)=(7.520,7.513)$ for LH₂, with point uncertainties $(0.090,0.090)$, and $(7.910,7.903)$ for CH₂, with $(0.130,0.130)$ mb/sr. Both scales also carry their target's 2.5% normalization. For the cubic scale the linearized angular bound is below 0.0015 mb/sr in each case.

| $\theta$ | LH₂ observed ± point | Flat | Cubic | CH₂ observed ± point | Flat | Cubic |
|---:|---:|---:|---:|---:|---:|---:|
| 74.8° | 10.03 ± 0.12 | 7.52 | 9.06 | 10.36 ± 0.14 | 7.91 | 9.53 |
| 91.0° | 7.52 ± 0.09 | 7.52 | 7.52 | 7.91 ± 0.13 | 7.91 | 7.91 |
| 110.9° | 9.29 ± 0.11 | 7.52 | 10.38 | 9.86 ± 0.15 | 7.91 | 10.92 |
| 129.0° | 14.82 ± 0.16 | 7.52 | 16.44 | 15.51 ± 0.22 | 7.91 | 17.29 |
| 145.7° | 20.43 ± 0.21 | 7.52 | 22.89 | 21.73 ± 0.28 | 7.91 | 24.08 |
| 161.3° | 25.04 ± 0.25 | 7.52 | 27.74 | 26.15 ± 0.33 | 7.91 | 29.17 |

![Measured cross sections with point errors, the constant and cubic projection shapes fixed at 91 degrees, and the three-row quadratic in each target](reports/peak.svg)

The cubic comparison at $161.3^\circ$ overshoots by $2.70\pm0.42$ mb/sr for LH₂ and $3.02\pm0.58$ for CH₂, propagating the reference and test point errors. Its residual has the opposite sign at $74.8^\circ$. For an answer independent of the reference, let $H=\max_i(y_i/f_i)$ and $L=\min_i(y_i/f_i)$. A common scale within fractional discrepancy $\epsilon$ in every measured bin requires $(1-\epsilon)H\le K\le(1+\epsilon)L$. Thus at least one bin needs $|y_i-Kf_i|/y_i\ge(H-L)/(H+L)$ for **every** $K$.

| Target | Flat, central values | Flat, allowing errors | Cubic, central values | Cubic, allowing errors |
|---|---:|---:|---:|---:|
| LH₂ | 53.81% | 53.02% | 10.73% | 9.44% |
| CH₂ | 53.55% | 52.51% | 9.60% | 8.15% |

The error columns use each $y_i\pm\sigma_i$ and the exact extrema of $f$ over $\theta_i\pm0.1^\circ$. A common normalization cancels. These are bounds on a signed differential remainder somewhere in the measured interval, conditional on the corresponding pure projection. Cross-section differences can include interference. Assigning a fraction of events to a non-resonant process needs that process's amplitude and its phase relative to the resonant one.

"Miss" here means **POINT-BOX** (UNTRACED convention): no single common scale puts every value inside its own one-sigma band, with the angle extrema. The strength of each miss is the least number $t$ of quoted point errors within which one common scale reaches every value. The degree-five shape $1-2x^2+5x^4$ is added from section 1.

| Target | Flat | Cubic | Degree five |
|---|---:|---:|---:|
| LH₂, point errors needed | 51.5 | 9.40 | 29.9 |
| CH₂, point errors needed | 39.7 | 7.21 | 23.1 |
| LH₂, fractional bound with errors | 53.02% | 9.44% | 31.83% |
| CH₂, fractional bound with errors | 52.51% | 8.15% | 31.24% |

### Three coefficients and three unused test angles per peak target

Within each set the first and last measured angles and the point nearest the midpoint in **cosine** fix $a,b,c$. This choice uses only the angles. At the peak these are $74.8^\circ,110.9^\circ,161.3^\circ$. For anchor cosines $x_i$ the Lagrange polynomials $L_i(x)=\prod_{j\ne i}(x-x_j)/(x_i-x_j)$ give $q(x)=\sum_i y_i L_i(x)$ exactly. This fixes the measured quadratic description even where a physical two-amplitude interpretation fails.

| Peak target | $a$ (mb/sr) | $b$ (mb/sr) | $c$ (mb/sr) |
|---|---:|---:|---:|
| LH₂ | 7.561 ± 0.098 | 3.374 ± 0.295 | 23.044 ± 0.489 |
| CH₂ | 7.952 ± 0.127 | 3.028 ± 0.375 | 23.479 ± 0.646 |

Errors in the table propagate the point uncertainties as independent within a set. For $V_i=(1,x_i,x_i^2)$ and $\beta=(a,b,c)^t$, the point covariance is $V^{-1}\mathrm{diag}(\sigma_i^2)V^{-t}$. The common normalization adds $0.025^2\beta\beta^t$. Its component uncertainties are $(0.189,0.084,0.576)$ and $(0.199,0.076,0.587)$ mb/sr. The worst-case first-order angular changes from $V\,d\beta=-\mathrm{diag}(q'(x_i))\,dx$ are $(0.029,0.088,0.125)$ and $(0.030,0.090,0.128)$ mb/sr. The source gives no joint angular-error covariance. The same three anchors correlate all the test predictions. [Covariances, residuals and plot data](reports/compare.json)

At the three unused angles $91.0^\circ,129.0^\circ,145.7^\circ$, measured minus quadratic is respectively $(0.01\pm0.13,\ 0.26\pm0.20,\ -0.07\pm0.28)$ mb/sr for LH₂ and $(0.00\pm0.18,\ 0.16\pm0.27,\ 0.26\pm0.37)$ for CH₂. The largest standardized discrepancy is 1.28 for LH₂ and 0.69 for CH₂. Each quoted residual error includes the propagated anchor errors and the unused point's error. At the peak, $b$ is positive in both targets.

### The $\cos^2\theta$ test

**DERIVED** on the turn map (section 3): every entry of $B_1$ is $u$ or $\pm v$. So on any registration diagonal in the axial characters, a degree-one reading is a combination of $(1+x)/2$ and $(1-x)/2$ and has no $x^2$ term. This holds for any entrance and exit weights and any number of coherent degree-one couplings [degree_one_no_square]. The pure degree-three middle-pair reading gives $b=0$ and $c/a=3$. The scalar coherent sum $sB_1+pB_3$ gives $c/a\le3/(1+9b^2/16c^2)$ [scalar_coherent_ratio].

**OBSERVED** (Pavan, with the reduction named above): at 193.15 MeV, $c/a=3.05\pm0.09$ (LH₂) and $2.95\pm0.12$ (CH₂). These are point errors with the full $a$–$c$ covariance (correlations $-0.53$ and $-0.61$); the first-order angle bound adds $\pm0.02$. A common normalization cancels exactly in the ratio. The values lie 0.5 and 0.4 errors from 3, and 33 and 25 errors from 0. In every one of the 18 sets $c$ is positive: by at least 30 point errors in each two-arm set, and by 6.7, 9.7 and 13.1 in the three single-arm sets.

**PROVED ON** A1, A2, M1, AXIAL-ENTRANCE, CENTRE-ANGLE, SPIN-MAP-ALL, PAVAN and PAVAN-REDUCTION: the measured elastic yield is not the readout of degree-one amplitudes alone. It contains an amplitude of degree three or higher, and at the peak its $c/a$ equals the pure degree-three value.

**What this does not single out.** Among the extensions the documents admit, $c/a$ near 3 is not unique to degree three. A relative channel factor (CHANNEL-ID) or a higher degree reaches $c/a=3$ and beyond. The pure degree-five reading misses every set by at least 15.5 point errors, and degree three has the smallest discrepancy of the three pure sectors in all 18 sets. **Not yet understood:** the contribution that gives $b=3.37\pm0.30$ (LH₂) at the peak and $c/a$ above 3 from 218.1 to 267.3 MeV, where the scalar coherent form fails (below), and whether the higher-degree amplitude is degree three alone (R1, R3). [Numerical output, `cos2_test`](reports/compare.json)

**Physical two-amplitude test** (on COHERENCE and CHANNEL-ID). At the central fixes the inferred $|s|^2$ is $-0.120\pm0.230$ for LH₂ and $0.126\pm0.310$ for CH₂. The corresponding $|p|^2$ is $30.725\pm0.652$ and $31.306\pm0.861$ mb/sr. The realizability margin in section 3 is $-0.213\pm0.238$ and $0.052\pm0.320$ mb/sr (point errors). CH₂'s central quadratic admits actual complex amplitudes and passes all six individual point bands.

The small LH₂ margin makes the angular uncertainty consequential. At the **exact tabulated angles**, $|s-p/20|^2=a-b/20-0.33c$ must be nonnegative. The unique interpolation weights of this functional on the $74.8^\circ,110.9^\circ,129.0^\circ$ rows are $(-0.280548,3.042864,-1.762317)$. Even its upper bound $\sum_i(w_i y_i+|w_i|\sigma_i)$ is $-0.01287$ mb/sr. With the **quoted angle ranges** an explicit feasible quadratic has $(a,b,c)=(7.606851,2.854708,22.258958)$ to six places. It lies on the edges of the $74.8^\circ$, $110.9^\circ$ and $129.0^\circ$ bands; compare.json holds the full-precision values that compare.py checks. Shift those three angles by $(-0.1,-0.1,+0.1)^\circ$ and take the corresponding $(-1,+1,-1)$ point-error endpoints. Keep the other angles at their printed values. The realizability margin is $+0.11855$ mb/sr, and all six values lie in their individual bands. This is an interval-existence calculation. The central coefficients reported above use the printed angles and readings. A joint confidence level would need the experimental error correlations. [Reproducible witnesses](reports/compare.py)

### Across the resonance

The same calculation uses all 18 Pavan target/arm sets separately. Both pure shapes, and the degree-five shape, have an empty common-scale interval in **each** set (POINT-BOX). The table follows the same two-arm LH₂ setting A at all seven energies. Coefficient errors here are point errors. The columns Flat and Cubic give the minimum fractional discrepancy in at least one bin after allowing the quoted point and angular ranges. The last two columns give $c/a$ and the scalar-form margin $a-c/3-3b^2/(16c)$ of section 3, with point errors through the full covariance.

| $T_\pi$ (MeV) | Points | $a$ | $b$ | $c$ | Norm. | Flat | Cubic | $c/a$ | Margin (mb/sr) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 141.15 | 6 | 6.74 ± 0.09 | −2.91 ± 0.25 | 15.46 ± 0.44 | 1.3% | 54.6% | 9.0% | 2.29 ± 0.09 | +1.48 ± 0.21 |
| 154.6 | 6 | 7.89 ± 0.12 | −1.87 ± 0.32 | 19.77 ± 0.59 | 1.4% | 54.6% | 3.9% | 2.51 ± 0.10 | +1.27 ± 0.28 |
| 168.8 | 6 | 8.45 ± 0.09 | −0.04 ± 0.27 | 22.74 ± 0.44 | 1.1% | 54.0% | 3.0% | 2.69 ± 0.07 | +0.87 ± 0.21 |
| 193.15 | 6 | 7.56 ± 0.10 | 3.37 ± 0.30 | 23.04 ± 0.49 | 2.5% | 53.0% | 9.4% | 3.05 ± 0.09 | −0.21 ± 0.24 |
| 218.1 | 6 | 5.78 ± 0.07 | 4.42 ± 0.23 | 18.71 ± 0.34 | 1.3% | 52.5% | 16.2% | 3.23 ± 0.08 | −0.65 ± 0.16 |
| 240.9 | 5 | 4.40 ± 0.06 | 4.81 ± 0.19 | 14.53 ± 0.28 | 1.3% | 51.2% | 23.7% | 3.31 ± 0.09 | −0.75 ± 0.14 |
| 267.3 | 6 | 3.19 ± 0.04 | 4.72 ± 0.14 | 10.85 ± 0.21 | 1.3% | 49.7% | 32.5% | 3.40 ± 0.09 | −0.81 ± 0.10 |

On the scalar coherent form of section 3 the margin must be nonnegative. It is positive in every set below the peak and within one point error of zero at the peak. It is negative in all seven sets from 218.1 to 267.3 MeV, by 3.8 to 10.8 point errors. A 1% acceptance shift of each anchor row, the level at which Pavan's varied setups agree, leaves it negative in all seven. The measured $c/a$ rises through 3 near the peak, while that form keeps $c/a\le3/(1+9b^2/16c^2)$. Add a second degree-one coupling in the reflected channel identification (section 3), with amplitude $s_-$ beside $s_+$. The reading becomes $a=|s_+|^2+|s_-|^2+|p|^2/4-\mathrm{Re}(\bar s_-p)$, $b=2\,\mathrm{Re}(\bar s_+s_-)+2\,\mathrm{Re}(\bar s_+p)$, $c=3|p|^2/4+3\,\mathrm{Re}(\bar s_-p)$, and every one of the 18 three-row descriptors is realized exactly ([explicit amplitudes](reports/review_work/review_check2.json)). Above the peak this requires $\mathrm{Re}(\bar s_-p)\ge(c/3-a)/2$, from 0.21 to 0.78 mb/sr. Which channel factors and which further amplitudes the encounter prepares is not yet understood (R1, R3).

Over all 18 sets, one common scale needs at least 19.8 point errors for the flat shape, 1.68 to 27.2 for the cubic shape (the smallest at 168.8 MeV, LH₂ B) and at least 15.5 for degree five. Degree three has the smallest of the three in every set.

The 240.9 MeV row at $130.3^\circ$ was deleted by the experimenters for a misaligned proton counter. The full calculation uses 107 measurements, 54 three-row inputs and 53 unused-angle checks. The largest quadratic test residual is 2.84 propagated point errors, on the 267.3 MeV LH₂ A set. Every plot row includes the target, through its enclosing set, the original CSV line, the angle, observed cross section, error, predicted curves and residuals. [Numerical output](reports/compare.json)

## Appendix C. Comparisons with other physics

Textbook angular-momentum addition, Clebsch–Gordan coefficients and conventional partial-wave formulas are **IMPORT**, comparison only. III-19 identifies the conventional $j=3/2$ template. The shape obtained here under the stated central projection follows by direct polynomial substitution. No GR premise enters the internal turn calculation, the harmonics or the interference algebra. The comparison angle is the pion angle in the centre-of-momentum frame, which Pavan obtains from the laboratory angle with the special-relativistic two-body transformation. III-19's kinematics use RP premise 2, local special relativity at one place (OP-G2), held by the author and used here as IMPORT. GR shares local Lorentz kinematics as a premise. The unit touches it only through the frame of the comparison angle, and CENTRE-ANGLE identifies the internal turn angle with that angle. The all-times update of msg_871, carried in section 2, stands against GR's premise that an event changes only its causal future: the centre histories carry the outgoing velocity with no propagation speed. The burden is on GR's premise: the second paper's premise 6 states the opposite of a change moving at the speed of light, with its mathematics in that paper's Section 3. These time-integrated angular data do not test that difference; a branch-resolved timing measurement (I-03) could. The event-horizon identification in GR has no variable or observable in this encounter.

## Appendix D. Open gaps and what is required to close each

| Gap and location | Why it matters | Current status | What would settle it |
|---|---|---|---|
| **R1 · Formation**, section 2, III-19 | A $\pi^+p$ tag specifies an entrance channel. Its parent coefficients determine which turn response can appear. | The winding-one sectors and the implication from an axial intertwiner are derived on the stated Geometry. The intertwiner leaves the relative factor between the two channel components in each sector free (CHANNEL-ID). The sector occupied in this encounter is open. | Derive the supported two-input map from the pion and proton preparations to the whole's $b_{\ell,m}$, including the ensemble for an unpolarized target, the relative channel factor in each sector, and its energy dependence. |
| **R2 · Direction and odds**, section 2, both collapse readings | The pion angle is a daughter-centre displacement. The counts depend on its joint measure. | Common-time, separately indexed, all-times histories carry the successor velocity. The same kinematic histories admit different angular weights. | For each reading derive the joint support, wave/apparatus measure and component maps producing $X_\pi(T),X_\pi(T+1)$ and the proton recoil. Push the measure through the displayed direction map and compare bin rates. |
| **R3 · Inclusive elastic yield**, section 4 | An inference of the magnitude must distinguish a tagged resonance from the rest of this channel. | The primary angular distribution is supplied. The scale-independent remainders are measured constraints. Degree one alone is excluded in every set on A1, A2, M1, AXIAL-ENTRANCE, CENTRE-ANGLE and SPIN-MAP-ALL ($c>0$ by at least 30 point errors in every two-arm set), and at the peak $c/a$ equals the pure degree-three value. The coherent two-component calculation fixes three combinations on its extra premises; its scalar form fails in all seven sets above the peak. Which degree of three or higher, and which interfering contribution gives $b\ne0$ and $c/a>3$ above the peak, is not yet tagged. | Derive the admitted elastic amplitudes, relative phases or exclusive shares as functions of energy, and their registered angular responses. Test unused angles and energies against the candidate sectors. An independent tagged rotation measurement resolving the complete axial spectrum would provide a separate magnitude test. |

**DELTA-1 end state.** O is **PROVED ON the Pavan primary rows and their stated reduction** over the measured domain. The internal turn calculation is **PROVED** for degrees one, three and five. Its physical projected shapes and interference term are **PROVED ON the named entrance, centre readout, CHANNEL-ID and single-component or coherence premises**. The degree floor is **PROVED ON A1, A2, M1, AXIAL-ENTRANCE, CENTRE-ANGLE, SPIN-MAP-ALL and the Pavan rows**: the elastic yield is not the readout of degree-one amplitudes alone in any of the 18 sets, and contains an amplitude of degree three or higher. R and the measured $\Delta^{++}$ spin magnitude $\ell=3$ itself are **STOPPED AT R1–R3**. [Premises and laws](reports/laws.json) · [Gap register](reports/gaps.json) · [Build and verification receipt](reports/receipt.json)
