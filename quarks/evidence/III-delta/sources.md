# Evidence edition III-delta: measured pi+ p elastic dsigma/dOmega through the Delta(1232) region

Collected 30 November 2026 under the author's permission of that date (msg_871, "1. yes"). Every URL below was accessed on 2026-11-30.

Scope: pi+ p -> pi+ p differential cross sections against angle, pion lab kinetic energy roughly 100 to 350 MeV (beam momentum roughly 200 to 480 MeV/c). Where a source table runs a little outside that range, its other rows are kept so that the table stays whole. pi- p values printed in the same source tables were not transcribed.

## Labels used for "raw or derived"

- **RAW-MEASURED**: the experimenters' absolute cross sections, obtained from their counts with instrumental corrections only (beam flux, target density, solid angle or acceptance, detector efficiency, decay and absorption losses) and the lab to centre-of-mass Jacobian. No calculated Coulomb or electromagnetic term was removed, and nothing was fitted.
- **DERIVED**: a calculated term was removed from or added to the measured values (for example a calculated Coulomb contribution, which itself uses nuclear amplitudes from a phase-shift solution). The label says what was done.
- **COMPILATION**: values as held by a compilation or database (Kelly/Lovelace pi-N compilation inside HEPData; GWU SAID database). The provenance is the compiler's, and the original paper was not seen.

## Conventions in the CSV files

- Angles are centre-of-mass scattering angles of the pion unless the column name says otherwise. Where the source gives cos(theta_cm), the CSV keeps cos as given and adds `angle_cm_deg_computed_from_cos` (computed by this agent, arccos, 2 decimals).
- Every column whose name ends in `_computed` was computed by this agent. All other numbers are copied from the source as printed there. The only format changes are: HEPData's ".5" written as "0.5" for Bussey momentum uncertainties, and SAID's Fortran E-notation written as plain decimals (same values).
- Units are in the column names (mb/sr = millibarn per steradian).
- Each CSV was produced by a script from the downloaded source and then written into this folder; the written files were checked byte-for-byte against the script output.

## Summary

| File | Reference | Energies | Angles (c.m.) | Points | Label |
|---|---|---|---|---|---|
| pavan2001_TRIUMF_piplus_p_dsdo.csv | Pavan et al., PRC 64, 064611 (2001) | T = 141.15, 154.6, 168.8, 193.15, 218.1, 240.9, 267.3 MeV | 25.3 to 162.1 deg | 107 values (+1 deleted point kept as an empty row) | RAW-MEASURED |
| bussey1973_CERN_piplus_p_dsdo_physical_KellyCompilation.csv | Bussey et al., NPB 58, 363 (1973), as reconstructed in the Kelly compilation | p = 187.9 to 407.8 MeV/c (10 momenta; T = 94.5 to 291.5 MeV computed) | 35.4 to 145.2 deg | 106 | DERIVED (Coulomb term added back by the compiler) |
| bussey1973_CERN_piplus_p_dsdo_published_CoulombCorrected.csv | Bussey et al. (1973), the paper's own values | same 10 momenta | same | 106 | DERIVED (Coulomb-corrected by the authors) |
| mukhin1957_Dubna_piplus_p_dsdo.csv | Mukhin, Ozerov, Pontecorvo, Sov. Phys. JETP 4, 237 (1957) | p = 283.0, 309.6, 353.0, 385.1, 424.2 MeV/c (T = 176, 200, 240, 270, 307 MeV) | 26.3 to 158.2 deg | 37 | COMPILATION of measured values |
| homa1954_Nevis_emulsion_piplus_p_dsdo.csv | Homa, Goldhaber, Lederman, PR 93, 554 (1954) | T = 151 (144-158) and 188 (180-196) MeV, plus their combination 168 MeV | six 30-deg bins, 8-30 up to 150-180 deg | 18 (6 bins x 3) | RAW-MEASURED (emulsion event counts) |
| anderson1953_Chicago_piplus_p_dsdo_EXFOR.csv | Anderson, Fermi, Martin, Nagle, PR 91, 155 (1953), via EXFOR | T = 78, 110, 135 MeV | 45, 90, 135 deg (frame: see section 5) | 9 | RAW-MEASURED (frame and error convention not checked) |
| sadler1987_LAMPF_piplus_p_dsdo.csv | Sadler et al., PRD 35, 2718 (1987) | p = 378.0, 407.9, 427.4, 470.9 MeV/c (T = 263.4, 291.5, 310.0, 351.6 MeV) | 36.9 to 148.8 deg | 39 | DERIVED to an unverified extent ("fully corrected including electromagnetic correction") |
| brack1995_TRIUMF_piplus_p_dsdo_forward.csv | Brack et al., PRC 51, 929 (1995) | T = 87.1, 98.1, 117.1, 125.7, 139.2 MeV | 28.0 to 96.8 deg | 43 | RAW-MEASURED |
| ritchie1983_LAMPF_piplus_p_dsdo_backward.csv | Ritchie et al., PLB 125, 128 (1983) | T = 65, 72.5, 80, 95, 110, 125, 140 MeV | 104.6 to 168.4 deg | 68 | RAW-MEASURED |
| rogers1962_Bevatron_piplus_p_dsdo_310MeV.csv | E.H. Rogers, thesis UCRL-10127 (1962) | p = 427.4 MeV/c (T = 310 MeV) | 14.0 to 165.5 deg | 27 | COMPILATION of measured values |
| said_WI08_database_piplus_p_dsdo_100-350MeV.csv | GWU SAID pi-N database listing | T = 110.0 to 345.0 MeV, 70 sets | 0 to 175.1 deg | 499 (3 flagged) | COMPILATION |

## Nearest the resonance peak (T near 190 MeV)

1. **Pavan 2001 at T = 193.15 +- 0.7 MeV** (RAW-MEASURED): two independent 6-angle sets, liquid-hydrogen target and 2 mm CH2 target, both two-arm coincidence, angles 74.8, 91.0, 110.9, 129.0, 145.7, 161.3 deg c.m.; point uncertainties 1.0 to 1.6 %; normalization uncertainty 2.5 % (raised by the authors from about 1.3 % because the CH2 values lie consistently above the LH2 values at this one energy, here by 3.3 to 6.4 %; the authors state the cause is unclear). No forward angles (below 74.8 deg) at this energy.
2. **Bussey 1973 at p = 303.3 +- 0.8 MeV/c (T = 194.3 MeV computed)**: 15 points, 36.4 to 143.0 deg c.m., 1.4 to 3.1 % point uncertainties; both versions are DERIVED (see section 2).
3. **Mukhin 1957 at p = 309.6 +- 5.5 MeV/c (T = 200 MeV)**: 7 points, 26.3 to 157.4 deg, 7 to 12 % uncertainties.
4. **Homa 1954 at T = 188 MeV (180-196)**: six 30-deg bins, 22 to 30 % uncertainties.

## 1. Pavan et al. 2001 (TRIUMF) - pavan2001_TRIUMF_piplus_p_dsdo.csv

- Reference: M.M. Pavan, J.T. Brack, F. Duncan, A. Feltham, G. Jones, J. Lange, K.J. Raywood, M.E. Sevior, R. Adams, D.F. Ottewell, G.R. Smith, B. Wells, R.L. Helmer, E.L. Mathie, R. Tacik, R.A. Ristinen, I.I. Strakovsky, H-M. Staudenmaier, "Precision pion-proton elastic differential cross sections at energies spanning the Delta resonance", Phys. Rev. C 64, 064611 (2001), doi:10.1103/PhysRevC.64.064611.
- Transcribed from: the authors' arXiv copy, Tables III to IX, https://arxiv.org/abs/nucl-ex/0103006 (PDF https://arxiv.org/pdf/nucl-ex/0103006, 39 pages).
- Cross-checked against: HEPData record ins554203, https://www.hepdata.net/record/ins554203 (doi:10.17182/hepdata.31782.v1, Tables 1-18). All 108 pi+ entries agree in angle, value and uncertainty. One label differs: HEPData Table 15 calls the 218.1 MeV CH2 target "2mm solid CH2"; the arXiv Table VII says "3.2 mm CH2". The CSV follows the arXiv table.
- Facility and method: TRIUMF M11 pion channel. Scattered pion and recoil proton in coincidence ("Two Arm") with a flat-walled super-cooled liquid-hydrogen target and with solid CH2 targets; forward pion angles single-arm ("Single Arm", LH2 only).
- Beam energy calibration (paper Sec. II A 1): channel momentum P_M11 [MeV/c] = 326.7 x (B1 - 0.00171) +- 0.2 %, B1 the first-dipole field in tesla from an NMR probe, calibrated after the experiment by pion-electron time-of-flight differences (the earlier stopped-ion silicon calibration was found unreliable because of a pulse-height defect; the two differ by 0.25 %). Energy loss to the target centre computed with the Bethe-Bloch equation, its uncertainty taken as 10 % of the loss (typically 2 MeV), added in quadrature to the 0.20 % momentum uncertainty. Resulting T uncertainties: +-0.6 to +-0.9 MeV (column T_pi_uncertainty_MeV; the text gives 154.6 +- 0.6 where Table IV gives +- 0.7, and 193.2 where Table VI gives 193.15). The paper states the cross-section variation from the momentum uncertainty is below about 1.7 %. Momentum spread: 1 % FWHM dp/p for all pi+ runs.
- Angular acceptance: solid-angle-defining pi2 counters 40.03 +- 0.06 mm wide by 99.90 +- 0.09 mm high at 1231 +- 3 mm from the target centre, geometric solid angle 2.646 +- 0.013 msr; angular positions known to better than +-0.2 deg; uncertainty in theta_cm +-0.1 deg (Table III caption). Effective solid angles from GEANT Monte Carlo (pion decay, multiple scattering, extended beam spot, rescattering; hadronic losses added by hand), tested by deliberately varied setups at 168.8 MeV which agree at about the 1 % level. Proton arms: 90 x 400 mm scintillators at 926 +- 3 mm.
- Arm sets (column arm_set_identified_by_this_agent; identified by this agent from the angle pattern, not printed in the tables): set A = lab pion angles 60, 75, 95, 115, 135, 155 deg, LH2 target angle 53.6 deg, taken at all energies; set B = lab pion angles 55, 65, 85, 105, 125, 145 deg, target angle 50.6 deg, taken at 141.2, 168.8, 218.1 and 267.3 MeV; single-arm = lab pion angles 20, 30, 40, 50, 60, 70 deg.
- Uncertainties: point_uncertainty = the paper's 1-sigma "angle-dependent" uncertainty: counting statistics of foreground and background runs, Monte Carlo statistics of the solid angle, hadronic-loss corrections of pion and proton, and the pi2-to-target distance (+-0.5 %), summed in quadrature. Beam-energy and normalization uncertainties are NOT in the point uncertainties. normalization_uncertainty_percent = N, the quadrature sum of the normalization factors in Table II (target angle, multiple-pion correction, pion fraction, pion decay, hadronic loss, target proton density, live time); normalization_linear_sum_percent = the tables' Sigma, the linear sum. At 193.15 MeV N was raised to 2.5 % for pi+ (and Sigma set to double it, by the authors' choice).
- Corrections stated: no radiative corrections were applied (Sec. IV A 3; bremsstrahlung tails were not seen in the time-of-flight spectra). No Coulomb correction is described anywhere in the paper; the values are the measured absolute cross sections.
- The 240.9 MeV point at 130.3 deg was deleted by the authors (proton counter seriously misaligned); kept as an empty row.
- The 168.8 MeV LH2 and CH2 two-arm set-A values are weighted averages of runs at three beam rates and three CH2 thicknesses (paper Sec. IV A).
- Label: RAW-MEASURED.

## 2. Bussey et al. 1973 (CERN synchrocyclotron) - two files

- Reference: P.J. Bussey, J.R. Carter, D.R. Dance, D.V. Bugg, A.A. Carter, A.M. Smith, "Pi p elastic scattering from 88 to 292 MeV", Nucl. Phys. B 58, 363-377 (1973), doi:10.1016/0550-3213(73)90589-0.
- Transcribed from: HEPData record ins83985, https://www.hepdata.net/record/ins83985 (doi:10.17182/hepdata.6770.v1). The paper itself (Elsevier) was not reachable as an open copy.
- Method (Kelly compilation comment in the record): pion and proton counter arrays in coincidence, plus a single-arm pion spectrometer at several angles at each energy. Abstract: accuracy typically +-2 %, pi+ at 10 energies.
- Two versions of each pi+ angular distribution are in the record:
  - `..._published_CoulombCorrected.csv` = HEPData Tables 20-29, which carry the note "CORRECTED FOR COULOMB SCATTERING EFFECTS" and "AGREEMENT BETWEEN INTEGRATED DIFFERENTIAL CROSS SECTION AND INTERPOLATED VALUES OF TOTAL CROSS SECTIONS INDICATES NO SIGNIFICANT NORMALIZATION ERRORS". The Kelly comment says "THE DATA ARE GIVEN IN COULOMB-CORRECTED FORM" in the paper. Label: DERIVED (a calculated Coulomb contribution removed by the authors).
  - `..._physical_KellyCompilation.csv` = HEPData Tables 30-38 and Table 10 (the 407.8 MeV/c set). Kelly comment: "WE HAVE ADDED BACK COULOMB CORRECTIONS CALCULATED IN THE SAME WAY AS THOSE OF BUSSEY73 IN ORDER TO RECONSTRUCT THE PHYSICAL CROSS SECTIONS. WE USED THE COULOMB AMPLITUDES OF ROPER, WRIGHT, AND FELD, PR 138, B190 (1965) WITH DIPOLE FORM FACTORS ... FOR BOTH THE PION AND PROTON. THE NUCLEAR AMPLITUDES USED FOR THE COULOMB-NUCLEAR INTERFERENCE TERM WERE CALCULATED FROM THE PHASE SHIFTS OF CARTER73." The comment adds that the paper says its tabulated corrections are averages over finite angular acceptances. Label: DERIVED (reconstruction by the compiler). These numbers are identical to the Bussey values held in the SAID database (labelled there "PC BUGG").
  - The two versions differ by up to 3.9 % (187.9 MeV/c, 54 deg), 2.4 to 2.5 % (211.8 and 245.6 MeV/c), and 0.4 to 1.9 % at the higher momenta (largest at the most forward angle); beyond 130 deg the difference is 0.85 % or less at 187.9 MeV/c and 0.1 % or less from 245.6 MeV/c up. At 303.3 MeV/c (T = 194.3 MeV) it is at most 1.0 %.
- Beam momentum: as given by Kelly, +-0.5 to +-1.0 MeV/c (physical version only; the corrected tables give no uncertainty). No beam-energy calibration description is in the record.
- Angles: given as cos(theta) c.m.; the SAID listing gives the same points as A(CM) = arccos of these values.
- Angular acceptance: not given in the record.
- Normalization: none quoted in the original paper; later stated as 0.5-1 % by D.V. Bugg in a private communication to R.A. Arndt (Pavan et al. 2001, ref. [32]); SAID lists NE = 0.010. Composition of the point uncertainties is not stated in the record.
- pi- tables (1-9, 11-19) not transcribed. The 187.9 MeV/c set (T = 94.5 MeV) is below 100 MeV and kept for completeness.

## 3. Mukhin, Ozerov, Pontecorvo 1957 (Institute for Nuclear Problems, Dubna) - mukhin1957_Dubna_piplus_p_dsdo.csv

- Reference: A.I. Mukhin, E.B. Ozerov, B. Pontecorvo, "The scattering of pi+-mesons on hydrogen. I. Angular distributions at energies of 176, 200, 240, 270 and 307 MeV", Sov. Phys. JETP 4, 237-250 (1957). Conference version, cited in the Kelly compilation as "1st IC on HE Accelerators, Geneva, v2, p204, 1956" (HEPData ins1186667).
- Transcribed from: HEPData record ins1388439, https://www.hepdata.net/record/ins1388439 (doi:10.17182/hepdata.1187.v1), Tables 2-6 (Kelly compilation via Lovelace 1971). The journal paper was not seen.
- Method (Kelly comment): pion detection in a scintillation-counter telescope.
- Uncertainties: Kelly comment: "THE LOVELACE71 NES HAVE BEEN CHANGED TO ZERO AS ALL KNOWN SYSTEMATIC ERRORS WERE INCLUDED IN THE INDIVIDUAL ERRORS." So the point uncertainty includes the known systematics and there is no separate normalization uncertainty.
- Beam momentum: given as "P +- dP (HW = -1.0)" (e.g. 283.0 +- 4.5); the CSV keeps P and dP. HW is not explained in the record (it is -1.0 for all five sets).
- Angles: cos(theta) as given; c.m. frame is assumed from the compilation's convention and was not checked against the paper.
- Calibration and acceptance: not given in the record.
- Not in the SAID database listing for this energy range.
- Label: COMPILATION of measured values (no correction stated).

## 4. Homa, Goldhaber, Lederman 1954 (Nevis cyclotron, emulsion) - homa1954_Nevis_emulsion_piplus_p_dsdo.csv

- Reference: G. Homa, G. Goldhaber, L.M. Lederman, "Scattering of 151- and 188-MeV positive pions by protons", Phys. Rev. 93, 554-561 (1954), doi:10.1103/PhysRev.93.554.
- Transcribed from: HEPData record ins944934, https://www.hepdata.net/record/ins944934 (doi:10.17182/hepdata.26417.v1), Table 2.
- Method (abstract): pi+ beam of about 200 MeV inside the Nevis cyclotron vacuum chamber; nuclear emulsions exposed to about 10^4 pions/cm^2; 103 pion-hydrogen scatterings found in two energy intervals, 151 +- 7 and 188 +- 8 MeV.
- Values: c.m. angular bins of 30 deg (first bin 8-30 deg); dsigma/dOmega given in cm^2/sr, also converted to mb/sr by this agent (1 mb = 1e-27 cm^2). The 168 MeV rows are the source's combination of the two intervals.
- Uncertainties (record note): "Due to flux, scanning efficiency, doubtful and background events, and the small uncertainty in the density of hydrogen in the emulsion"; systematic "Not given".
- Label: RAW-MEASURED (low statistics).

## 5. Anderson, Fermi, Martin, Nagle 1953 (Chicago synchrocyclotron) - anderson1953_Chicago_piplus_p_dsdo_EXFOR.csv

- Reference: H.L. Anderson, E. Fermi, R. Martin, D.E. Nagle, "Angular distribution of pions scattered by hydrogen", Phys. Rev. 91, 155-168 (1953), doi:10.1103/PhysRev.91.155.
- Transcribed from: IAEA EXFOR entry C2635, subentry 002 (paper Table II, p. 160), https://www-nds.iaea.org/nrdc/exfor-master/entry/c/c2635.txt (entry dated 2021-06-14).
- Method (EXFOR): beam defined by two liquid-scintillation counters; scattered particles detected by a counter pair pivoting about the hydrogen cell; mean pion path in liquid hydrogen 14.4 cm; "5.95*10**23 H atoms/cm2" after the effective cell length (as worded in the entry); detection efficiency about 93 % (98 % counter efficiency and nuclear absorption).
- Uncertainties (EXFOR ERR-ANALYS): "The probable errors are those due to statistics alone. Uncertainties in the beam energy and its pion content as well as in the estimates of the efficiency of detection ... have not been added." Not checked here whether "probable error" is meant in the old sense (0.6745 sigma) or as 1 sigma.
- Angle frame: the EXFOR heading is ANG (in EXFOR, plain ANG denotes the laboratory frame and ANG-CM the c.m. frame). Not checked against the paper. Treat the frame as unconfirmed.
- Beam energy calibration and acceptance: not given in the entry.
- Label: RAW-MEASURED (frame and error convention unconfirmed). Only the 110 and 135 MeV rows are inside the 100-350 MeV scope.

## 6. Sadler et al. 1987 (LAMPF) - sadler1987_LAMPF_piplus_p_dsdo.csv

- Reference: M.E. Sadler, W.J. Briscoe, D.H. Fitzgerald, B.M.K. Nefkens, C.J. Seftor, "Differential cross sections for pi+ p and pi- p elastic scattering from 378 to 687 MeV/c", Phys. Rev. D 35, 2718-2735 (1987), doi:10.1103/PhysRevD.35.2718.
- Transcribed from: HEPData record ins250023, https://www.hepdata.net/record/ins250023 (doi:10.17182/hepdata.23362.v1), Tables 1-4 (the four pi+ momenta up to 470.9 MeV/c). Tables 5-10 (higher momenta), the pi- tables and the Legendre-fit tables 21-23 were not transcribed.
- Method (abstract): scattered pion and recoil proton in coincidence with scintillation-counter hodoscopes; liquid-hydrogen target except forward angles (CH2).
- Uncertainties (abstract): statistical typically below 1 %; acceptance and detection-efficiency systematics about 1 %; absolute normalization 2-3 % for most data. Per-table normalization (HEPData): 3.1 % (378.0), 4.1 % (407.9), 2.1 % (427.4), 3.6 % (470.9 MeV/c).
- Corrections (HEPData note): "Individual systematic errors given in the tables // Data are fully corrected including electromagnetic correction". What the electromagnetic correction is (radiative, Coulomb, or both) was not checked; the paper was not reachable as an open copy.
- Unresolved difference: the SAID database holds different numbers for the same Sadler sets (e.g. 291.5 MeV, 36.87 deg: SAID 12.93, HEPData 12.65 mb/sr; 263.4 MeV, 51.9 deg: SAID 11.16, HEPData 11.05), up to about 2 % higher at the most forward angle and up to about 1.6 % lower backward, with identical uncertainties. Which version is the one without the electromagnetic correction is not determined here.
- Earlier report of the same experiment: Sadler et al., Phys. Lett. B 119, 69 (1982), HEPData ins184515 (not transcribed).
- Label: DERIVED to an unverified extent.

## 7. Brack et al. 1995 (TRIUMF, active target) - brack1995_TRIUMF_piplus_p_dsdo_forward.csv

- Reference: J.T. Brack, P.A. Amaudruz, D.F. Ottewell, G.R. Smith, M. Kermani, M. Pavan, D. Vetterli, R.A. Ristinen, S. Hoeibraten, M.D. Kohler, J.J. Kraushaar, B.J. Kriss, J. Jaki, M. Metzler, E.F. Gibson, "Forward angle pi+- p elastic scattering differential cross sections at T(pi) = 87 MeV to 139 MeV", Phys. Rev. C 51, 929-936 (1995), doi:10.1103/PhysRevC.51.929.
- Transcribed from: HEPData record ins400646, https://www.hepdata.net/record/ins400646 (doi:10.17182/hepdata.25894.v1), pi+ blocks of Tables 1-5.
- Method (abstract): active scintillator target (CH1.1) detecting the recoil protons in coincidence with the scattered pions; pions at forward angles 27 to 98 deg c.m.
- Beam energy: HEPData prints "EKIN ... +- 5 PCT"; kept as given, not explained in the record.
- Uncertainties: stat column as given; sys 2.0 to 2.2 % per energy, as given (its composition is not stated in the record).
- Label: RAW-MEASURED. 87.1 MeV is below the 100 MeV scope and kept for completeness.

## 8. Ritchie et al. 1983 (LAMPF) - ritchie1983_LAMPF_piplus_p_dsdo_backward.csv

- Reference: B.G. Ritchie, R.S. Moore, B.M. Preedom, G. Das, R.C. Minehart, K. Gotow, W.J. Burger, H.J. Ziock, "pi+ p scattering at 65 MeV to 140 MeV", Phys. Lett. B 125, 128-132 (1983), doi:10.1016/0370-2693(83)91251-0.
- Transcribed from: HEPData record ins194351, https://www.hepdata.net/record/ins194351 (doi:10.17182/hepdata.30742.v1), Tables 1-7.
- Method (abstract, record): LAMPF Low Energy Pion channel; laboratory scattering angles 93 to 165 deg.
- Uncertainties: point uncertainty as given; absolute normalization 1.4 to 2.4 % per energy (table descriptions).
- Label: RAW-MEASURED. 65, 72.5 and 80 MeV are below the 100 MeV scope and kept for completeness.

## 9. Rogers 1962 (Bevatron) - rogers1962_Bevatron_piplus_p_dsdo_310MeV.csv

- Reference: E.H. Rogers, "Scattering of 310-MeV positive pions by protons: experiments and analysis", PhD thesis, University of California, Berkeley, UCRL-10127 (1962). Related: J.H. Foote et al., Phys. Rev. 122, 948 and 959 (1961).
- Transcribed from: HEPData record ins44325, https://www.hepdata.net/record/ins44325 (doi:10.17182/hepdata.18576.v1), Table 1 (Kelly compilation).
- Method (Kelly comment): pion detection in a scintillation-counter telescope at the Bevatron.
- Beam momentum as given: 427.4 +- 3.2 MeV/c (HW = 9.5).
- Uncertainties: stat column as given; sys 6.0 % as given (SAID lists NE = 0.060). Two pairs of points share an angle (30.6 deg) from separate runs; both kept.
- Label: COMPILATION of measured values.

## 10. GWU SAID pi-N database listing - said_WI08_database_piplus_p_dsdo_100-350MeV.csv

- Source: George Washington University, Institute for Nuclear Studies Data Analysis Center, SAID pi-N "View Database Entries" (go5pin), current solution WI08 (R.L. Workman et al., PRC 86, 035202 (2012)), reaction PI+P, observable DSG, Tlab 100 to 350 MeV, years 1950-2050, point-by-point output: https://gwdac.phys.gwu.edu/cgi-bin/go5pin?sl=Now&rt=1&ot=DSG&Tl=100&Tu=-350&Yl=1950&Yu=2050&jpeg=n (form page https://gwdac.phys.gwu.edu/analysis/go5pin.html). Listing header line: "WI08 766276 57415/31339 P+=27207/13354 P-=22681/11978 CX= 5935/ 11/30/26".
- Transcribed: per point, T, the SAID reference code, A (c.m. angle), Obsx (the experimental value) and Err. NOT transcribed: Obs (the WI08 fit value), Dchi, and the per-set fitted renormalization N (all fit outputs).
- A negative Err marks a point listed but flagged (3 points: BR(95) 117.1 MeV 28.0 deg; GO(81) 290.2 MeV 167.9 deg; MI(81) 323.0 MeV 138.1 deg). The listing's summary counts 496 data for these 499 lines, consistent with the flagged points being excluded from the fit; this reading is the agent's.
- Sets in the listing (said_set: T MeV, points, code, reference as printed, NE = normalization uncertainty as printed):
  - Ritchie, PLB 125, 128 (83), LAMPF: sets 1 (110.0, 10, NE 0.019), 8 (125.0, 10, 0.024), 15 (140.0, 10, 0.021).
  - Bussey, NPB 58, 363 (73), "PC BUGG", CERN: sets 2 (114.1, 5), 7 (124.8, 3), 21 (142.9, 14), 25 (166.0, 14), 34 (194.3, 15), 36 (214.6, 14), 43 (236.3, 14), 48 (263.7, 13), 56 (291.4, 11); NE 0.010. Values identical to bussey1973_..._physical_KellyCompilation.csv.
  - Brack, PRC 34, 1771 (86), TRIUMF: sets 3 (116.7, 10, 0.023), 10 (126.0, 10, 0.025), 13 (138.8, 10, 0.023). **Only reachable here**: J.T. Brack et al., "pi p elastic scattering from 67 to 139 MeV", Phys. Rev. C 34, 1771 (1986), is not in HEPData; CH2 targets, two-arm coincidence (Pavan et al. 2001, Sec. V).
  - Brack, PRC 51, 929 (1995), TRIUMF: sets 4, 9, 14 (identical to section 7).
  - Pavan, PRC 64, 064611 (2001), TRIUMF: sets 16-19, 22, 27-30, 32-33, 37-40, 44, 49-50 (identical to section 1, except that SAID omits the 218.1 MeV single-arm point at 86.4 deg and the deleted 240.9 MeV point).
  - Ottermann, PRC 32, 928 (85), PSI: sets 20 (142.1, 6), 42 (235.0, 3), 54 (289.8, 7); NE 0.050. Only reachable here.
  - Troka, PR 144, 1115 (66), LBL: set 45 (247.5, 13); NE printed as 1.000. Only reachable here.
  - Sadler, PRD 35, 2718 (87), LAMPF: sets 47 (263.4), 57 (291.5), 65 (310.0); values differ from HEPData (section 6).
  - Nefkens, PRD 18, 3911 (78), LBL: single points, sets 51 (269.0), 60 (298.0), 67 (324.0); NE 0.100. Only reachable here.
  - Gordeev, NPA 364, 408 (81), LNPI Gatchina: sets 52 (277.4, 9), 55 (290.2, 12), 59 (292.9, 17), 62 (308.0, 9), 68 (334.4, 16); NE 0.025. Only reachable here.
  - Minehart, PRL 46, 1185 (81), LAMPF: sets 58 (291.6, 3), 66 (323.0, 3); NE 0.060. Only reachable here.
  - Meyer, PRD 38, 754 (88), private communication: set 61 (299.0, 16 points, 78.2-109.5 deg); NE 0.056. Only reachable here.
  - Foote61 / Rogers62, Bevatron: set 63 (309.99, 27; identical to section 9); NE 0.060.
  - Ogden, PR 137, B1115 (65), LBL: set 64 (310.0, 16); NE 0.030. Only reachable here.
  - Hendrick, private communication (1977): sets 5, 6, 11, 12, 23, 24, 26, 31, 35, 41, 46, 53, 69 - one value each at A = 0 deg. Carter, private communication (1973): set 70, 0 deg. These are not angular measurements; their origin is not stated in the listing and they are probably derived (not checked).
- Label: COMPILATION. The SAID database does not hold the 1950s experiments of sections 3-5 in this energy range.

## Sources checked and not transcribed

- EXFOR C2639 subentry 002 (E. Fermi, M. Glicksman, R. Martin, D. Nagle, "Scattering of negative pions by hydrogen", PR 92, 161 (1953); https://www-nds.iaea.org/nrdc/exfor-master/entry/c/c2639.txt) is coded 1-H-1(PIP,EL)1-H-1,,DA (pi+ p elastic), but the paper's title is negative pions and the values (169, 194, 210 MeV: 0.69 to 3.49 mb/sr) are an order of magnitude below every pi+ p measurement listed here at those energies (for example Pavan 168.8 MeV, 90.2 deg: 8.46 mb/sr). Treated as a probable EXFOR reaction-code error; not transcribed.
- J. Ashkin, J.P. Blaser, F. Feiner, M.O. Stern, "Pion-proton scattering at 150 and 170 MeV", PR 101, 1149 (1956): not in HEPData, SAID or the EXFOR entries probed (C2500-C2800); APS paywall; not reached.
- Other early-1950s Chicago, Columbia and Carnegie pi+ p angular data: not found in HEPData, SAID or EXFOR (search by title and author); APS paywall.
- HEPData ins1186667 (Mukhin et al. 1956 conference), ins1387578 (Mitin, Grigor'ev 1957, emulsion, 479.7 MeV/c), ins44312 (Foote 1960, polarization), ins184515 (Sadler 1982): same experiments as above, outside the range, or not cross sections.
- Pavan et al. 2001 pi- p columns and Bussey 1973 pi- p tables: not in scope.
- M.M. Pavan, PhD thesis, UBC 1995 (Pavan ref. [33]): not available online.

## Still missing or unresolved

- No primary-source raw dataset at T near 190 MeV covers the forward angles: Pavan at 193.15 MeV starts at 74.8 deg c.m. and ends at 161.3 deg. Forward angles near the peak exist only in Bussey (derived, from 36.4 deg) and Mukhin (compiled, from 26.3 deg).
- Bussey 1973, Sadler 1987, Brack 1986, Ottermann 1985, Gordeev 1981, Ogden 1965, Troka 1966, Minehart 1981, Meyer 1988, Nefkens 1978, Ritchie 1983, Brack 1995, Homa 1954, Anderson 1953 and Mukhin 1957 were not checked against the printed papers (paywalled or not online); only Pavan 2001 was transcribed from the authors' own text.
- The nature of Sadler's "electromagnetic correction" and the SAID-versus-HEPData difference for Sadler are unresolved.
- Beam-energy calibration and angular acceptance are documented in the sources only for Pavan 2001 (and partly for Anderson 1953); for the others, only the beam momentum or energy and its quoted uncertainty are available.
- The Anderson 1953 angle frame and error convention are unconfirmed.

## Downloaded source files (kept outside this folder, in the session scratchpad)

The scratchpad is <agent scratch folder>. SHA-256 at download (2026-11-30):

| File | SHA-256 |
|---|---|
| dl_pavan/pavan2001.pdf (arXiv nucl-ex/0103006) | 2f9f9282bb220217a1f451fd1772b1e8f942dda319e16b1a23f0382b8386581c |
| dl_hepdata/ins554203/sub.tar.gz | 27e13aa0d97b2d914e977260c3f46f50cce9b7f7f1ae9639a5feae36f9a89e05 |
| dl_hepdata/ins83985/sub.tar.gz | 3533c5978a35ffbb582cdbe02fb6d98d037ca8fdfa11ca696e1de44162ebf9c4 |
| dl_hepdata/ins1388439/sub.tar.gz | df167325e79ccd9b838a561e60c8794cc582c2b91314eb4ebbb183d91b275920 |
| dl_hepdata/ins944934/sub.tar.gz | bc39cfa2524b96cbbca263f28128e1bafedd23629a1a584b567de1414b2cfb3a |
| dl_hepdata/ins250023/sub.tar.gz | 58da11acb6e0a2adf6c02dc6a595846b3e0e93a194d67a7e38f1349ccc1523d6 |
| dl_hepdata/ins400646/sub.tar.gz | 492cd7ad18b19fa0e1b417a7710271cf1fa0f0cf765d2b928f07b2467d93c531 |
| dl_hepdata/ins194351/sub.tar.gz | 29e95521688ce7f35255d46c84d09e03615db8f4a81438a8701853c33a61d1e8 |
| dl_hepdata/ins44325/sub.tar.gz | ed37970fcc59507332511da4c0f05b0a2ed1cf22f828f18e923393cf0e95063d |
| dl_said/said_pts_100_350.html | 84ca79eaf56a374e2998ea184d39646ddac81721b5cf9e46b1c3a06a86bf7b90 |
| dl_exfor/c2635.txt | 12843f8f55a2fd26afc6ff657f1612cc02ca7ad1696335bc17363fb37b4ea063 |
| dl_exfor/c2639.txt | c93aa64681a9b40732c90f5b9d554a10cbb05d7ce7b18d41bf9d488c593eadc1 |

HEPData CSV archives were downloaded from https://www.hepdata.net/download/submission/<record>/1/csv; a fresh download may differ in bytes (archive timestamps) while holding the same tables.

Momenta were converted to kinetic energy in this file only, never in the CSVs, by T = sqrt(p^2 + m^2) - m with m = 139.570 MeV (pi+ mass); the results agree with the SAID listing's T values for Bussey and with Mukhin's titled energies.
