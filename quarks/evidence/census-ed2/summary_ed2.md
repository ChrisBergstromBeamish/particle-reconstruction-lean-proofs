# Census edition 2: labels from the printed 2026 Listings

Built 30 November 2026 by a Claude agent, on the author's answer of the same day (msg_883): "1,2: yes". The answer is to two questions:
- Q1, fetch the printed Listings and mark every measured spin, parity and charge OBSERVED;
- Q2, relabel the 419 'OUR ESTIMATE' rest energies as OBSERVED as a range, and the top quark's direct measurement as OBSERVED as evaluated. Item 2c, the quark data files, is the session's own job and is not done here.

Edition 1 (`..\census\`) is unchanged. This folder holds edition 2. Its census rows, values and edition 1 labels are those of edition 1. Only the labels named below change, and new columns are added. Nothing in this folder is a measurement made by the session.

## Sources
- Particle Data Group, "Review of Particle Physics", 2026 edition. Database file `pdgall-2026.0.sqlite` (sha256 `c82dab0c…ba8a`), as in edition 1.
- The printed 2026 Particle Listings: 435 PDFs, one per particle entry. The joint "Light Quarks (u, d, s)" listing holds u, d and s; "Neutrino Properties" holds the three neutrinos.
- The five 2026 Summary Tables (gauge and Higgs bosons, leptons, quarks, mesons, baryons).
- All fetched on 30 November 2026 from https://pdg.lbl.gov/2026/listings/ and /tables/: 440 files, 4061 pages, in `raw\`. Each listing's PDF title carries its entry code, and all 435 match. Hashes are in MANIFEST.txt and tools/raw_files.tsv. The files are untrusted data, read only with pdftotext from the scripts in tools/.

## How the statuses were read
- **The header and the sentences.** For each listing the script takes:
  - the header text (the quantum-number line, the printed status and the notes before the first data table);
  - every section whose title names SPIN or PARITY;
  - every sentence with a high-signal phrase (quark model, has/have/not been measured, been determined, spin-parity, J^P =, spin of the, parity of the, quantum numbers).
- **Three readers (Claude agents) classified each entry's J, P and charge** as one of:
  - MEASURED, with strength determined, favoured, consistent or conditional;
  - QUARK-MODEL;
  - NOT-MEASURED;
  - ASSUMED;
  - NOT-STATED.

  Each status carries a verbatim quote. Silence is NOT-STATED, and a '?' in the quantum-number line is NOT-MEASURED. A script checked that every quote is an exact substring of the listing text.
- **Session corrections:**
  - M129 charge is NOT-STATED (the sentence is conditional);
  - M212 J and P are QUARK-MODEL ("consistent with the ψ2(1³D2) c c̄ state");
  - M072, M025 and M073 J and P are conditional (J^PC from production in e+ e− via single-photon annihilation, on the conservation of J, P and C);
  - the p, n and Λ parity is ASSUMED: the Λc+ listing prints "The parity of the Λ+ c is defined to be positive (as are the parities of the proton, neutron, and Λ)."
- **Charge.**
  - MEASURED from the listing's measurement nodes: gamma (S000Q), e+ (S003DQ, relative to e−), mu+ (S004MEC, relative to e−), t (Q007TQ), p (S016DQ), pbar (S016DQ2), n (S017Q), nu_e and nubar_e (S066CHR).
  - Otherwise "OBSERVED via daughters, on charge conservation (named premise)": the row's charge equals the summed charges of the products of a decay the listing reports as seen (a value, a range, "seen", or a lower limit; not "not seen", "possibly seen" or an upper limit), every product of definite charge. The decay's parent is the named row, or the particle row of that charge.
  - e− is the unit of charge; no node measures it.
- **Scope.** A MEASURED J or P is applied to the entry's particle rows.
  - Antiparticle rows keep their label: the sentences name the particle, and carrying them over uses the CPT pairing (law list).
  - A measurement stated for one charge state applies to that row only: B104 Σc(2455)0, B049 Ξ(1530)0, B157 Ξc(3055)+ and Ξc(3055)0, and the neutral rows of M198, M199, M228 and M249.
  - B130 (Ξc(2970)+) and M259 (Tccs1(4000)+) have no database row of the measured charge.

## Label rules of edition 2
- **OBSERVED** (class `listing-measured`): J, P or charge with status MEASURED, carrying the quote.
- **OBSERVED via daughters, on charge conservation (named premise)** (class `observed-via-daughters`): the charge of a row with a seen decay as above.
- **OBSERVED-as-range** (class `observed-range`): every value of value type E (OUR ESTIMATE) outside the quark entries. The range is the band, and the note "a person's estimate over the listed analyses" is in `*_label_note`.
- **OBSERVED-as-evaluated:** the top quark's direct-measurement rest energy (node Q007TP, OUR AVERAGE) for t and tbar. Every other quark value stays IMPORT.
- **Unchanged:** every other label keeps its edition 1 value, including all QUARK-MODEL, ASSUMED, NOT-MEASURED and NOT-STATED rows and all census-made rows.

## Counts
Statuses (quantum_number_status.csv, 1171 rows × J, P, charge):
- **J:** MEASURED 80, QUARK-MODEL 94, NOT-MEASURED 178, NOT-STATED 819.
- **P:** MEASURED 76, QUARK-MODEL 98, NOT-MEASURED 184, ASSUMED 8, NOT-STATED 805.
- **Charge:** MEASURED 9, OBSERVED-VIA-DAUGHTERS 247, NOT-STATED 915.
- **Entries with a MEASURED row:** J 65, P 62.
- **Strengths:**
  - J: determined 40, favoured 25, conditional 11, consistent 4.
  - P: determined 35, favoured 24, conditional 13, consistent 4.

| Family | J MEAS / QM / NOT-MEAS / NOT-STATED | P MEAS / QM / NOT-MEAS / ASSUMED / NOT-STATED | charge MEAS / via daughters / NOT-STATED |
|---|---|---|---|
| lepton | 1/0/0/11 | 0/0/0/0/12 | 4/2/6 |
| gauge or Higgs boson | 1/0/0/5 | 0/0/0/0/6 | 1/3/2 |
| quark | 0/0/0/12 | 0/0/0/0/12 | 1/0/11 |
| light meson | 21/0/8/205 | 21/0/8/0/205 | 0/62/172 |
| heavy meson | 24/34/28/80 | 27/36/28/0/75 | 0/69/97 |
| baryon | 21/60/126/499 | 16/62/132/8/488 | 3/88/615 |
| exotic or candidate | 12/0/16/5 | 12/0/16/0/5 | 0/23/10 |
| search entry | 0/0/0/2 | 0/0/0/0/2 | 0/0/2 |

Labels (all 1196 census rows):

| Quantity | OBSERVED | OBSERVED via daughters | OBSERVED-as-evaluated | OBSERVED-as-range | IMPORT | NOT-MEASURED | NOT-GIVEN |
|---|---|---|---|---|---|---|---|
| charge | 9 | 247 | 0 | 0 | 939 | 0 | 1 |
| J | 80 | 0 | 0 | 0 | 912 | 186 | 18 |
| P | 76 | 0 | 0 | 0 | 897 | 188 | 35 |
| rest_energy | 0 | 0 | 605 | 419 | 10 | 0 | 162 |
| width | 0 | 0 | 502 | 351 | 2 | 0 | 341 |
| lifetime | 0 | 0 | 63 | 0 | 0 | 0 | 1133 |

I, G, C, baryon and lepton numbers, flavour and family are unchanged from edition 1. J and P NOT-MEASURED in this table are the database's own '?'; the listing's statuses are in `J_status` and `P_status`.

Changed by family:

| Family | J OBSERVED | P OBSERVED | charge OBSERVED | charge via daughters | rest energy OBSERVED-as-range | width OBSERVED-as-range |
|---|---|---|---|---|---|---|
| lepton | 1 | 0 | 4 | 2 | 0 | 0 |
| gauge or Higgs boson | 1 | 0 | 1 | 3 | 0 | 0 |
| quark | 0 | 0 | 1 | 0 | 0 | 0 |
| light meson | 21 | 21 | 0 | 62 | 31 | 33 |
| heavy meson | 24 | 27 | 0 | 69 | 0 | 0 |
| baryon | 21 | 16 | 3 | 88 | 388 | 318 |
| exotic or candidate | 12 | 12 | 0 | 23 | 0 | 0 |

## Printed status (new column `printed_status`, from each listing header)

Counted by entries:

| Family | Printed status |
|---|---|
| Baryons | ∗∗∗∗ 48; ∗∗∗ 77; ∗∗ with "OMITTED FROM SUMMARY TABLE" 24; ∗ with "OMITTED FROM SUMMARY TABLE" 34; "OMITTED FROM SUMMARY TABLE" without stars 3 (N(~3000), Δ(~3000), Ξbc0) |
| Light mesons | no mark 72; "OMITTED FROM SUMMARY TABLE" 26; both marks 12; "NEEDS CONFIRMATION" 1 |
| Heavy mesons | no mark 71; "OMITTED FROM SUMMARY TABLE" 17; both marks 2 |
| Exotic or candidate states | "OMITTED FROM SUMMARY TABLE" 15; both marks 6; ∗ with "OMITTED FROM SUMMARY TABLE" 5; ∗ 1; no mark 6 |
| Leptons, gauge and Higgs bosons, search entries | no mark |
| Quarks | c, b, t no mark. u, d, s carry the joint light-quark listing's "OMITTED FROM SUMMARY TABLE", noted as such |

"No mark" means nothing is printed in the header. It is not by itself a Summary Table check.

## Left weaker than the listing may support, with the reason
1. **103 antiparticle rows** (J 56, P 47) keep IMPORT where the entry is MEASURED. The sentences name the particle; carrying them over uses the CPT pairing (law list).
2. **16 rows of other charge states** (J 9, P 7) keep IMPORT. The measurement is stated for one state, and an isospin-partner inference is not stated. B130 and M259 raise no row.
3. **Eight entries stay NOT-MEASURED because the header prints '?', with partial data in the text:** M262 X(4630), M190 X(4160), M240 Tcc(4100)+, B105 Ξ(1690), B174 Ωc(3050), B175 Ωc(3065), B171 and B172 Pcc(4380)/(4457).
4. **Charge:**
   - 496 of the 500 antiparticle rows stay NOT-STATED (decays are named for the particle);
   - e− stays NOT-STATED (the unit);
   - nu_mu and nu_tau stay NOT-STATED;
   - rows whose seen decays have generic products (for example Δ(1232)++ → N π) stay NOT-STATED.
5. **Silence:** most established states stay NOT-STATED (p, π, K, the leptons, most N* and Δ*). The listing prints J and P with no sentence on how they are known.

## May be stronger than the quote (for review)
- **H J** is OBSERVED/conditional. The quote excludes only spin 1, on the Landau–Yang theorem.
- **χb1(1P) and χb2(1P) J** are OBSERVED from "from SKWARNICKI 87", but the header says "J needs confirmation".
- **Σ(1880) and π1(1600)** have J/P OBSERVED only through the wave label.

## Laws and premises named
- Charge conservation (the daughters label).
- The CPT pairing: it is not used to raise antiparticle rows; the census-made rows rest on it.
- Conservation of J, P and C in single-photon production (M072, M025, M073).
- The Landau–Yang theorem (H).
- The quark model (all QUARK-MODEL statuses stay IMPORT).

## Rebuild
From this folder:
```
python -I -B -X utf8 tools/extract_text.py raw tools work/text
python -I -B -X utf8 tools/extract_headers.py raw tools work/headers.jsonl
python -I -B -X utf8 tools/merge_status.py work none
python -I -B -X utf8 tools/build_qn_status.py <pdgall-2026.0.sqlite> .
python -I -B -X utf8 build_census.py <pdgall-2026.0.sqlite> . --overlay overlay_ed2.json
```
- Without `--overlay`, build_census.py gives the edition 1 census.json and census.csv byte for byte (checked).
- The edition 2 build is deterministic (two builds byte-identical).
- The readers' files work/qn_status_part1..3.tsv are inputs and are not rebuilt by a script.
