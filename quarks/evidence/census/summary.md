# The census of observed particles: summary

Built 30 November 2026 (msg_880, first support piece of the next prompt sequence) by a Claude agent. This is a data task: no physics is derived here. Nothing in this folder is a measurement made by the session. Every value is the Particle Data Group listing's own value, copied without rounding, with the listing's value type.

## What is in this folder

| File | What it is |
|---|---|
| `census.csv`, `census.json` | One row per particle row of the database, plus 26 rows the census adds (see "Rows"). Same 110 fields in both. The JSON also has a `meta` block: source, hash, label rules, status note |
| `build_census.py` | The script that writes the two files and prints every count below |
| `summary.md` | This file |
| `MANIFEST.txt` | sha256 of every file here and of the database file |

Source: Particle Data Group, "Review of Particle Physics", 2026 edition. Database file `pdgall-2026.0.sqlite`, 67457024 bytes, sha256 `c82dab0c0a7c5264f23508066cabb8df9eacc1dbfc83c8d20fade6053394ba8a` (checked before the build; the script stops if the hash differs). Data release 2026-05-30 13:41:24 PDT, schema 0.3, citation F. Takahashi et al. (Particle Data Group), Int. J. Mod. Phys. A 41, 2630011 (2026), licence CC BY 4.0. Only values of the 2026 edition are used.

Rebuild:

```
python -I -B -X utf8 build_census.py <path>\pdgall-2026.0.sqlite <output folder>
```

The build reads no clock, so it is deterministic. A second build into a separate folder gave byte-identical `census.json` and `census.csv`.

Conventions reused from the pattern sequence's evidence (`III-pat`, `build_evidence.py`):
- the 2026 summary values only;
- the value-type codes of the database's own `pdgdoc` table;
- charge printed as a fraction;
- graviton (G033) and axions (S029) treated as search sections;
- nothing rounded.

## Rows

- 439 particle entries (`pdgid.data_type = 'PART'`); 1170 rows in `pdgparticle`.
- 1196 census rows:
  - 1170 `database`: one per `pdgparticle` row. Each charge state and each listed antiparticle is a row.
  - 1 `census: entry without a particle row`: M169 f_0(2330), a particle entry with no `pdgparticle` row.
  - 25 `census: antiparticle by convention`. These are made for a particle row (cc_type P) whose entry lists no antiparticle row, when the row is charged or is a baryon: 17 charged tetraquark-named rows, 6 pentaquark-named rows, and Xi_b(6087)0 and Xi_b(6095)0. Every field of these rows is IMPORT. Their name is written `anti(<name>)`. Their values are the database's practice for its own antiparticle rows: opposite charge and baryon number, the same J, I, G and C, the opposite P for a fermion, and the same rest-energy and width nodes. Filter on `row_origin` to drop them.
- No antiparticle row is made for a neutral meson row without one: K(S)0, K(L)0, T_cbar_sbar_0^*(2870)0, T_cbar_sbar_1^*(2900)0, T_c_cbar_sbar_1(4000)0, T_c_cbar_0(4240)0. The database does not say whether these are their own antiparticles; each carries an oddity note.
- cc_type of the database rows: P 530, A 500, S 140.

## The fields

| Group | Fields | Source | Label |
|---|---|---|---|
| Identity | `census_id`, `row_origin`, `entry`, `entry_description`, `entry_sort`, `entry_year_added`, `particle_row_id`, `name`, `mc_number`, `cc_type`, `cc_type_meaning` | `pdgid`, `pdgparticle`, `pdgdoc` | identifiers |
| Family | `family_db_flag`, `family_db` (the database's flag: Leptons, Gauge and Higgs Bosons, Quarks, Mesons, Baryons); `family`, `subfamily` (the census's sorting, rule below) | `pdgid.flags`, the name | `family_label` IMPORT |
| Charge | `charge` (database float), `charge_text` (fraction) | `pdgparticle.charge` | `charge_label` IMPORT |
| Quantum numbers | `I`, `G`, `J`, `P`, `C`, each with `_label` | `pdgparticle.quantum_*` | IMPORT when given; NOT-MEASURED for the listing's '?'; NOT-GIVEN when empty |
| Baryon and lepton numbers | `baryon_number`, `baryon_number_source`, `lepton_number`, `lepton_flavour` | the family flag with cc_type (baryon ±1, quark ±1/3); the MC number's sign and digits for leptons | IMPORT |
| Flavour | `quark_content`, `quark_content_note`, `strangeness_S`, `charm_C`, `bottomness_B`, `topness_T`, `flavour_source`, `mc_charge_check`, `mc_baryon_number` | decoded from the MC number (rule below) | `flavour_label` IMPORT, or NOT-GIVEN with no MC number |
| Rest energy | `rest_energy_` + `node`, `node_description`, `selection`, `value_text`, `value`, `error_plus`, `error_minus`, `unit`, `limit_type`, `confidence_level`, `scale_factor`, `value_type`, `value_type_meaning`, `in_summary_tables`, `comment`, `label`, `class`, `other_2026_values`, `node_measurements` | `pdgdata` (2026), data type M | by value type (below) |
| Width | `width_` + the same 19 | data type G | by value type |
| Lifetime | `lifetime_` + the same 19 | data types T and g | by value type |
| Entry counts and status | `entry_2026_values`, `entry_2026_values_in_summary_tables`, `entry_measurements`, `db_status` | the entry's whole subtree, decays included | database counts |
| Pointers | `charge_property_nodes`, `spin_property_nodes` | property nodes whose description names a charge or a spin, with their 2026 value | `property_nodes_label`: OBSERVED-as-evaluated where a value is given |
| Oddities | `oddities` | checks listed below | |

### Labels

- **OBSERVED-as-evaluated.** A 2026 summary value whose value type is one of:
  - AC or FC (OUR AVERAGE, OUR FIT);
  - D or DR;
  - V or DV (OUR EVALUATION, from measured related quantities; class `evaluated-indirect`);
  - L or OL (a limit; class `limit`).

  The value is the listing's reduction of the measurements it lists. It is not an instrument reading.
- **IMPORT.** An assignment or attribution:
  - every quantum number and every charge the database gives as an attribute of a particle row;
  - baryon and lepton numbers;
  - quark content and flavour numbers;
  - the family;
  - every value of value type E (OUR ESTIMATE, "from estimate chosen by person rather than statistical procedure"; class `estimate`);
  - every value of a quark entry (class "evaluation in a calculation scheme", as the III-pat `sources.md` says of the quark entries);
  - every field of a census-made row.
- **NOT-MEASURED.** The listing's own '?'.
- **NOT-GIVEN.** The database gives nothing.

Notes on these labels:

1. **No J, P or charge is labelled OBSERVED.** The database gives no value type, measurement or note that says whether a quantum number was measured or attributed by the quark model. Its only mark is '?' for "not measured". The printed listing's sentences of the kind "J^P has not been measured; 1/2+ is the quark-model prediction" are not in the file. Where the file has a property node that measured a charge or a spin, the row points to it in `charge_property_nodes` or `spin_property_nodes`. There are 8 entries with such nodes; see "Pointer nodes" below.
2. **The earlier quark ledger labels the same values differently.** `quarks/reports/observations.json` labels the listing's summary values IMPORT with class `evaluated` (1292 rows). This census follows the brief instead and labels them OBSERVED-as-evaluated, keeping the value type in every row so either labelling can be reproduced.
3. **Two labelling choices to review.** I made them following the earlier evidence; the brief did not set them.
   - The 419 rest energies of value type E are labelled IMPORT: 388 baryons and 31 light mesons, among them Delta(1232) "1230 TO 1232 TO 1234 MeV".
   - Every quark-entry value is labelled IMPORT, including the top quark's directly measured rest energy 172.60 ± 0.27 GeV (value type AC).

   To relabel either, filter on `*_value_type` or `family`.

## Status: what the database gives and what it does not

**The database has no status field.** Its printed status marks are not in it: the baryon star ratings, the meson bullet "•", and the words "needs confirmation" and "omitted from summary table". A search of `pdgtext`, `pdgfootnote` and `pdgid.description` finds none of them. The only per-value flag is `pdgdata.in_summary_table`.

**That flag does not separate states.** Every 2026 rest-energy, width and lifetime value the census chose has `in_summary_table = 1` (1034, 855 and 63 values). Values flagged 0 are values printed only in the Listings: alternative quark-mass schemes, decay parameters, limits. So the flag cannot tell an established state from one that needs confirmation.

**What does differ between states is whether a 2026 rest-energy value exists at all.** The two-star baryon N(1860), for example, has a Breit-Wigner mass node with no 2026 value; the four-star N(1440) has one. `db_status` is built only from database fields:

- `rest-energy summary value, Summary Tables flag set`
- `rest energy given only as a limit, Summary Tables flag set` (photon; graviton)
- `2026 summary values, none for the rest energy of this charge state`
- `measurements only, no 2026 summary value`
- `no 2026 summary value, no measurement`

**Read `db_status` as the database's fields, not as the printed Review's status.** Not every entry without a rest-energy value is a poorly established state. Some are entries whose rest energy sits in another entry:

| Entry | Where its rest energy is |
|---|---|
| K(S)0, K(L)0 | under the K0 entry S011 |
| the three neutrinos | in section S066 |
| gluon | measurements only |
| Sigma_b0 | the database gives Sigma_b+ and Sigma_b- masses only |

## Counts by family

| Family | Entries | Database rows | Census-made rows | All rows |
|---|---|---|---|---|
| lepton | 6 | 12 | 0 | 12 |
| gauge or Higgs boson | 5 | 6 | 0 | 6 |
| quark | 6 | 12 | 0 | 12 |
| light meson | 111 | 233 | 1 | 234 |
| heavy meson | 90 | 166 | 0 | 166 |
| baryon | 186 | 706 | 2 | 708 |
| exotic or candidate | 33 | 33 | 23 | 56 |
| search entry | 2 | 2 | 0 | 2 |
| total | 439 | 1170 | 26 | 1196 |

| Family | Subfamily | Entries | All rows |
|---|---|---|---|
| lepton | charged lepton | 3 | 6 |
| lepton | neutrino | 3 | 6 |
| gauge or Higgs boson | Higgs boson | 1 | 1 |
| gauge or Higgs boson | gauge boson | 4 | 5 |
| quark | quark | 6 | 12 |
| light meson | light unflavoured meson | 83 | 132 |
| light meson | strange meson | 28 | 102 |
| heavy meson | b bbar meson | 20 | 20 |
| heavy meson | bottom meson | 8 | 28 |
| heavy meson | bottom-charmed meson | 3 | 6 |
| heavy meson | bottom-strange meson | 7 | 14 |
| heavy meson | c cbar meson | 26 | 26 |
| heavy meson | charmed meson | 15 | 50 |
| heavy meson | charmed-strange meson | 11 | 22 |
| baryon | Delta baryon | 23 | 184 |
| baryon | bottom baryon | 27 | 62 |
| baryon | bottom-charmed baryon | 1 | 2 |
| baryon | charmed baryon | 34 | 82 |
| baryon | doubly charmed baryon | 2 | 4 |
| baryon | nucleon (N) | 30 | 116 |
| baryon | strange baryon | 69 | 258 |
| exotic or candidate | pentaquark-named baryon (P) | 6 | 12 |
| exotic or candidate | tetraquark-named meson (T) | 21 | 38 |
| exotic or candidate | unassigned name (X) | 6 | 6 |
| search entry | search entry (axions and other very light bosons) | 1 | 1 |
| search entry | search entry (graviton) | 1 | 1 |

The family rule (the census's, IMPORT) works from the database's family flag, then the listing's name:

- **Leptons, quarks, gauge and Higgs bosons:** the flag alone. G033 (graviton) and S029 (axions) form the search family, as in `build_evidence.py`.
- **Mesons:**
  - names starting `T_` are tetraquark-named exotic or candidate states;
  - names starting `X(` are unassigned, also exotic or candidate;
  - `D`, `D_s`, `B`, `B_s` and `B_c` names are heavy (open charm or bottom);
  - `eta_c`, `J/psi`, `psi`, `chi_c`, `h_c`, `eta_b`, `Upsilon`, `chi_b` and `h_b` are heavy (c cbar and b bbar);
  - `K` names are light strange mesons;
  - the rest are light unflavoured mesons.
- **Baryons:**
  - names starting `P_` are pentaquark-named exotic or candidate states;
  - names containing `_bc`, `_cc`, `_b` or `_c` are bottom-charmed, doubly charmed, bottom or charmed;
  - `Delta` names are Delta baryons;
  - `p`, `n` and `N(` names are nucleons;
  - `Lambda`, `Sigma`, `Xi` and `Omega` names are strange baryons.

chi_c1(3872) keeps the listing's c cbar name and so counts as a heavy meson.

## Counts by status

Rows, by family and `db_status`:

| Family | 2026 summary values, none for the rest energy of this charge state | measurements only, no 2026 summary value | no 2026 summary value, no measurement | rest energy given only as a limit, Summary Tables flag set | rest-energy summary value, Summary Tables flag set |
|---|---|---|---|---|---|
| lepton | 0 | 0 | 6 | 0 | 6 |
| gauge or Higgs boson | 0 | 1 | 0 | 1 | 4 |
| quark | 0 | 0 | 0 | 0 | 12 |
| light meson | 16 | 11 | 3 | 0 | 204 |
| heavy meson | 2 | 0 | 0 | 0 | 164 |
| baryon | 106 | 14 | 0 | 0 | 588 |
| exotic or candidate | 2 | 0 | 0 | 0 | 54 |
| search entry | 1 | 0 | 0 | 1 | 0 |
| total | 127 | 26 | 9 | 2 | 1032 |

Entries, by family and the status of the entry's best charge state:

| Family | 2026 summary values, none for the rest energy of this charge state | measurements only, no 2026 summary value | no 2026 summary value, no measurement | rest energy given only as a limit, Summary Tables flag set | rest-energy summary value, Summary Tables flag set |
|---|---|---|---|---|---|
| lepton | 0 | 0 | 3 | 0 | 3 |
| gauge or Higgs boson | 0 | 1 | 0 | 1 | 3 |
| quark | 0 | 0 | 0 | 0 | 6 |
| light meson | 6 | 4 | 1 | 0 | 100 |
| heavy meson | 1 | 0 | 0 | 0 | 89 |
| baryon | 16 | 4 | 0 | 0 | 166 |
| exotic or candidate | 1 | 0 | 0 | 0 | 32 |
| search entry | 1 | 0 | 0 | 1 | 0 |
| total | 25 | 9 | 4 | 2 | 399 |

## Distinct (charge, J, P, baryon number) combinations

| Rows counted | Rows | Distinct combinations |
|---|---|---|
| Database rows, search entries left out ('?' and an empty field counted as values) | 1168 | 183 |
| Those of them with a definite J (an integer or half-integer, no '?') and a definite P (+ or -) | 959 | 150 |
| Particle-state rows only (cc_type P or S) | 668 | 100 |
| Particle-state rows with definite J and P | 553 | 81 |
| Database rows with the census-made antiparticle rows added | 1193 | 183 |

The 81 combinations with definite J and P among the particle-state rows, with the number of rows and up to four row names, are below. The antiparticle rows (cc_type A) carry the opposite charge and baryon number, the same J, and, for the fermions, the opposite P. Every row is in `census.csv`.

| Charge | J | P | Baryon number | Rows | Examples |
|---|---|---|---|---|---|
| 0 | 0 | + | 0 | 26 | f_0(500)0, f_0(980)0, a_0(980)0, f_0(1370)0 |
| 0 | 0 | - | 0 | 26 | pi0, eta, eta^'(958)0, eta(1295)0 |
| 0 | 1 | + | 0 | 28 | h_1(1170)0, b_1(1235)0, a_1(1260)0, f_1(1285)0 |
| 0 | 1 | - | 0 | 44 | gamma, g, rho(770)0, omega(782)0 |
| 0 | 2 | + | 0 | 25 | f_2(1270)0, a_2(1320)0, f_2(1430)0, f_2^'(1525)0 |
| 0 | 2 | - | 0 | 13 | eta_2(1645)0, pi_2(1670)0, eta_2(1870)0, pi_2(1880)0 |
| 0 | 3 | + | 0 | 1 | K_3(2320)0 |
| 0 | 3 | - | 0 | 8 | omega_3(1670)0, rho_3(1690)0, phi_3(1850)0, rho_3(1990)0 |
| 0 | 4 | + | 0 | 4 | a_4(1970)0, f_4(2050)0, f_4(2300)0, K_4^*(2045)0 |
| 0 | 4 | - | 0 | 1 | K_4(2500)0 |
| 0 | 5 | - | 0 | 2 | rho_5(2350)0, K_5^*(2380)0 |
| 0 | 6 | + | 0 | 1 | f_6(2510)0 |
| +1 | 0 | + | 0 | 8 | a_0(980)+, a_0(1450)+, K_0^*(700)+, K_0^*(1430)+ |
| +1 | 0 | - | 0 | 13 | pi+, pi(1300)+, pi(1800)+, K+ |
| +1 | 1 | + | 0 | 16 | b_1(1235)+, a_1(1260)+, a_1(1640)+, K_1(1270)+ |
| +1 | 1 | - | 0 | 18 | rho(770)+, pi_1(1400)+, rho(1450)+, pi_1(1600)+ |
| +1 | 2 | + | 0 | 11 | a_2(1320)+, a_2(1700)+, K_2^*(1430)+, K_2^*(1980)+ |
| +1 | 2 | - | 0 | 7 | pi_2(1670)+, pi_2(2100)+, K_2(1580)+, K_2(1770)+ |
| +1 | 3 | + | 0 | 1 | K_3(2320)+ |
| +1 | 3 | - | 0 | 6 | rho_3(1690)+, rho_3(1990)+, rho_3(2250)+, K_3^*(1780)+ |
| +1 | 4 | + | 0 | 2 | a_4(1970)+, K_4^*(2045)+ |
| +1 | 4 | - | 0 | 1 | K_4(2500)+ |
| +1 | 5 | - | 0 | 2 | rho_5(2350)+, K_5^*(2380)+ |
| -1/3 | 1/2 | + | +1/3 | 3 | d, s, b |
| +2/3 | 1/2 | + | +1/3 | 3 | u, c, t |
| -1 | 1/2 | + | +1 | 10 | Delta(1750)-, Delta(1910)-, Sigma-, Sigma(1660)- |
| -1 | 1/2 | - | +1 | 7 | Delta(1620)-, Delta(1900)-, Delta(2150)-, Sigma(1620)- |
| -1 | 3/2 | + | +1 | 12 | Delta(1232)-, Delta(1600)-, Delta(1920)-, Sigma(1385)- |
| -1 | 3/2 | - | +1 | 8 | Delta(1700)-, Delta(1940)-, Sigma(1580)-, Sigma(1670)- |
| -1 | 5/2 | + | +1 | 4 | Delta(1905)-, Delta(2000)-, Sigma(1915)-, Sigma(2070)- |
| -1 | 5/2 | - | +1 | 3 | Delta(1930)-, Delta(2350)-, Sigma(1775)- |
| -1 | 7/2 | + | +1 | 3 | Delta(1950)-, Delta(2390)-, Sigma(2030)- |
| -1 | 7/2 | - | +1 | 2 | Delta(2200)-, Sigma(2100)- |
| -1 | 9/2 | + | +1 | 1 | Delta(2300)- |
| -1 | 9/2 | - | +1 | 1 | Delta(2400)- |
| -1 | 11/2 | + | +1 | 1 | Delta(2420)- |
| -1 | 13/2 | - | +1 | 1 | Delta(2750)- |
| -1 | 15/2 | + | +1 | 1 | Delta(2950)- |
| 0 | 1/2 | + | +1 | 26 | n, N(1440)0, N(1710)0, N(1880)0 |
| 0 | 1/2 | - | +1 | 17 | N(1535)0, N(1650)0, N(1895)0, Delta(1620)0 |
| 0 | 3/2 | + | +1 | 22 | N(1720)0, N(1900)0, N(2040)0, Delta(1232)0 |
| 0 | 3/2 | - | +1 | 18 | N(1520)0, N(1700)0, N(1875)0, N(2120)0 |
| 0 | 5/2 | + | +1 | 10 | N(1680)0, N(1860)0, N(2000)0, Delta(1905)0 |
| 0 | 5/2 | - | +1 | 8 | N(1675)0, N(2060)0, N(2570)0, Delta(1930)0 |
| 0 | 7/2 | + | +1 | 5 | N(1990)0, Delta(1950)0, Delta(2390)0, Lambda(2085)0 |
| 0 | 7/2 | - | +1 | 4 | N(2190)0, Delta(2200)0, Lambda(2100)0, Sigma(2100)0 |
| 0 | 9/2 | + | +1 | 3 | N(2220)0, Delta(2300)0, Lambda(2350)0 |
| 0 | 9/2 | - | +1 | 2 | N(2250)0, Delta(2400)0 |
| 0 | 11/2 | + | +1 | 1 | Delta(2420)0 |
| 0 | 11/2 | - | +1 | 1 | N(2600)0 |
| 0 | 13/2 | + | +1 | 1 | N(2700)0 |
| 0 | 13/2 | - | +1 | 1 | Delta(2750)0 |
| 0 | 15/2 | + | +1 | 1 | Delta(2950)0 |
| +1 | 1/2 | + | +1 | 16 | p, N(1440)+, N(1710)+, N(1880)+ |
| +1 | 1/2 | - | +1 | 13 | N(1535)+, N(1650)+, N(1895)+, Delta(1620)+ |
| +1 | 3/2 | + | +1 | 14 | N(1720)+, N(1900)+, N(2040)+, Delta(1232)+ |
| +1 | 3/2 | - | +1 | 12 | N(1520)+, N(1700)+, N(1875)+, N(2120)+ |
| +1 | 5/2 | + | +1 | 8 | N(1680)+, N(1860)+, N(2000)+, Delta(1905)+ |
| +1 | 5/2 | - | +1 | 6 | N(1675)+, N(2060)+, N(2570)+, Delta(1930)+ |
| +1 | 7/2 | + | +1 | 4 | N(1990)+, Delta(1950)+, Delta(2390)+, Sigma(2030)+ |
| +1 | 7/2 | - | +1 | 3 | N(2190)+, Delta(2200)+, Sigma(2100)+ |
| +1 | 9/2 | + | +1 | 2 | N(2220)+, Delta(2300)+ |
| +1 | 9/2 | - | +1 | 2 | N(2250)+, Delta(2400)+ |
| +1 | 11/2 | + | +1 | 1 | Delta(2420)+ |
| +1 | 11/2 | - | +1 | 1 | N(2600)+ |
| +1 | 13/2 | + | +1 | 1 | N(2700)+ |
| +1 | 13/2 | - | +1 | 1 | Delta(2750)+ |
| +1 | 15/2 | + | +1 | 1 | Delta(2950)+ |
| +2 | 1/2 | + | +1 | 3 | Delta(1750)++, Delta(1910)++, Sigma_c(2455)++ |
| +2 | 1/2 | - | +1 | 3 | Delta(1620)++, Delta(1900)++, Delta(2150)++ |
| +2 | 3/2 | + | +1 | 4 | Delta(1232)++, Delta(1600)++, Delta(1920)++, Sigma_c(2520)++ |
| +2 | 3/2 | - | +1 | 2 | Delta(1700)++, Delta(1940)++ |
| +2 | 5/2 | + | +1 | 2 | Delta(1905)++, Delta(2000)++ |
| +2 | 5/2 | - | +1 | 2 | Delta(1930)++, Delta(2350)++ |
| +2 | 7/2 | + | +1 | 2 | Delta(1950)++, Delta(2390)++ |
| +2 | 7/2 | - | +1 | 1 | Delta(2200)++ |
| +2 | 9/2 | + | +1 | 1 | Delta(2300)++ |
| +2 | 9/2 | - | +1 | 1 | Delta(2400)++ |
| +2 | 11/2 | + | +1 | 1 | Delta(2420)++ |
| +2 | 13/2 | - | +1 | 1 | Delta(2750)++ |
| +2 | 15/2 | + | +1 | 1 | Delta(2950)++ |

Caution for a pattern test:
- Every J and P in this table is an assignment as the file gives it (IMPORT; see "Labels").
- The combination counts treat each charge state as a row.
- Charge-state rows of the same entry share J and P, so the large counts are mostly multiplets.

## Quantities missing, by family

Counts of rows. "Not given" means the database gives nothing. "'?'" is the listing's own mark for a value not measured. For rest energy, width and lifetime, "none" means no 2026 summary value for that charge state.

| Family | Rows | I not given | I '?' | G not given | G '?' | J not given | J '?' | P not given | P '?' | C not given | C '?' | charge not given | MC number not given | flavour not decoded | rest energy none | width none | lifetime none | width and lifetime both none |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| lepton | 12 | 12 | 0 | 12 | 0 | 0 | 0 | 12 | 0 | 12 | 0 | 0 | 0 | 0 | 6 | 12 | 6 | 6 |
| gauge or Higgs boson | 6 | 4 | 0 | 6 | 0 | 0 | 0 | 4 | 0 | 5 | 0 | 0 | 0 | 0 | 1 | 2 | 6 | 2 |
| quark | 12 | 0 | 0 | 12 | 0 | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 0 | 0 | 10 | 12 | 10 |
| light meson | 234 | 1 | 4 | 99 | 4 | 1 | 8 | 1 | 8 | 101 | 4 | 1 | 30 | 32 | 30 | 46 | 227 | 39 |
| heavy meson | 166 | 0 | 7 | 120 | 1 | 0 | 26 | 0 | 26 | 120 | 0 | 0 | 80 | 80 | 2 | 35 | 152 | 21 |
| baryon | 708 | 58 | 40 | 708 | 0 | 16 | 124 | 16 | 126 | 708 | 0 | 0 | 412 | 412 | 120 | 232 | 672 | 196 |
| exotic or candidate | 56 | 0 | 7 | 23 | 2 | 0 | 28 | 0 | 28 | 23 | 2 | 0 | 56 | 56 | 2 | 2 | 56 | 2 |
| search entry | 2 | 2 | 0 | 2 | 0 | 1 | 0 | 2 | 0 | 2 | 0 | 0 | 2 | 2 | 1 | 2 | 2 | 2 |

What each family lacks:

- **Leptons.**
  - No I, G, P or C.
  - The three neutrino entries carry no rest-energy, width or lifetime node; their masses are in section S066.
  - The charged leptons carry a lifetime and no width.
- **Gauge and Higgs bosons.**
  - The gluon has no 2026 value of any kind, only 5 measurements under its spin node.
  - The photon's rest energy is an upper limit.
  - No lifetimes.
- **Quarks.**
  - Only the top quark has a width.
  - No G or C.
  - Every value is a scheme evaluation (IMPORT).
- **Light mesons.**
  - 30 rows have no rest energy for their charge state:
    - K(1460), K(1830) and K_2(1580), 4 rows each;
    - pi_1(1400), rho(1900), rho(2150), rho_3(1990) and rho_3(2250), 3 rows each;
    - K(S)0, K(L)0 and f_0(2330), 1 row each.
  - 30 rows have no MC number.
  - 8 J and 8 P are marked '?'.
- **Heavy mesons.**
  - 80 rows have no MC number, so no decoded flavour.
  - 26 J and 26 P are marked '?'.
  - 2 rows have no rest energy: B_c(1P)+-.
- **Baryons.**
  - G and C are not given for any row.
  - 412 of 708 rows have no MC number.
  - 120 rows in 22 entries have no rest energy for their charge state.
  - 124 J and 126 P are '?'.
  - 16 rows give no J or P at all: Delta(~3000), N(~3000), Omega(2380)-, Omega(2470)-.
  - I is not given for 58 rows, mostly the newer bottom baryons and a few light baryons.
- **Exotic or candidate states.**
  - No MC number for any row, so no decoded flavour.
  - J and P are '?' for 28 of 56 rows.
  - 2 rows have no rest energy: T_c_sbar_0^*(2900)+ and its census-made antiparticle.
  - The T_c_c(3875)+ rest energy is given only as a complex T-matrix pole, "(3874.75+-0.10) - i (0.024+0.001-0.007) MeV".
- **Search entries.** Limits only.

Flavour numbers (S, C, B, T), baryon number and lepton number are not fields of the database. The census gives them as IMPORT:
- flavour numbers decoded from the MC number (614 rows);
- baryon number from the family flag;
- lepton number from the MC number.

`year_added` is empty for all 439 entries.

## Labels and value types (all census rows)

| Quantity | OBSERVED-as-evaluated | IMPORT | NOT-MEASURED | NOT-GIVEN | UNTRACED |
|---|---|---|---|---|---|
| charge | 0 | 1195 | 0 | 1 | 0 |
| I | 0 | 1061 | 58 | 77 | 0 |
| G | 0 | 207 | 7 | 982 | 0 |
| J | 0 | 992 | 186 | 18 | 0 |
| P | 0 | 973 | 188 | 35 | 0 |
| C | 0 | 207 | 6 | 983 | 0 |
| baryon_number | 0 | 1196 | 0 | 0 | 0 |
| lepton_number | 0 | 1196 | 0 | 0 | 0 |
| flavour | 0 | 614 | 0 | 582 | 0 |
| family | 0 | 1196 | 0 | 0 | 0 |
| rest_energy | 603 | 431 | 0 | 162 | 0 |
| width | 502 | 353 | 0 | 341 | 0 |
| lifetime | 63 | 0 | 0 | 1133 | 0 |

- **rest_energy**
  - Value types: (none) 162, AC 455, E 419, FC 135, L 2, V 23.
  - Units: GeV 10, MeV 1022, eV 2.
  - Node chosen: charge-specific default 169, default for all charge states 999, other node for all charge states 2, alternative or special 2, none 24.
- **width**
  - Value types: (none) 341, AC 443, E 351, FC 18, L 38, V 5.
  - Units: GeV 5, MeV 842, keV 8.
- **lifetime**
  - Value types: (none) 1133, AC 35, FC 6, L 4, V 18.
  - Units: s 59, years 2, yr 2.
- Range values (value type E, limit type "range") give `value_text` such as "1410 to 1440 to 1470". The database's numeric `value` is the middle number, with `error_plus` and `error_minus` the distances to the ends. A few ranges have no numeric value.

## Monte Carlo decoding check

- 596 rows were decoded into quark content. The charge computed from the decoded content agrees with the database's charge on every one of them; none disagrees. The other 600 rows:
  - 554 database rows and 26 census rows have no MC number;
  - 12 lepton and 6 boson codes have no quark content;
  - the 2 special codes 130 and 310 are K-long and K-short.
- The 100 meson rows whose quark and antiquark digits are equal (pi0 111, rho0 113, J/psi 443, ...) carry the note "the scheme's label of a flavour-neutral state". For these the decoded content ("d dbar") is the scheme's label, not a statement of the state's make-up.
- Baryon numbers decoded from the content agree with the family flag on every decoded row.

## Oddities in the database

Found by the script's checks. The script's text checks also flag "older name" cases; for those the inference is mine (marked "by inspection"). The census keeps every database value as it is and notes each oddity in the row's `oddities` field.

1. **B205 appears to be the P_c_cbar_s(4459)0 entry under a copied name and charge.**
   - Its entry description and particle row are "P_c_cbar(4312)+", charge +1, J 0, the same row name as B185.
   - Its decay nodes (B205R00, B205.1, ...) are those of "P_c_cbar_s(4459)0".
   - Its mass node B205M gives 4466+6-5 MeV. B185M gives 4311.9+7.0-0.9 MeV.
2. **Row charges that contradict the entry name.**
   - Lambda_c(2765)+, Lambda_c(2860)+, Lambda_c(2910)+ and Lambda_c(2940)+ have only neutral rows (e.g. "Lambda_c(2765)0" and its antiparticle). The entry names give charge +1.
   - P_c_cbar_s(4338)0 has a row of charge +1.
   - T_c_cbar_0(4240)+ has a neutral row.
   - T_c_c_cbar_cbar(6900)0 has a row of charge +1.
   - By inspection: the rows of T_c c cbar cbar(6600) and (7100) also have charge +1, while the quark content in their names (c c cbar cbar) sums to charge 0.
   - D_0(2550)0, D_1^*(2600)0, D_2(2740)0, D_1^*(2760)0 and D_2^*(3000)0 are named after the neutral state but also list charged rows. D^*(2640)+- also lists neutral rows.
3. **Isospin.** phi(2170) lists rows of charge +1 and -1 with I = 0.
4. **cc_type.** mu- and tau- are marked S ("self-conjugate state") although they are charged and their antiparticles mu+ and tau+ are listed as A. e- is marked P.
5. **Antiparticle rows missing.**
   - K(S)0 and K(L)0 are marked P (particle) with no antiparticle row and are not marked S.
   - Neutral tetraquark-named rows have no antiparticle row: (2870)0, (2900)0, (4000)0, (4240)0.
   - Every charged tetraquark-named row and every pentaquark-named row has no antiparticle row.
   - Xi_b(6087)0 and Xi_b(6095)0 have one row each, named without a charge ("Xi_b(6087)"), and no antiparticle row.
6. **Entry without a particle row.** M169 f_0(2330) is a particle entry with no `pdgparticle` row.
7. **Duplicate row name.** "P_c_cbar(4312)+" appears in B185 and B205.
8. **Name formatting.**
   - The entry description "chi_c0(3915) " has a trailing space.
   - "T_c c cbar cbar(6600)" and "T_c c cbar cbar(7100)" are written with spaces; "T_c_c_cbar_cbar(6900)0" is written with underscores.
   - The particle row of S029 is named "Axions (A0) and Other Very Light Bosons" and has no J.
9. **Branching-fraction nodes headed by another particle name.**
   - Delta(1750) nodes are headed "Delta(1700)".
   - f_4(2300) nodes are headed "f_2(2300)".
   - The rest are, by inspection, older names of the same state: f_0(400-1200), K0S, K0L, D(2550)0, D_J^*(2600), D(2740)0, D_s2(2573)+, T_cc(3875)+, T_c_c_cbar_cbar(6600) and (7100), Xi_b^*(5955)-.
   - The proton's nodes headed "N" and "n" are its nucleon-decay search modes.
10. **A limit without a limit type.** The width of Lambda_c(2765) is "50" MeV with value type L (BEST LIMIT) and no limit type.
11. **The flag that does not separate.** Every chosen 2026 rest-energy, width and lifetime value has `in_summary_table = 1` (see "Status").
12. **Rest energies under other entries.**
    - K(S)0 and K(L)0 have no rest-energy node; the K0 entry S011 carries it.
    - The neutrino entries have no mass node; S066 carries the masses.
    - The gluon has no 2026 value.
13. **No MC number.** 554 of the 1170 database rows have none. A further 26 census-made rows have none either.
14. **Search sections as particle entries.** G033 graviton and S029 axions have `data_type = 'PART'`.

## Pointer nodes on charge and spin

These are the property nodes under a particle entry whose description names a charge or a spin, as the script lists them:

- S000 charge: S000Q gamma CHARGE = <1 E-46 e [L]
- G021 spin: G021K gluon spin (no 2026 summary value; measurements 5)
- S126 spin: S126CP H SPIN AND CP PROPERTIES (no 2026 summary value; measurements 32)
- S003 charge: S003DQ |q(e+) + q(e-)|/e = <4 E-8 [L]
- S004 charge: S004MEC MUON-ELECTRON CHARGE RATIO ANOMALY q(mu+)/q(e-) + 1 = (1.1+-2.1)E-9 [AC]
- Q007 charge: Q007TQ t-Quark Electric Charge = 0.64+-0.08 [AC]
- S016 charge: S016CMR pbar/p charge-to-mass ratio = 1.000000000003+-0.000000000016 [AC]; S016DMM = 0.3+-1.6E-11 [V]; S016DQ2 \|q(p) + q(pbar)\|/e = <7 E-10 [L]; S016DQ \|q_p+q_e\|/e = <1 E-21 [L]
- S017 charge: S017Q n CHARGE = (-2+-8)E-22 e [AC]

## Imports this census rests on

None of these is load-bearing for a physics result until it is checked. Each is a convention or a reduction the census uses to sort or fill fields, and each can be removed by filtering on the fields named.

| Import | Where it enters | Fields |
|---|---|---|
| The Particle Data Group's averages, fits, evaluations and estimates | every rest energy, width, lifetime | `*_value_type`, `*_label` |
| The Monte Carlo numbering scheme (digits name the quarks; for a positive meson code an even, up-type, first digit is the quark and an odd, down-type, first digit is the antiquark; baryons list three quarks) | quark content, flavour numbers | `quark_content`, `flavour_*`, `mc_charge_check` |
| The sign convention of the flavour numbers (S = -(n_s - n_sbar), C = n_c - n_cbar, B = -(n_b - n_bbar), T = n_t - n_tbar) | flavour numbers | `strangeness_S`, `charm_C`, `bottomness_B`, `topness_T` |
| The family flag read as baryon number ±1 (±1/3 for quarks) and lepton number ±1 | baryon and lepton numbers | `baryon_number`, `lepton_number` |
| The naming rule of the families | family, subfamily | `family`, `subfamily` |
| A law, on the law list: each charged state or baryon has an antiparticle of opposite charge and baryon number, the same J and rest energy, and the opposite P for a fermion. This is the CPT pairing as the database applies it to its own antiparticle rows | the 25 census-made rows | `row_origin` |

## The exact queries

From `build_census.py`, verbatim:

```
SQL_INFO      = select name, value from pdginfo
SQL_DOC       = select table_name, column_name, value, indicator, description from pdgdoc
SQL_ENTRIES   = select pdgid, description, flags, year_added, sort from pdgid where data_type = 'PART' order by sort
SQL_PARTICLES = select id, pdgid, name, cc_type, mcid, charge, quantum_i, quantum_g, quantum_j, quantum_p, quantum_c from pdgparticle order by id
SQL_TREE      = select pdgid, parent_pdgid, description, data_type, flags, sort from pdgid order by sort, id
SQL_DATA      = select pdgid, value_type, in_summary_table, confidence_level, limit_type, comment, value, value_text, error_positive, error_negative, scale_factor, unit_text from pdgdata where edition = ? order by pdgid, sort, id      (? = '2026')
SQL_MEAS      = select pdgid, count(*) from pdgmeasurement group by pdgid
```

The code is `build_census.py` in this folder; its sha256 is in `MANIFEST.txt`. Its rules:

- **Tree.** The descendants of an entry come from `pdgid.parent_pdgid`. For values, the walk does not enter decay nodes (data types BF* and BR). For the entry counts it does.
- **Choosing the rest energy, width and lifetime of one charge state.**
  - Candidates are the nodes of data type M; G; or T and g.
  - The row's effective charge is its charge, negated for an antiparticle row.
  - A node whose flags carry a charge digit (and sign) must match that effective charge.
  - Ranking:
    1. charge-specific default ('D');
    2. charge-specific;
    3. default for all charge states;
    4. other node for all charge states;
    5. charge-specific alternative ('A') or special ('s');
    6. alternative or special.
  - A node with a 2026 value is preferred over one without, then the lower rank, then the shallower node, then listing order.
  - Within the node, the first 2026 row flagged for the Summary Tables is taken, else the first row; the others go to `*_other_2026_values`.
- **Oddity checks.**
  - cc_type S on a charged row;
  - row charge against a charge suffix ")+", ")0", ")-", ")++", ")+-" at the end of the entry name (negated for antiparticle rows);
  - duplicate row names;
  - leading or trailing spaces;
  - isospin 0 on a charged light unflavoured meson row;
  - charge and baryon number decoded from the MC number against the database;
  - a neutral meson particle row with no antiparticle row;
  - an entry without a particle row;
  - branching-fraction nodes whose head ("X --> ...") is a particle name matching neither the entry nor its rows after removing "()", spaces and a trailing charge.
- **Pointer nodes.** Non-decay nodes whose description matches `\bCHARGE\b` (not followed by RADIUS, ASYMMETRY or -TO-MASS), `|q_`, `|q(` or "electric charge"; or matches `\bspin\b` without "polariz", "correlation" or "dependent".
