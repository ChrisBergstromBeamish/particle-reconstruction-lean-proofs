"""Build the DELTA-OBS CSVs from the raw downloads (read in place, never executed).
Usage: python -I make_csvs.py <raw_dir> <III-delta_dir> <staging_dir>
Writes CSV files into <staging_dir>; they are copied into the evidence folder with the Write tool
and checked byte-for-byte afterwards."""
import csv, io, math, os, re, sys, tarfile

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
RAW, OLD, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
os.makedirs(OUT, exist_ok=True)

# ---------- rest energies, PDG 2025 listings (IMPORT: PDG), used only in *_computed columns ----------
M_PIC = 139.57039      # pi+-  (pdg2025_listing_pi-plus-minus.pdf, OUR FIT)
M_PI0 = 134.9768       # pi0   (pdg2025_listing_pi-zero.pdf, OUR FIT)
M_P = 938.27208816     # p     (pdg2025_listing_p.pdf, 2018 CODATA)
M_N = 939.56542052     # n     (pdg2025_listing_n.pdf, 2018 CODATA)


def T_from_p(p, m=M_PIC):
    return math.sqrt(p * p + m * m) - m


def p_from_T(T, m=M_PIC):
    return math.sqrt((T + m) ** 2 - m * m)


def fmt(x, nd=1):
    return f"{x:.{nd}f}"


# ---------- HEPData csv archive reader ----------
def hep_tables(rid):
    """Return {table_name: [block, ...]}; block = dict(meta=[(key, rest)], header=[...], rows=[[...]])."""
    out = {}
    path = os.path.join(RAW, f"hepdata_ins{rid}_csv.tar.gz")
    with tarfile.open(path, "r:*") as tf:
        for m in tf.getmembers():
            if not m.isfile() or not m.name.endswith(".csv"):
                continue
            name = os.path.basename(m.name)[:-4]
            text = tf.extractfile(m).read().decode("utf-8")
            blocks, cur = [], None
            desc = ""
            for line in text.splitlines():
                if line.startswith("#: description:"):
                    desc = line[len("#: description:"):].strip()
                if line.startswith("#:"):
                    if cur is None or cur.get("header"):
                        cur = {"meta": [], "header": None, "rows": [], "desc": desc}
                        blocks.append(cur)
                    cur["meta"].append(line[2:].strip())
                elif line.strip() == "":
                    continue
                else:
                    row = next(csv.reader([line]))
                    if cur is None:
                        cur = {"meta": [], "header": None, "rows": [], "desc": desc}
                        blocks.append(cur)
                    if cur["header"] is None:
                        cur["header"] = row
                    else:
                        cur["rows"].append(row)
            for b in blocks:
                b["desc"] = desc
            out[name] = [b for b in blocks if b["header"]]
    return out


def meta(block, key):
    for raw in block["meta"]:
        if raw.startswith(key + ","):
            return raw[len(key) + 1:].strip(",").strip()
    return ""


def write(name, source_line, header, rows):
    p = os.path.join(OUT, name)
    buf = io.StringIO()
    buf.write("# source: " + source_line + "\n")
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(header)
    for r in rows:
        w.writerow(r)
    with open(p, "w", encoding="utf-8", newline="") as f:
        f.write(buf.getvalue())
    print(f"{name}: {len(rows)} rows")


# =============== TOTAL CROSS SECTIONS ===============
t = hep_tables(68771)
b2 = t["Table2"][0]
b5 = t["Table5"][0]
b6 = t["Table6"][0]
rows = []
assert len(b2["rows"]) == len(b5["rows"])
for r2, r5 in zip(b2["rows"], b5["rows"]):
    assert r2[3] == r5[1] and r2[4] == r5[2], (r2, r5)
    rows.append([r2[0], r2[1], r2[2], r5[0], r2[3], r2[4], "measured", "Table 2 (P) and Table 5 (EKIN), same points"])
for r6 in b6["rows"]:
    rows.append(["", "", "", r6[0], r6[1], r6[2], "authors' quadratic interpolation (HEPData description: QUADRATIC INTERPOLATION.)", "Table 6"])
write("carter1971_CERN_piplus_p_total_xsec.csv",
      "A.A. Carter, J.R. Williams, D.V. Bugg, P.J. Bussey, D.R. Dance, Nucl. Phys. B 26 (1971) 445, doi:10.1016/0550-3213(71)90188-X; "
      "numbers from HEPData ins68771 (doi:10.17182/hepdata.21874.v1) Tables 2, 5, 6, file raw/hepdata_ins68771_csv.tar.gz. "
      "Entry note: QUOTED ERRORS INCLUDE STATISTICAL AND SYSTEMATIC EFFECTS. Reaction keyword PI+ P --> X.",
      ["p_beam_MeV_per_c", "p_beam_low_MeV_per_c", "p_beam_high_MeV_per_c", "T_pi_GeV_as_given_in_HEPData",
       "sigma_total_mb", "uncertainty_mb", "kind", "hepdata_table"], rows)

t = hep_tables(73938)
rows = []
for b in t["Table1"]:
    if "PI+ P" in meta(b, "RE"):
        sysnote = meta(b, "SYS")
        for r in b["rows"]:
            p = float(r[0])
            if p <= 476.0:
                rows.append([r[0], r[1], r[2], fmt(T_from_p(p), 1)])
write("davidson1972_LBL_piplus_p_total_xsec.csv",
      "D. Davidson et al., Phys. Rev. D 6 (1972) 1199, doi:10.1103/PhysRevD.6.1199; HEPData ins73938 (doi:10.17182/hepdata.22266.v1) Table 1, "
      "pi+ p block, rows 415 to 475 MeV/c only (rows 495 to 870 MeV/c are outside the 100-350 MeV scope and not transcribed). "
      "Entry note: CORRECTIONS FOR MUON CONTAMINATION AND FOR COULOMB EFFECTS ARE INCLUDED WITH STATISTICS IN THE QUOTED ERRORS. "
      "T_pi_MeV_computed = sqrt(p^2+m^2)-m with m = 139.57039 MeV (PDG 2025), IMPORT local special relativity, computed by this agent.",
      ["p_beam_MeV_per_c", "sigma_total_mb", "uncertainty_mb", "T_pi_MeV_computed"], rows)

# Mukhin 1957 TCS and Homa 1954 integrated cross section
t = hep_tables(1388439)
rows = [[r[0], r[1], r[2], r[3], r[4], fmt(T_from_p(float(r[0])), 1)] for r in t["Table1"][0]["rows"]]
write("mukhin1957_Dubna_piplus_p_total_xsec.csv",
      "A.I. Mukhin, E.B. Ozerov, B. Pontecorvo, Sov. Phys. JETP 4 (1957) 237; HEPData ins1388439 (doi:10.17182/hepdata.1187.v1) Table 1 "
      "(Kelly compilation; Kelly comment: 'TCS AT 353,385,AND 424 MEV/C'; Lovelace71 comment: '353 MEV/C TCS IN CONFLICT WITH BUGG 71'). "
      "T_pi_MeV_computed as in the other files (IMPORT local special relativity, this agent).",
      ["p_beam_MeV_per_c", "p_beam_low_MeV_per_c", "p_beam_high_MeV_per_c", "sigma_mb", "uncertainty_mb", "T_pi_MeV_computed"], rows)

t = hep_tables(944934)
rows = [[r[0], r[1], r[2], r[3], r[4], f"{float(r[3]) / 1e-27:.0f}", f"{float(r[4]) / 1e-27:.0f}"] for r in t["Table1"][0]["rows"]]
write("homa1954_Nevis_emulsion_piplus_p_integrated_xsec.csv",
      "G. Homa, G. Goldhaber, L.M. Lederman, Phys. Rev. 93 (1954) 554, doi:10.1103/PhysRev.93.554; HEPData ins944934 "
      "(doi:10.17182/hepdata.26417.v1) Table 1 (reaction keyword PI+ P --> X; observable SIG). Description: 'Due to flux, scanning "
      "efficiency, doubtful and background events, and thesmall uncertainty in the density of hydrogen in the emulsion'. "
      "mb columns computed by this agent (1 mb = 1e-27 cm^2).",
      ["T_pi_MeV", "T_pi_low_MeV", "T_pi_high_MeV", "sigma_cm2", "uncertainty_cm2", "sigma_mb_computed", "uncertainty_mb_computed"], rows)

# Sadler 1987 integrated elastic and Legendre coefficients
t = hep_tables(250023)
rows = []
for b in t["Table23"]:
    if "PI+ P" in meta(b, "RE"):
        for r in b["rows"]:
            rows.append([r[0], r[1], r[2], fmt(T_from_p(float(r[0])), 1)])
write("sadler1987_LAMPF_piplus_p_integrated_elastic_xsec.csv",
      "M.E. Sadler et al., Phys. Rev. D 35 (1987) 2718, doi:10.1103/PhysRevD.35.2718; HEPData ins250023 (doi:10.17182/hepdata.23362.v1) "
      "Table 23, description 'Total elastic cross sections.', pi+ p block (all 10 momenta kept; 378 to 471 MeV/c are in scope). "
      "T_pi_MeV_computed: this agent, IMPORT local special relativity.",
      ["p_beam_MeV_per_c", "sigma_elastic_integrated_mb", "uncertainty_mb", "T_pi_MeV_computed"], rows)
rows = []
for b in t["Table21"]:
    L = b["header"][1]
    for r in b["rows"]:
        rows.append([r[0], fmt(T_from_p(float(r[0])), 1), L, r[1], r[2]])
write("sadler1987_LAMPF_piplus_p_legendre_coefficients.csv",
      "M.E. Sadler et al., Phys. Rev. D 35 (1987) 2718; HEPData ins250023 Table 21, description 'Legendre polynomials of fit to corrected data.' "
      "(source wording, quoted). Units not printed in the record; 4*pi*LEG(L=0) reproduces Table 23 in mb (check by this agent), so the "
      "coefficients are read as mb/sr. '-' = no value printed. The L=1 row is the cos(theta) term. T_pi_MeV_computed: this agent, IMPORT local SR.",
      ["p_beam_MeV_per_c", "T_pi_MeV_computed", "legendre_order", "coefficient_as_printed", "uncertainty"], rows)

# SAID listings
def said_parse(path):
    txt = open(path, encoding="latin-1").read()
    lines = txt.splitlines()
    sets, cur = [], None
    i = 0
    hdr = re.compile(r"^\s*(\d+)\s+PI\+P\s+(\S+)\s+at\s+([\d.]+)\s+Mev")
    while i < len(lines):
        ln = lines[i]
        m = hdr.match(ln)
        if m:
            ref = lines[i + 1].split("Chi,M=")[0]
            mm = re.match(r"^\s*(\S+\(\d+\)\S*(?:\s\d)?)\s+(\S+)\s+(.*?)\s*$", ref)
            code, lab, refl = mm.group(1), mm.group(2), mm.group(3)
            cur = {"n": int(m.group(1)), "obs": m.group(2), "T": m.group(3), "code": code + " | " + lab, "ref": refl, "NE": "", "pts": []}
            sets.append(cur)
            i += 2
            continue
        if cur is not None:
            if ln.strip().startswith("N,NE,Nchi="):
                parts = ln.split("=")[1].split()
                cur["NE"] = parts[1]
            else:
                parts = ln.split()
                if len(parts) >= 4 and re.match(r"^-?[\d.]+$", parts[0]) and "E" in parts[2]:
                    cur["pts"].append((parts[0], parts[2], parts[3]))
        i += 1
    return sets


def said_num(s):
    v = float(s)
    return repr(round(v, 10)) if abs(v) >= 1e-4 or v == 0 else s


SETS = []


def said_rows(sets, obs):
    rows = []
    for k, s in enumerate(sets, 1):
        SETS.append([obs, k, s["T"], s["code"], s["ref"], s["NE"], len(s["pts"])])
        for a, ox, er in s["pts"]:
            flag = "flagged" if er.startswith("-") else ""
            rows.append([s["T"], k, a, said_num(ox), said_num(er), flag])
    return rows


SAID_NOTE = ("Transcribed per point: A (c.m. angle), Obsx (the experimental value) and Err; a negative Err is printed by SAID for a "
             "flagged point (column flag). Obs (the WI08 solution value), Dchi and the renormalization N set by the solution are SAID outputs and were not transcribed. "
             "Fortran E-notation written as plain decimals (same values). Set codes, labs, references and NE (normalization uncertainty) as printed: "
             "said_WI08_listing_sets.csv.")
sgt = said_parse(os.path.join(RAW, "said_go5pin_PIPP_SGT_100-350MeV.html"))
write("said_WI08_database_piplus_p_total_xsec_100-350MeV.csv",
      "GWU SAID pi-N database, View Database Entries, solution WI08, reaction PI+P, observable SGT, Tlab 100 to 350 MeV, "
      "https://gwdac.phys.gwu.edu/cgi-bin/go5pin?sl=Now&rt=1&ot=SGT&Tl=100&Tu=-350&Yl=1950&Yu=2050&jpeg=n (raw/said_go5pin_PIPP_SGT_100-350MeV.html, "
      "accessed 2026-11-30). " + SAID_NOTE,
      ["T_pi_MeV", "said_set", "angle_cm_deg", "sigma_total_mb", "uncertainty_mb", "flag"], said_rows(sgt, "SGT"))

pol = said_parse(os.path.join(RAW, "said_go5pin_PIPP_P_100-350MeV.html"))
write("said_WI08_database_piplus_p_P_100-350MeV.csv",
      "GWU SAID pi-N database, solution WI08, reaction PI+P, observable P, Tlab 100 to 350 MeV, "
      "https://gwdac.phys.gwu.edu/cgi-bin/go5pin?sl=Now&rt=1&ot=P&Tl=100&Tu=-350&Yl=1950&Yu=2050&jpeg=n (raw/said_go5pin_PIPP_P_100-350MeV.html, "
      "accessed 2026-11-30). " + SAID_NOTE,
      ["T_pi_MeV", "said_set", "angle_cm_deg", "P_value", "uncertainty", "flag"], said_rows(pol, "P"))

arow = said_rows(said_parse(os.path.join(RAW, "said_go5pin_PIPP_A_100-350MeV.html")), "A")
rrow = said_rows(said_parse(os.path.join(RAW, "said_go5pin_PIPP_R_100-350MeV.html")), "R")
write("said_WI08_database_piplus_p_A_R_100-350MeV.csv",
      "GWU SAID pi-N database, solution WI08, reaction PI+P, observables A and R, Tlab 100 to 350 MeV (raw/said_go5pin_PIPP_A_100-350MeV.html and "
      "raw/said_go5pin_PIPP_R_100-350MeV.html, accessed 2026-11-30). " + SAID_NOTE,
      ["observable", "T_pi_MeV", "said_set", "angle_cm_deg", "value", "uncertainty", "flag"],
      [["A"] + r for r in arow] + [["R"] + r for r in rrow])
write("said_WI08_listing_sets.csv",
      "The set headers of the four SAID listings above (SGT, P, A, R), as printed: set number within its listing, Tlab, the code column "
      "(reference code, SAID flag digit or letters) and lab, the reference text, NE (printed only for some sets), and the number of points.",
      ["listing", "said_set", "T_pi_MeV", "code_and_lab_as_printed", "reference_as_printed", "NE_as_printed", "n_points"], SETS)

# =============== POLARIZATION, HEPData ===============
t = hep_tables(288842)
rows = []
for tn in ["Table1", "Table2", "Table3", "Table4", "Table5"]:
    for b in t[tn]:
        if "PI+ P" not in meta(b, "RE"):
            continue
        T = meta(b, "EKIN [MeV]")
        for r in b["rows"]:
            rows.append([T, r[0], r[1], r[2], tn])
write("sevior1989_TRIUMF_piplus_p_Ay.csv",
      "M.E. Sevior et al., Phys. Rev. C 40 (1989) 2780, doi:10.1103/PhysRevC.40.2780; HEPData ins288842 (doi:10.17182/hepdata.26219.v1) "
      "Tables 1-5 (pi+ p). Entry note: 'Errors contain statistical and systematic uncertainties combined quadratically.' Polarized proton target.",
      ["T_pi_MeV", "angle_cm_deg", "analysing_power", "uncertainty", "hepdata_table"], rows)

t = hep_tables(483008)
rows = []
for k in range(1, 19):
    tn = f"Table{k}"
    for b in t.get(tn, []):
        if "PI+ P" not in meta(b, "RE"):
            continue
        T = meta(b, "EKIN [MeV]")
        for r in b["rows"]:
            rows.append([T, r[0], r[1], r[2], r[4], tn])
write("hofman1998_TRIUMF_CHAOS_piplus_p_Ay.csv",
      "G.J. Hofman et al., Phys. Rev. C 58 (1998) 3484, doi:10.1103/PhysRevC.58.3484; HEPData ins483008 (doi:10.17182/hepdata.25722.v1), "
      "pi+ p tables 1, 2, 5-16. Column additional_overall_systematic = the entry's 'Additional overall systematic error'. Table descriptions "
      "as printed: Tables 1 and 2 'The data were collected in the conventional mode and may be independently floated within the systematic error.'; "
      "Tables 5-9 'This is the first group of data taken at the same target polarization. The data should not be floated independently from others "
      "from table 2.'; Tables 10-16 'This is the second group of data taken at the same target polarization. The data should not be floated "
      "independently from others in table 3.' (table numbers inside the quotes as printed).",
      ["T_pi_MeV", "angle_cm_deg", "analysing_power", "uncertainty", "additional_overall_systematic", "hepdata_table"], rows)

t = hep_tables(103210)
b = t["Table1"][0]
write("amsler1975_SIN_piplus_p_P_236MeV.csv",
      "C. Amsler et al., Phys. Lett. B 57 (1975) 289, doi:10.1016/0370-2693(75)90078-7; HEPData ins103210 (doi:10.17182/hepdata.27848.v1) "
      "Table 1. Entry: 'SIN, POLARIZED PROTON TARGET'; abstract: butanol polarized proton target. SYS note: 'QUOTED ERRORS ARE THE QUADRATIC "
      "SUM OF CONTRIBUTIONS FROM STATISTICS (DOMINANT), TARGET POLARIZATION AND BACKGROUND SUBTRACTION'. Angle column printed as THETA [DEG] "
      "(frame not printed; the abstract says c.m.).",
      ["T_pi_MeV", "angle_deg_as_printed", "P", "uncertainty"], [[meta(b, "EKIN [MeV]")] + r[:3] for r in b["rows"]])

t = hep_tables(1408359)
b = t["Table1"][0]
write("bekrenev1982_LNPI_piplus_p_P_335MeV.csv",
      "V.S. Bekrenev et al., JETP Lett. 35 (1982) 148; HEPData ins1408359 (doi:10.17182/hepdata.70446.v1) Table 1 (335 MeV). Tables 2-7 "
      "(370, 410, 510, 530, 560, 580 MeV) are outside the 100-350 MeV scope and not transcribed. Angle column printed as COS(THETA) "
      "(frame not printed). angle_deg_computed = arccos, this agent.",
      ["T_pi_MeV", "cos_theta_as_printed", "angle_deg_computed", "P_A", "uncertainty", "sys_as_printed"],
      [[meta(b, "EKIN [MeV]"), r[0], fmt(math.degrees(math.acos(float(r[0]))), 2), r[1], r[2], r[4]] for r in b["rows"]])

t = hep_tables(303404)
b1 = t["Table1"][0]
write("bosshard1990_PSI_piplus_p_Ay_298MeV.csv",
      "A. Bosshard et al., Phys. Rev. Lett. 64 (1990) 2619, doi:10.1103/PhysRevLett.64.2619; HEPData ins303404 (doi:10.17182/hepdata.22827.v1) "
      "Table 1 (reaction PI+ P --> PI+ P, polarized target). Data abstract: 'Numerical values supplied by A Bosshard.' Bosshard et al. PRD 44 (1991) "
      "1962 abstract: 'As a by-product, the analyzing power for elastic pi+p scattering at 415 MeV/c was also measured.'",
      ["T_pi_MeV", "angle_cm_deg", "analysing_power", "uncertainty"], [[meta(b1, "EKIN(P=1) [MeV]")] + r[:3] for r in b1["rows"]])

t = hep_tables(44312)
b = t["Table1"][0]
write("foote1960_Bevatron_piplus_p_recoil_proton_P_310MeV.csv",
      "J.H. Foote, thesis UCRL-9191 (1960); Phys. Rev. 122 (1961) 948; HEPData ins44312 (doi:10.17182/hepdata.18619.v1) Table 1 (Kelly "
      "compilation: 'PI+ P POL AT 4 ANGLES AT 427 MEV/C. DONE AT THE BEVATRON USING SCINTILLATION COUNTER TELESCOPES IN COINCIDENCE TO DETECT "
      "SCATTERED PIONS AND RECOIL PROTONS RESCATTERED IN A CARBON ANALYZING TARGET.'). Beam momentum as printed: '427.4 +- 3.2 (HW= 9.5)'.",
      ["p_beam_as_printed", "cos_theta_as_printed", "angle_deg_computed", "P", "stat_uncertainty", "sys_as_printed"],
      [["427.4 +- 3.2 (HW= 9.5)", r[0], fmt(math.degrees(math.acos(float(r[0]))), 2), r[1], r[2], r[4]] for r in b["rows"]])

t = hep_tables(1096726)
b = t["Table1"][0]
write("grigorev1960_piplus_p_recoil_proton_P_307MeV.csv",
      "E.L. Grigor'ev, N.A. Mitin, Sov. Phys. JETP 10 (1960) 295; HEPData ins1096726 (doi:10.17182/hepdata.12.v1) Table 1. Kelly compilation: "
      "'PI+ P POL AT 424 MEV/C AND THETA=140 DEG FROM 545 ELASTIC RESCATTERING EVENTS AT INP. PIONS WERE SCATTERED IN LIQUID HYDROGEN TARGET AND "
      "RECOIL PROTONS SCATTERED IN EMULSION.' Beam momentum as printed: '424.2 +- 5.3 (HW= -1.0)'.",
      ["p_beam_as_printed", "cos_theta_as_printed", "angle_deg_computed", "P", "uncertainty"],
      [["424.2 +- 5.3 (HW= -1.0)", r[0], fmt(math.degrees(math.acos(float(r[0]))), 2), r[1], r[2]] for r in b["rows"]])

t = hep_tables(362062)
rows = []
for tn in ["Table6", "Table7"]:
    for b in t[tn]:
        if "PI+ P" not in meta(b, "RE"):
            continue
        q = b["header"][3]
        name = {"POL.POL(NAME=DSL)": "A (coded DSL)", "POL.POL(NAME=DSS)": "R (coded DSS)", "BETA [DEGREES]": "beta_deg (spin-rotation angle)"}[q]
        p = meta(b, "PLAB [MeV]").strip(",")
        for r in b["rows"]:
            rows.append([p, fmt(T_from_p(float(p)), 1), name, r[0], r[1], r[2], fmt(math.degrees(math.acos(float(r[0]))), 2), r[3], r[4], tn])
write("supek1993_LAMPF_piplus_p_A_R_beta.csv",
      "I. Supek et al., Phys. Rev. D 47 (1993) 1762, doi:10.1103/PhysRevD.47.1762; HEPData ins362062 (doi:10.17182/hepdata.22623.v1) Tables 6 "
      "(427 MeV/c) and 7 (471 MeV/c), pi+ p. Data abstract: 'spin rotation parameters A and R, coded here as DSL and DSS respectively'. "
      "Tables 8-10 (547, 625, 657 MeV/c) outside scope, not transcribed. T and angle_deg computed by this agent (IMPORT local SR for T).",
      ["p_beam_MeV_per_c", "T_pi_MeV_computed", "quantity", "cos_theta_cm", "cos_low", "cos_high", "angle_cm_deg_computed", "value", "uncertainty", "hepdata_table"],
      rows)

# =============== OTHER FINAL STATES ===============
t = hep_tables(364198)
b = t["Table1"][0]
write("sevior1993_TRIUMF_piplus_p_to_piplus_piplus_n.csv",
      "M.E. Sevior et al., Phys. Rev. D 48 (1993) 3987, doi:10.1103/PhysRevD.48.3987; HEPData ins364198 (doi:10.17182/hepdata.22551.v1) Table 1.",
      ["T_pi_MeV", "sigma_microbarn", "stat_uncertainty", "sys_uncertainty"], [[r[0], r[1], r[2], r[4]] for r in b["rows"]])

t = hep_tables(297700)
b = t["Table1"][0]
write("kernel1990_CERN_OMICRON_piplus_p_to_piplus_piplus_n.csv",
      "G. Kernel et al., Z. Phys. C 48 (1990) 201, doi:10.1007/BF01554466; HEPData ins297700 (doi:10.17182/hepdata.15134.v1) Table 1; "
      "data abstract: 'CERN-SC ... OMICRON spectrometer. Numerical values of the cross section supplied by P. Krizan.' The column "
      "'EKIN (P=3 4 5, RF=CM)' is printed by the source (kinetic energy of the three final particles in the c.m. frame; a quantity "
      "computed with special-relativity kinematics, IMPORT). T_pi_MeV_computed: this agent.",
      ["p_beam_MeV_per_c", "final_state_cm_kinetic_energy_MeV_as_printed", "sigma_microbarn", "stat_uncertainty", "sys_uncertainty", "T_pi_MeV_computed"],
      [[r[0], r[1], r[2], r[3], r[5], fmt(T_from_p(float(r[0])), 1)] for r in b["rows"]])

t = hep_tables(483005)
b = t["Table1"][0]
write("kermani1998_TRIUMF_CHAOS_piplus_p_to_piplus_piplus_n.csv",
      "M. Kermani et al. (CHAOS), Phys. Rev. C 58 (1998) 3419, doi:10.1103/PhysRevC.58.3419; HEPData ins483005 (doi:10.17182/hepdata.25726.v1) "
      "Table 1, description: 'Total cross sections were obtained by integrating the differential cross section over all three variables: "
      "M(pi,pi)**2, t, Cos(Theta(pi)).' T_pi_MeV_computed: this agent (IMPORT local SR).",
      ["p_beam_MeV_per_c", "p_beam_low", "p_beam_high", "sigma_microbarn", "stat_uncertainty", "sys_uncertainty", "T_pi_MeV_computed"],
      [[r[0], r[1], r[2], r[3], r[4], r[6], fmt(T_from_p(float(r[0])), 1)] for r in b["rows"]])

t = hep_tables(364090)
b = t["Table1"][0]
write("pocanic1994_LAMPF_piplus_p_to_piplus_pi0_p.csv",
      "D. Pocanic et al., Phys. Rev. Lett. 72 (1994) 1156, doi:10.1103/PhysRevLett.72.1156; HEPData ins364090 (doi:10.17182/hepdata.19682.v1) "
      "Table 1, reaction PI+ P --> PI+ PI0 P. (The INSPIRE/HEPData abstract text prints 'pi+p -> pi+pi-p'; the title, reaction keyword and "
      "data abstract say pi+ pi0 p.)",
      ["T_pi_MeV", "T_pi_low_MeV", "T_pi_high_MeV", "sigma_microbarn", "uncertainty"], [r[:5] for r in b["rows"]])

t = hep_tables(268867)
rows = []
for tn in ["Table1", "Table2"]:
    for b in t[tn]:
        th = meta(b, "THETA(P=3,RF=LAB) [DEGREES]").strip(",")
        for r in b["rows"]:
            rows.append(["299.0", th, r[0], r[1], r[2], r[3], r[4], tn])
write("meyer1988_SIN_piplus_p_to_piplus_p_gamma_299MeV.csv",
      "C.A. Meyer et al., Phys. Rev. D 38 (1988) 754, doi:10.1103/PhysRevD.38.754; HEPData ins268867 (doi:10.17182/hepdata.23271.v1) Tables 1-2. "
      "Observable D5(SIG)/D(OMEGA(pi,LAB))/D(OMEGA(gamma,LAB))/D(E(gamma,LAB)) in NB/SR**2/MEV. Abstract: photons at theta_lab = 241 +- 10 deg, "
      "pions 55-95 deg lab, coplanar; data abstract: 'Photons are detected in 15.4 rad length NaI(Tl) array.' Table descriptions: none provided. "
      "'-' = no value printed.",
      ["T_pi_MeV", "pion_theta_lab_deg_range", "E_gamma_lab_MeV", "E_gamma_low", "E_gamma_high", "d5sigma_nb_per_sr2_per_MeV", "uncertainty", "hepdata_table"],
      rows)

t = hep_tables(303404)
b2 = t["Table2"][0]
write("bosshard1990_PSI_piplus_p_gamma_asymmetry_298MeV.csv",
      "A. Bosshard et al., Phys. Rev. Lett. 64 (1990) 2619; HEPData ins303404 Table 2 (reaction PI+ P --> PI+ P GAMMA, polarized target; "
      "POL(NAME=ANALYSING POWER) against photon energy E(P=5) [MEV]). Data abstract: 'Numerical values supplied by A Bosshard.'",
      ["T_pi_MeV", "E_gamma_MeV", "analysing_power", "uncertainty"], [[meta(b2, "EKIN(P=1) [MeV]")] + r[:3] for r in b2["rows"]])

# =============== THRESHOLDS (computed, IMPORT) ===============
def thr(final_sum):
    s = final_sum ** 2
    E = (s - M_PIC ** 2 - M_P ** 2) / (2 * M_P)
    return E - M_PIC, math.sqrt(E * E - M_PIC ** 2)

rows = []
for name, fs, parts in [("pi+ p -> pi+ pi0 p", M_PIC + M_PI0 + M_P, "139.57039 + 134.9768 + 938.27208816"),
                        ("pi+ p -> pi+ pi+ n", 2 * M_PIC + M_N, "2 x 139.57039 + 939.56542052")]:
    T, p = thr(fs)
    rows.append([name, f"{fs:.5f}", parts, f"{T:.2f}", f"{p:.2f}"])
rows.append(["pi+ p -> pi+ p gamma", "", "photon energy can be arbitrarily small; no threshold in beam energy", "0", "0"])
write("thresholds_computed.csv",
      "Computed by this agent, not published numbers. IMPORT: local special relativity (s = m_pi^2 + m_p^2 + 2 m_p E_pi; threshold at sqrt(s) = "
      "sum of final rest energies) and PDG 2025 rest energies (raw/pdg2025_listing_*.pdf).",
      ["reaction", "sum_of_final_rest_energies_MeV", "rest_energies_used_MeV", "threshold_T_pi_MeV_computed", "threshold_p_pi_MeV_per_c_computed"], rows)

# =============== FORWARD / BACKWARD readings (selected from III-delta files) ===============
def readcsv(name):
    with open(os.path.join(OLD, name), encoding="utf-8") as f:
        return list(csv.DictReader(f))

fb = []
pav = [r for r in readcsv("pavan2001_TRIUMF_piplus_p_dsdo.csv") if r["target"] == "LH2" and r["dsigma_dOmega_cm_mb_per_sr"]]
for T in sorted({r["T_pi_MeV"] for r in pav}, key=float):
    rr = [r for r in pav if r["T_pi_MeV"] == T]
    f = min(rr, key=lambda r: float(r["angle_cm_deg"]))
    tf = float(f["angle_cm_deg"])
    cand = [r for r in rr if float(r["angle_cm_deg"]) > 90]
    b = min(cand, key=lambda r: abs(float(r["angle_cm_deg"]) - (180 - tf)))
    fb.append(["Pavan 2001 (LH2), pavan2001_TRIUMF_piplus_p_dsdo.csv", T, "", f["angle_cm_deg"], f["dsigma_dOmega_cm_mb_per_sr"], f["point_uncertainty_mb_per_sr"],
               b["angle_cm_deg"], b["dsigma_dOmega_cm_mb_per_sr"], b["point_uncertainty_mb_per_sr"],
               f"{float(f['dsigma_dOmega_cm_mb_per_sr']) / float(b['dsigma_dOmega_cm_mb_per_sr']):.3f}"])
homa = readcsv("homa1954_Nevis_emulsion_piplus_p_dsdo.csv")
for T in ["151.0", "168.0", "188.0"]:
    f = [r for r in homa if r["T_pi_MeV"] == T and r["angle_cm_bin_low_deg"] == "8"][0]
    b = [r for r in homa if r["T_pi_MeV"] == T and r["angle_cm_bin_low_deg"] == "150"][0]
    fb.append(["Homa 1954 (emulsion), homa1954_Nevis_emulsion_piplus_p_dsdo.csv", T, "", "8-30 (bin)", f["dsigma_dOmega_cm_mb_per_sr_computed"], f["uncertainty_mb_per_sr_computed"],
               "150-180 (bin)", b["dsigma_dOmega_cm_mb_per_sr_computed"], b["uncertainty_mb_per_sr_computed"],
               f"{float(f['dsigma_dOmega_cm_mb_per_sr_computed']) / float(b['dsigma_dOmega_cm_mb_per_sr_computed']):.3f}"])
for name, src, pcol, acol, vcol, ucol in [
        ("Mukhin 1957", "mukhin1957_Dubna_piplus_p_dsdo.csv", "p_beam_MeV_per_c", "angle_cm_deg_computed_from_cos", "dsigma_dOmega_cm_mb_per_sr", "point_uncertainty_mb_per_sr_includes_known_systematics"),
        ("Rogers 1962", "rogers1962_Bevatron_piplus_p_dsdo_310MeV.csv", "p_beam_MeV_per_c", "angle_cm_deg_computed_from_cos", "dsigma_dOmega_cm_mb_per_sr", "stat_uncertainty_mb_per_sr")]:
    data = readcsv(src)
    for p in sorted({r[pcol] for r in data}, key=float):
        rr = [r for r in data if r[pcol] == p]
        f = min(rr, key=lambda r: float(r[acol]))
        tf = float(f[acol])
        b = min([r for r in rr if float(r[acol]) > 90], key=lambda r: abs(float(r[acol]) - (180 - tf)))
        fb.append([f"{name}, {src}", fmt(T_from_p(float(p)), 1) + " (computed from p)", p, f[acol], f[vcol], f[ucol], b[acol], b[vcol], b[ucol],
                   f"{float(f[vcol]) / float(b[vcol]):.3f}"])
write("forward_backward_readings_selected.csv",
      "Selected by this agent from the III-delta CSV files (hash-checked; ..\\III-delta\\MANIFEST.txt). For each energy: the most forward "
      "angle measured and the measured backward angle closest to its mirror (180 - forward). Values copied unchanged; the ratio column is "
      "arithmetic by this agent (no model). Point uncertainties only; normalization uncertainties cancel in the ratio within one set.",
      ["source_file", "T_pi_MeV", "p_beam_MeV_per_c", "forward_angle_cm_deg", "forward_dsdo_mb_per_sr", "forward_unc",
       "backward_angle_cm_deg", "backward_dsdo_mb_per_sr", "backward_unc", "ratio_forward_over_backward_computed"], fb)

# =============== INELASTIC vs TOTAL (computed pairing) ===============
tot = []
for r in hep_tables(68771)["Table5"][0]["rows"]:
    tot.append((float(r[0]) * 1000.0, r[1], r[2], "Carter 1971 (measured, Table 5)"))
for b in hep_tables(73938)["Table1"]:
    if "PI+ P" not in meta(b, "RE"):
        continue
    for x in b["rows"]:
        Tx = T_from_p(float(x[0]))
        if Tx < 360:
            tot.append((Tx, x[1], x[2], "Davidson 1972"))
pairs = []
inel = []
for r in hep_tables(364198)["Table1"][0]["rows"]:
    inel.append(("pi+ pi+ n", "Sevior 1993", float(r[0]), r[1], r[2], r[4]))
for r in hep_tables(297700)["Table1"][0]["rows"]:
    inel.append(("pi+ pi+ n", "Kernel 1990", T_from_p(float(r[0])), r[2], r[3], r[5]))
for r in hep_tables(483005)["Table1"][0]["rows"]:
    inel.append(("pi+ pi+ n", "Kermani 1998", T_from_p(float(r[0])), r[3], r[4], r[6]))
for r in hep_tables(364090)["Table1"][0]["rows"]:
    inel.append(("pi+ pi0 p", "Pocanic 1994", float(r[0]), r[3], r[4], ""))
for ch, src, T, s, st, sy in inel:
    near = min(tot, key=lambda x: abs(x[0] - T))
    ratio = float(s) * 1e-3 / float(near[1])
    pairs.append([ch, src, fmt(T, 1), s, st, sy, near[3], fmt(near[0], 1), near[1], near[2], f"{ratio:.2e}"])
write("inelastic_vs_total_computed.csv",
      "Computed by this agent: each published pion-production cross section (microbarn) set beside the published pi+ p total cross section "
      "(transmission, mb) measured at the nearest beam energy (Carter 1971 Table 5 or Davidson 1972). No interpolation. Beam energies from "
      "momenta use local special relativity (IMPORT). The ratio is arithmetic only.",
      ["final_state", "source", "T_pi_MeV", "sigma_microbarn", "stat_or_total_unc", "sys_unc", "total_xsec_source", "total_xsec_T_pi_MeV",
       "sigma_total_mb", "total_unc_mb", "ratio_computed"], pairs)
print("done")
