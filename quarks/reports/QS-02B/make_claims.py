# -*- coding: utf-8 -*-
"""QS-02B: write quarks/reports/claims.json (the atoms, the claims, the frozen targets and the claim-to-source map)
and quarks/reports/QS-02B/coverage.json (the checks of this unit).

Not physics: the register in data form. The atoms and claims below transcribe the Lean docstrings of
quarks/Quarks/Core/Premises.lean and quarks/Quarks/Up/Targets/*.lean; the map transcribes III-up.md's own
claim, test, obligation, section, gap, premise and law IDs. The script adds the sha256 of each target's
canonical statement and body as quarks/tools/ReadDeps.lean wrote them (deps.json), and checks:
  C1  every Quarks.Core.H declaration is a registered atom and every atom is a declaration;
  C2  every target declaration is frozen, every claim's target exists, every h_head is an atom;
  C3  each claim's h_heads lie in its step unit's codes (contract.json), with QS-05's UP limited to UP-N1 and
      QS-08's IN to the atoms named here for contract edition 3;
  C4  every source ID of III-up.md's register, tests, obligations, end states, gaps, premises and laws appears
      in the map;
  C5  the seven domains are distinct and each space step's targets use only their own space's types, the
      registered ports and the common names (the guard's G8 rechecks this on the elaborated declarations).
Run: python -I -B quarks/reports/QS-02B/make_claims.py  (from the patterns project root)
"""
import hashlib
import json
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
Q = os.path.join(ROOT, "quarks")
H = "Quarks.Core.H."
T = "Quarks.Up.Targets."

# ---------------------------------------------------------------------------------------------- atoms
# (Lean name, source atom ID, code, rule-7 label, source, flavour for ROW)
ATOMS = [
    ("EL_P1", "Electric P1", "EL", "UNTRACED", "I-q.md section 3, OPL-0374; III-up.md section 3"),
    ("EL_P2", "Electric P2", "EL", "UNTRACED", "I-q.md section 3, OPL-0375; III-up.md section 3"),
    ("EL_P3", "Electric P3", "EL", "UNTRACED", "I-q.md section 3, OPL-0146; III-up.md section 3"),
    ("EL_P4", "Electric P4", "EL", "UNTRACED", "I-q.md section 3, OPL-0147; III-up.md section 3"),
    ("EL_P5", "Electric P5", "EL", "UNTRACED", "I-q.md section 3, OPL-0148; III-up.md section 3"),
    ("EL_P6", "Electric P6", "EL", "UNTRACED", "I-q.md section 3, OPL-0149; III-up.md section 3"),
    ("CU_P11", "CU-P11", "EL", "UNTRACED", "I-q.md section 3, OPL-0237/0239; III-up.md sections III-14 and 3"),
    ("CU_P02_P13", "CU-P02/CU-P13", "EL", "IMPORT", "I-q.md section 3, OPL-0238/0468; III-up.md section 3"),
    ("CC_P01", "CC-P01", "CO", "UNTRACED", "I-col.md section 3, OPL-0376; III-up.md section 3"),
    ("CC_P02", "CC-P02", "CO", "UNTRACED", "I-col.md section 3, OPL-0160; III-up.md section 3"),
    ("CC_P03", "CC-P03", "CO", "UNTRACED", "I-col.md section 3, OPL-0161; III-up.md section 3"),
    ("CC_P04", "CC-P04", "CO", "UNTRACED", "I-col.md section 3, OPL-0162; III-up.md section 3"),
    ("CC_P05", "CC-P05", "CO", "UNTRACED", "I-col.md section 3, OPL-0163-0164; III-up.md sections III-14 and 3"),
    ("FL_P1", "Flavour P1", "FL", "UNTRACED", "I-fl.md section 3, OPL-0377; III-up.md section 3"),
    ("FL_P2", "Flavour P2", "FL", "UNTRACED", "I-fl.md section 3, OPL-0170; III-up.md section 3"),
    ("FL_P3", "Flavour P3", "FL", "UNTRACED", "I-fl.md section 3, OPL-0171; III-up.md section 3"),
    ("FL_P4", "Flavour P4", "FL", "UNTRACED", "I-fl.md section 3, OPL-0172; III-up.md section 3"),
    ("FL_P5", "Flavour P5", "FL", "UNTRACED", "I-fl.md section 3, OPL-0173; III-up.md section 3"),
    ("FL_P6", "Flavour P6", "FL", "UNTRACED", "I-fl.md section 3, OPL-0174; III-up.md section 3"),
    ("FL_beat", "flavour beat interpretation (P_REPORT MX-P05)", "FL", "IMPORT",
     "P_REPORT.md section 5 (P5.H_flavour_beat, filed there under MX-P05, Fport); manuscript section 2.3"),
    ("FL_carried_clock", "carried flavour clock (P_REPORT MX-P06)", "FL", "UNTRACED",
     "P_REPORT.md section 5 (P5.H_flavour_clock, filed there under MX-P06, Fcarry)"),
    ("SP_A1", "Spin A1", "SP", "UNTRACED", "I-sp.md section 3, OPL-0373/0378 (SU(2), unit round metric, Haar "
                                           "measure); manuscript section 2.4; III-up.md section 3"),
    ("SP_A2", "Spin A2", "SP", "UNTRACED", "I-sp.md section 3, OPL-0379; III-up.md section 3"),
    ("SP_A3", "Spin A3", "SP", "UNTRACED", "I-sp.md section 3, OPL-0178; III-up.md section 3"),
    ("SP_M1", "Spin M1", "SP", "UNTRACED", "I-sp.md section 3, OPL-0177; III-up.md section 3"),
    ("C_LIFT", "C-LIFT", "SP", "UNTRACED", "I-sp.md section 3, OPL-0031 (GT); III-up.md section 3"),
    ("C_DOMAIN", "C-DOMAIN", "SP", "UNTRACED", "I-sp.md section 3, OPL-0032 (GT); III-up.md section 3"),
    ("SP_CAL", "CAL", "SP", "IMPORT", "I-sp.md section 3, OPL-0405/0382; III-up.md section 3"),
    ("IP1", "IP1", "IN", "UNTRACED", "I-in.md section 3, OPL-0380; III-up.md section 3"),
    ("IP2", "IP2", "IN", "UNTRACED", "I-in.md section 3, OPL-0194; III-up.md section 3"),
    ("IP3_clock", "IP3 (clock)", "IN", "IMPORT", "I-in.md section 3, OPL-0195; III-up.md section 3"),
    ("IP3_coupling", "IP3 (coupling)", "IN", "UNTRACED", "I-in.md section 3, OPL-0195; III-up.md section 3"),
    ("IP4", "IP4", "IN", "UNTRACED", "I-in.md section 3, OPL-0196; III-up.md section 3"),
    ("WM_ownership", "WM-ownership", "IN", "UNTRACED", "WM; III-up.md sections III-09, III-10 and 3"),
    ("MS_P3", "MS-P3", "IN", "IMPORT", "WM MS-P3; III-up.md section 3; manuscript section 3.3"),
    ("RP_P2", "RP-P2", "IN", "IMPORT", "RP premise 2, OPL-0009/0010, held by the author (OP-G2 not written); "
                                         "III-up.md sections III-09, III-13 and 3"),
    ("OPL_0190", "OPL-0190", "IN", "UNTRACED", "III-down.md DN-P25; III-top.md section 3"),
    ("GP1_interpretation", "GP1 (interpretation)", "GC", "IMPORT", "I-gc.md section 3; III-up.md section 3"),
    ("GP2", "GP2", "GC", "UNTRACED", "I-gc.md section 3; III-up.md section 3"),
    ("GP3", "GP3", "GC", "UNTRACED", "I-gc.md section 3; III-up.md section 3"),
    ("GP4", "GP4", "GC", "UNTRACED", "I-gc.md section 3; III-up.md section 3"),
    ("GP5", "GP5", "GC", "UNTRACED", "I-gc.md section 3; III-up.md section 3"),
    ("GP6", "GP6", "GC", "UNTRACED", "I-gc.md GP6; III-up.md sections III-10 and 3"),
    ("RP_P3", "RP-P3", "GC", "IMPORT", "RP premise 3, OPL-0011, held by the author (OP-G3 not written); OP-02.md "
                                         "section 3; III-up.md sections III-10 and 3"),
    ("RP_P5", "RP-P5", "GC", "IMPORT", "RP premise 5, OPL-0011, held by the author (OP-G5 not written); OP-02.md "
                                         "section 3; III-up.md sections III-10 and 3"),
    ("OPL_0265", "OPL-0265", "GC", "UNTRACED", "III-top.md section 3"),
    ("EQP1", "EQP1", "EC", "UNTRACED", "I-ec.md section 3, OPL-0138; III-up.md section 3"),
    ("EQP2", "EQP2", "EC", "UNTRACED", "I-ec.md section 3, OPL-0139; III-up.md section 3"),
    ("EQP3", "EQP3", "EC", "UNTRACED", "I-ec.md section 3, OPL-0140; III-up.md section 3"),
    ("EQP4", "EQP4", "EC", "UNTRACED", "I-ec.md section 3, OPL-0141; III-up.md section 3"),
    ("EQP5", "EQP5", "EC", "UNTRACED", "I-ec.md section 3, OPL-0142; III-up.md section 3"),
    ("EQP6", "EQP6", "EC", "UNTRACED", "I-ec.md section 3, OPL-0143; III-up.md sections III-11 and 3"),
    ("EC_canonical", "canonical evolution", "EC", "IMPORT", "I-ec.md section 3; III-up.md section 3"),
    ("BNC_E01_charges", "BNC-E01 (charges)", "TAB", "OBSERVED", "BN section 9; III-hadrons.md Frozen roster; "
                                                                   "III-up.md section 3"),
    ("BNC_E01_class", "BNC-E01 (classifications)", "TAB", "IMPORT", "BN section 9; III-hadrons.md Frozen roster; "
                                                                      "III-up.md section 3"),
    ("BN_E15", "BN-E15", "TAB", "IMPORT", "BN section 12, OPL-0583/0584; III-up.md sections III-14, III-21, 3"),
    ("BN_P05", "BN-P05", "TAB", "OBSERVED", "BN-P05 with L2, the approved anchor (msg_667); III-up.md section 3"),
    ("OPL_0102", "OPL-0102", "TAB", "UNTRACED", "BN; III-up.md sections III-17 and 3"),
    ("OPL_0100", "OPL-0100", "TAB", "UNTRACED", "III-strange.md, III-bottom.md, III-top.md section 3"),
    ("OPL_0104", "OPL-0104", "TAB", "UNTRACED", "III-strange.md section 3"),
    ("OPL_0105", "OPL-0105", "TAB", "UNTRACED", "III-strange.md section 3"),
    ("OPL_0240", "OPL-0240", "TAB", "IMPORT", "III-up.md section 3, law list"),
    ("TAB_ordering", "measured rest-energy ordering", "TAB", "IMPORT", "III-up.md section III-17"),
    ("UP_N1", "UP-N1", "UP", "UNTRACED", "III-up.md sections III-09 and 5 (A1)"),
    ("UP_N2", "UP-N2", "UP", "UNTRACED", "III-up.md sections III-15 and 5 (A2)"),
    ("AS_P02", "AS-P02", "REV", "IMPORT", "AS section 3; III-up.md section 3"),
    ("AS_P03", "AS-P03", "REV", "UNTRACED", "AS section 3; III-up.md section 3"),
    ("AS_P04", "AS-P04", "REV", "UNTRACED", "AS section 3; III-up.md section 3"),
    ("AS_P05", "AS-P05", "REV", "UNTRACED", "AS section 3; III-up.md section 3"),
    ("AS_P06", "AS-P06", "REV", "UNTRACED", "AS section 3; III-up.md section 3"),
    ("AS_P07", "AS-P07", "REV", "UNTRACED", "AS section 3; III-up.md section 3"),
    ("AS_P08", "AS-P08", "REV", "UNTRACED", "AS section 3; III-up.md section 3"),
    ("AS_P09", "AS-P09", "REV", "UNTRACED", "AS section 3; III-up.md section 3"),
    ("AS_P11_modes", "AS-P11 (modal assignment)", "REV", "UNTRACED", "AS section 11; U-III.md; III-up.md section 3"),
    ("AS_P11_partner", "AS-P11 (antiparticle identification)", "REV", "UNTRACED",
     "AS section 11; III-up.md sections III-32 and 3"),
    ("I03_TIME", "I03-TIME", "EV", "UNTRACED", "I-03.md I03-TIME (agreed claim at its end state; OPL-0005 an "
                                                 "UNTRACED selection); III-up.md section III-15"),
    ("I03_MAPS", "I03-SPACE", "EV", "UNTRACED", "I-03.md I03-SPACE (agreed claim at its end state; OPL-0007 an "
                                                 "UNTRACED selection); III-up.md section III-15"),
    ("I03_identity", "OPL-0007 (identity on unaffected inputs)", "EV", "UNTRACED",
     "I-sp.md section 3, row OPL-0005/0007; OP-02.md section 3 (C-TIME, separate maps, identity on unaffected "
     "spaces); III-up.md section III-15 ('identity, as uncoupled spectators')"),
    ("CE_worked", "COL-P08-P16", "EV", "UNTRACED", "the CE worked preparation; III-up.md sections III-15 and 3"),
    ("OPL_0003", "OPL-0003", "EV", "IMPORT", "RP section 2 at OP-02's status; III-up.md section 3"),
    ("OPL_0004", "OPL-0004", "EV", "IMPORT", "RP section 2 at OP-02's status; III-up.md section 3"),
    ("DY_T3", "DY T3", "EV", "UNTRACED", "II-collapse; III-up.md sections III-20 and 3"),
    ("DY_measures", "DY measures", "EV", "UNTRACED", "III-strange.md, III-charm.md, III-top.md section 3"),
    ("HIST_oil", "Stokes drag with slip", "HIST", "IMPORT", "P_REPORT.md section 5 (P5.H_oil_reduction)"),
    ("HIST_step", "primitive-step identification", "HIST", "UNTRACED",
     "P_REPORT.md section 5 (P5.H_primitive_step); CU-P01/P12"),
    ("HIST_photo", "stopping-potential work relation", "HIST", "IMPORT",
     "P_REPORT.md section 5 (P5.H_photoelectric); CU-P02/P13"),
    ("HIST_torsion", "inverse-square torsion reduction", "HIST", "IMPORT",
     "P_REPORT.md section 5 (P5.H_torsion_law); OPL-0286"),
    ("H_ADD", "DN-P17 H-ADD", "ROW", "UNTRACED", "III-down.md section 3 and Appendix A-P17", "Down"),
    ("DN_exhaust", "family exhaustiveness", "ROW", "UNTRACED", "III-down.md section III-21 and A-P17", "Down"),
    ("DN_P20", "DN-P20", "ROW", "UNTRACED", "III-down.md section 3 (labelled 'Preparation' there)", "Down"),
    ("LT_J", "LT-J", "ROW", "UNTRACED", "III-down.md section 3, law list", "Down"),
    ("STR_reversal", "strange reversal branch", "ROW", "UNTRACED", "III-antimatter.md III-AM after (16)", "Strange"),
    ("CH_reversal", "charm reversal branch", "ROW", "UNTRACED", "III-antimatter.md III-AM after (16)", "Charm"),
]

# Atoms that the register names for later flavours but whose statements live in passages outside this unit's
# reading (the species sections III-23 to III-27); the flavour unit writes each as its first operation, in a
# Premises edition with its hash.
RESERVED = [
    {"id": "DN-P19", "flavour": "Down", "label": "UNTRACED", "source": "III-down.md section 3 (F-shares and F-whole "
     "flavour preparations; statement at Appendix A-P19)", "unit": "QS-13"},
    {"id": "MX-P11/MX-P12", "flavour": "Bottom", "label": "UNTRACED", "source": "III-bottom.md section 3 (coherent "
     "route amplitudes at a decay filter; statement in MX)", "unit": "QS-16"},
    {"id": "SC-JOINT and FX", "flavour": "Top", "label": "UNTRACED", "source": "III-top.md section 3 (statements in "
     "OP-R[SC] and FX)", "unit": "QS-17"},
    {"id": "HD source strengths, MX source/detector comparisons", "flavour": "Top", "label": "UNTRACED",
     "source": "III-top.md section 3", "unit": "QS-17"},
    {"id": "species preparation choices", "flavour": "Strange, Charm, Bottom, Top", "label": "UNTRACED or "
     "EXPLANATION as each section 3 labels them (STR-P is EXPLANATION)", "source": "III-strange.md III-24, "
     "III-charm.md III-25, III-bottom.md III-26, III-top.md III-27", "unit": "QS-14 to QS-17"},
]

LABEL_NOTES = [
    "RP premises 3 and 5: III-up.md, III-top.md and the plan label them IMPORT (held by the author); "
    "III-strange.md (STR-R) and III-bottom.md label the mathematics under them UNTRACED. The atoms RP_P3, RP_P5 "
    "carry III-up's label; a strange or bottom claim that uses them records the other label.",
    "DN-P20 is labelled 'Preparation' in III-down.md, not a rule-7 label; the atom carries UNTRACED, as III-up "
    "labels its counterpart UP-N2.",
    "BN-P05: OBSERVED on the covered events at its approved use (msg_667); its all-outcome extension OPL-0102 is "
    "a separate UNTRACED atom.",
    "The flavour atoms FL_beat and FL_carried_clock carry the pilot's statements under the IDs P_REPORT.md "
    "section 5 files them under (MX-P05 Fport, MX-P06 Fcarry); I-fl.md section 3 uses MX-P05 and MX-P06 for the "
    "moving-store premises of MX ('flat local special relativity and moving-body energy'; 'moving flavour store "
    "obeys H_F = gamma E_F'). The Lean names avoid the clash.",
    "SP_A1 states only the unit radius of the round SU(2) fibre; Omega > 0 is SP_A3's (OPL-0178), and the "
    "spectrum omega_l = Omega sqrt(l(l+2)) is mathematics on A1 and A3 (Quarks.Core.Types.Spin.freq).",
    "GP5 states the fixed source tide and positional support of the stroke; the actuator work balance is "
    "DERIVED on GP2, GP3 and GP5 (target GravCoupling.actuator_work_goal).",
    "I03-TIME and I03-SPACE are agreed claims at their end states; the atoms state the author's setup (common "
    "time, separate maps with one shared label) at the label of the selections OPL-0005/0007, UNTRACED. Their "
    "necessity from conservation stops where I-03 says; by rule 7 the stops decide nothing against the setup.",
]

# --------------------------------------------------------------------------------------------- claims
# (claim ID, target (short), h_heads (short atom names), unit, source, conditions, stop)
C = []


PART_II = ("conditional on the cumulative Part II handover (SW-II-H, U-II), not yet agreed (III-up.md, 'Inputs and "
           "their status')")
II_UNIF = "conditional on II-unification (the published BN in place of II-B and II-U, not yet agreed)"
CLOSURES = {  # the exact closure statements frozen for claims whose target has a free proposition argument (R1)
    "UP-T02": ("forall (complete : Prop) (J s : R), Quarks.Core.H.CU_P11 complete J s -> "
               "Quarks.Up.Targets.Electric.fractional_product_excluded_goal complete J s"),
    "UP-T10": ("forall (complete : Prop) (nu nd nub ndb : N) (s : R), Quarks.Core.H.CU_P11 complete "
               "((((2 * (nu : Q) - nd - 2 * nub + ndb) / 3 : Q) : R) * s) s -> "
               "Quarks.Up.Targets.Wholes.fractional_collection_excluded_goal complete nu nd nub ndb s"),
}


def claim(cid, target, heads, unit, source, conditions="", stop=""):
    e = {"id": cid, "target": T + target, "h_heads": [H + h for h in heads], "condition_heads": [],
         "constructions": [], "unit": unit, "source": source,
         **({"conditions": conditions} if conditions else {}), **({"stop": stop} if stop else {})}
    if cid in CLOSURES:
        canon = json.load(open(os.path.join(Q, "reports", "QS-02B", "closure_canons.json"), encoding="utf-8"))
        key = {"UP-T02": "probeUPT02", "UP-T10": "probeUPT10"}[cid]
        e["closure_type_sha256"] = canon[key]["sha256"]
        e["closure_statement"] = CLOSURES[cid]
    C.append(e)


EL6 = ["EL_P1", "EL_P2", "EL_P3", "EL_P4", "EL_P5", "EL_P6"]
claim("UP-E1", "Electric.signed_cosine_readout_goal", EL6, "QS-03", "III-up.md III-09 (UP-E1)")
claim("UP-E1-FE", "Electric.signed_cosine_readout_finite_energy_goal", EL6, "QS-03", "III-up.md III-09 (UP-E1)")
claim("UP-E1-RS", "Electric.averaged_density_goal", EL6, "QS-03", "III-up.md III-09 (UP-E1, second identity)")
claim("UP-O1-PERSIST", "Electric.modal_persistence_goal", EL6, "QS-03", "III-up.md III-09, Persistence")
claim("UP-O1-CIRCLE", "Electric.circle_readings_goal", EL6, "QS-03", "III-up.md III-09, III-22")
claim("UP-O1-ADD", "Electric.modal_additivity_goal", EL6, "QS-03", "III-up.md III-09, III-14, III-33 (UP-V1)")
claim("UP-V1-LEAST", "Electric.least_energy_whole_goal", EL6 + ["CU_P11"], "QS-03",
      "III-up.md III-09 (the least-energy proton has no fractional share), III-33",
      "a returning whole of nonzero charge: the integer total is CU-P11's (UNTRACED)")
claim("UP-O2-WHOLES", "Electric.wholes_spectra_goal", EL6, "QS-03", "III-up.md III-09, section 7; block 2")
claim("III-09-THIRDS", "Electric.thirds_proton_goal", EL6, "QS-03", "III-up.md III-09, the seven waves")
claim("Q-09", "Electric.mode_energy_bound_goal", EL6, "QS-03", "III-up.md III-09; manuscript 2.1 (1)")
claim("UP-O7-LEAST", "Electric.least_energies_goal", EL6, "QS-03", "III-up.md III-09, III-16a; program block 5")
claim("III-09-FAMILY", "Electric.share_family_goal", EL6 + ["CU_P11"], "QS-03", "III-up.md III-09",
      "the return multiplier is the CU-P11 closing applied to the whole")
claim("III-14-RANGE", "Electric.share_range_goal", EL6, "QS-03", "III-up.md III-14; manuscript 2.1 (3)")
claim("UP-T02-RETURN", "Electric.separated_return_goal", [], "QS-03", "III-up.md III-14; program block 1")
claim("UP-T02", "Electric.fractional_product_excluded_goal", ["CU_P11"], "QS-03", "III-up.md III-14",
      "conditional on CU-P11 (UNTRACED)")
claim("III-09-PROBE", "Electric.probe_inverse_goal", EL6, "QS-03", "III-up.md III-09, The resolving operation",
      stop="the laboratory probe that addresses the internal sine profiles and value-plane axes (III-up D2)")
claim("UP-T03", "Electric.proton_spectra_goal", EL6, "QS-03", "III-up.md III-09, III-22; program block 2",
      stop="laboratory registration not evaluated (III-up D2)")
claim("UP-O3-EL", "Electric.reflection_goal", EL6, "QS-03", "III-up.md III-22; III-AM (15)")
claim("III-29-EL", "Electric.same_mode_goal", EL6, "QS-03", "III-up.md III-12, III-29; program block 3")
CO5 = ["CC_P01", "CC_P02", "CC_P03", "CC_P04", "CC_P05"]
claim("III-01-COL", "Colour.twisted_return_goal", ["CC_P01"], "QS-04", "III-up.md III-01; manuscript 2.2")
claim("III-09-COL", "Colour.three_line_goal", ["CC_P02", "CC_P05"], "QS-04", "III-up.md III-09; program block 7",
      "trial counts on CC-P05's unit")
claim("III-22-COL", "Colour.reflection_goal", ["CC_P02", "CC_P04"], "QS-04", "III-up.md III-22; III-AM")
claim("III-29-COL", "Colour.occupied_zero_goal", ["CC_P02"], "QS-04", "III-up.md III-29; program block 7")
claim("III-COL-BOUND", "Colour.directional_bound_goal", ["CC_P02"], "QS-04", "manuscript 2.2")
claim("UP-T08-FREE", "Colour.free_separation_goal", ["CC_P01", "CC_P02", "CC_P03"], "QS-04", "III-up.md III-12",
      stop="physical binding: no derived relative-support interaction U_bind(R, ...) (III-up D7)")
claim("III-09-FL", "Flavour.example_shares_goal", ["FL_P1", "FL_P2", "FL_P3", "UP_N1"], "QS-05",
      "III-up.md III-09, the flavour row", "the index labels n_u = 1, n_d = 2 are UP-N1 (UNTRACED)")
claim("III-13-FL", "Flavour.transition_energy_goal", ["FL_P1", "FL_P2", "UP_N1"], "QS-05", "III-up.md III-13",
      "the sign depends on UP-N1's n_u < n_d (UNTRACED)",
      "G_F and an independently registered flavour tag (III-up D5)")
claim("III-13-OVERLAP", "Flavour.neighbour_overlap_goal", ["FL_P1", "FL_P6"], "QS-05", "III-up.md III-13, III-29")
claim("III-13-PORT", "Flavour.port_transfer_goal", ["FL_P2", "FL_P6"], "QS-05", "III-up.md III-13 (I-fl G4)")
claim("III-13-PORT-NUM", "Flavour.port_example_goal", ["FL_P5", "FL_P6"], "QS-05", "III-up.md III-13; block 11")
claim("FL-PURE", "Flavour.pure_mode_goal", ["FL_P2", "FL_P3"], "QS-05", "manuscript 2.3")
claim("III-30-BIJ", "Flavour.bijection_count_goal", ["FL_P4"], "QS-05", "III-up.md III-30",
      stop="G_F is missing; the selection of the up index is not derived (III-up D5)")
claim("FL-ALIAS", "Flavour.alias_goal", ["FL_beat", "FL_carried_clock"], "QS-05", "manuscript 2.3, The match")
SP_ = ["SP_A1", "SP_A2", "SP_A3", "SP_M1"]
claim("III-09-SP", "Spin.doublet_goal", SP_, "QS-06", "III-up.md III-09, the spin row")
claim("III-22-SP", "Spin.coherent_shares_goal", SP_, "QS-06", "III-up.md III-09, III-22, Appendix C; block 8")
claim("SP-TURN", "Spin.turn_goal", ["SP_M1"], "QS-06", "manuscript 2.4; card QS-06")
claim("III-14-SP", "Spin.complete_packet_goal", ["C_LIFT", "C_DOMAIN"], "QS-06", "III-up.md III-14; block 8",
      "conditional on C-LIFT and C-DOMAIN (UNTRACED)")
claim("III-20-SCALAR", "Spin.scalar_store_goal", ["SP_A1", "SP_A3"], "QS-06", "III-up.md III-20")
claim("III-19-SP", "Spin.degree_three_goal", ["SP_A1", "SP_A2", "SP_A3"], "QS-06",
      "III-up.md III-19; manuscript 2.4")
claim("UP-T04", "Spin.measured_parity_goal", ["BNC_E01_class", "SP_A2"], "QS-06", "III-up.md III-21, III-33",
      stop="the Delta(1232) magnitude needs the absent pi+ p angular data")
claim("IN-STANDING", "Inertia.standing_wave_goal", ["IP1", "IP2", "IP4"], "QS-07", "manuscript 2.5")
claim("III-09-IN-OWN", "Inertia.own_clock_goal", ["IP3_coupling"], "QS-07", "III-up.md III-09, Centre")
claim("III-09-IN-CENTRE", "Inertia.centre_goal", ["IP3_clock", "IP3_coupling", "RP_P2"], "QS-07",
      "III-up.md III-09, III-10", "RP premise 2 for a moving whole (held by the author)")
claim("III-09-IN-SUM", "Inertia.one_sum_goal", ["WM_ownership"], "QS-07", "III-up.md III-09",
      stop="no ownership map for the stores carried on the centre clock (III-up D6)")
GC_ = ["GP2", "GP3", "GP4"]
claim("III-10-TIDAL", "GravCoupling.tidal_reading_goal", GC_, "QS-08", "III-up.md III-10")
claim("III-10-CHANGED", "GravCoupling.changed_tide_goal", GC_, "QS-08", "III-up.md III-10")
claim("III-10-PASSIVE", "GravCoupling.passive_rotation_goal", ["GP2"], "QS-08", "III-up.md III-10")
claim("III-10-TILT", "GravCoupling.physical_tilt_goal", GC_ + ["GP5"], "QS-08", "III-up.md III-10")
claim("III-10-WORK", "GravCoupling.actuator_work_goal", ["GP2", "GP3", "GP5"], "QS-08",
      "III-up.md III-10, Work of a finite stroke (DERIVED on GP2, GP3, GP5)")
claim("III-10-STROKE", "GravCoupling.tidal_stroke_goal", ["GP3", "GP5", "GP6"], "QS-08",
      "III-up.md III-10; block 10")
claim("III-10-MOTION", "GravCoupling.own_clock_motion_goal", ["IP3_coupling", "WM_ownership", "RP_P2"], "QS-08",
      "III-up.md III-10, At every velocity, with no body at rest",
      "the moving clock uses RP premise 2 (OP-G2 held); the clock profile N and ruler h are supplied (with a "
      "physical clock and ruler through RP premises 3 and 5, OP-G3 and OP-G5 held); written along one coordinate "
      "of the direction of motion. General relativity's premises A2 and A6 (universality of free fall; comparison "
      "only) are touched: here the monopole motion is derived for every store on the own-clock coupling")
claim("III-10-RATIO", "GravCoupling.frequency_ratio_goal", ["GP6"], "QS-08", "manuscript 2.6; card QS-08")
claim("III-10-RELEASE", "GravCoupling.monopole_release_goal", ["IP3_coupling", "WM_ownership", "RP_P2"], "QS-08",
      "III-up.md III-10, Release of the whole", "WM ownership and RP premise 2 (OP-G2 held); a physical clock "
      "and ruler through RP premises 3 and 5 (OP-G3, OP-G5 held)",
      "the value of lambda_G and the ownership of the electric store (III-up D6, D12)")
claim("III-10-DELTA", "GravCoupling.tidal_release_goal", GC_ + ["IP3_coupling", "WM_ownership"], "QS-08",
      "III-up.md III-10", "general relativity's premise of universal free fall (A2, A6; comparison) corresponds "
      "to lambda_G = 0, which no conservation argument supplies", "no measured lambda_G (III-up D12)")
claim("III-10-VELOCITY", "GravCoupling.velocity_cancellation_goal", ["IP3_coupling", "RP_P2"], "QS-08",
      "III-up.md III-10, At every velocity", "RP premise 2 for the moving clock (held)")
EC_ = ["EQP1", "EQP2", "EQP3", "EQP4"]
claim("UP-T07-SPLIT", "ChargeCoupling.force_split_goal", EC_, "QS-09", "III-up.md III-11")
claim("UP-T07-PERSIST", "ChargeCoupling.share_persistence_goal", EC_ + ["EC_canonical"], "QS-09",
      "III-up.md III-11", "canonical evolution IMPORT from classical variational mechanics")
claim("UP-T07-NEUTRAL", "ChargeCoupling.neutral_goal", ["EQP4"], "QS-09", "III-up.md III-11")
claim("UP-T08-EL", "ChargeCoupling.no_centre_force_goal", ["EQP4"], "QS-09", "III-up.md III-12, III-11",
      "the free electric actions (electric P1-P6) contain no centre coordinate either",
      "the external electrostatic force: the separation-dependent comparison Omega_s(R) is not supplied (II-eF)")
claim("III-11-SIGNS", "ChargeCoupling.signs_goal", ["EQP4", "EQP5"], "QS-09", "III-up.md III-11; III-AM (17)")
claim("III-11-PULSE", "ChargeCoupling.pulse_endpoint_goal", ["EQP4", "EQP5", "EQP6", "EC_canonical"], "QS-09",
      "III-up.md III-11; block 9", stop="the digits rest on the open M leaf Pilot.Leaf.MA.pulse_approx (a validated "
      "trajectory); a claim about an external force stops at the absent spatial-separation interaction")
claim("III-11-WORK", "ChargeCoupling.pulse_work_goal", ["EQP4", "EQP5", "EQP6", "EC_canonical"], "QS-09",
      "III-up.md III-11")
claim("UP-T01", "Wholes.roster_residual_goal", ["BNC_E01_charges", "BNC_E01_class"], "QS-10A",
      "III-up.md III-21, III-33; III-hadrons.md III-H (1)", "conditional on II-unification (BN in place of II-B)")
claim("III-21-READBACK", "Wholes.readback_goal", ["BN_E15", "BNC_E01_charges", "BNC_E01_class"], "QS-10A",
      "III-up.md III-21, Reading the table", "the dictionary is IMPORT, comparison only; " + II_UNIF)
claim("III-21-CMP", "Wholes.comparison_residual_goal", ["BN_E15"], "QS-10A", "III-up.md III-21",
      "comparison entries BNC-E02, IMPORT, comparison only; " + II_UNIF)
claim("III-21-NEUTRAL", "Wholes.neutrality_lattice_goal", ["CU_P11", "EL_P5"], "QS-10A",
      "III-up.md III-21, Neutrality (I-q-V, UQ section 11)",
      "the lattice inference conditional on CU-P11; the bounds are OBSERVED in their samples (census rows)")
claim("III-21-MULTIPLET", "Wholes.multiplet_goal", ["BNC_E01_charges", "BNC_E01_class"], "QS-10A",
      "III-up.md III-21 (BNC-T11c); III-hadrons.md III-H", II_UNIF)
claim("UP-E2", "Wholes.triality_goal", ["BN_E15"], "QS-10A", "III-up.md III-14 (UP-E2)",
      "DERIVED finite arithmetic on the IMPORT dictionary; " + II_UNIF)
claim("UP-E2-256", "Wholes.triality_finite_goal", ["BN_E15"], "QS-10A", "III-up.md III-14; block 4", II_UNIF)
claim("UP-T10", "Wholes.fractional_collection_excluded_goal", ["CU_P11", "BN_E15"], "QS-10A", "III-up.md III-14",
      "conditional on CU-P11 and the IMPORT dictionary; conditional on II-unification")
claim("III-33-LINES", "Wholes.line_assignment_goal", ["CC_P05", "UP_N1", "BNC_E01_class"], "QS-10A",
      "III-up.md III-33", "conditional on CC-P05 and UP-N1",
      "preservation of the signed reading by every admitted event is not supplied (III-up D10)")
claim("UP-O7", "Wholes.decisive_predictions_goal", ["BNC_E01_charges"], "QS-10A",
      "III-up.md III-22, decisive distinction", "three predictions as inputs of the arithmetic: the thirds from the "
      "BN-E15 dictionary (IMPORT, comparison only), AS's assignment (1) (AS-P11, UNTRACED), the least-energy single "
      "circle; neither the dictionary nor AS-P11 is a hypothesis; " + II_UNIF,
      "the laboratory-to-mode registration (III-up D2) and the joint preparation map I-orth (4) (III-up D3)")
claim("III-15-CE", "Wholes.ce_event_goal", ["CE_worked", "UP_N2", "I03_TIME", "I03_MAPS"], "QS-10A",
      "III-up.md III-15, III-20", "I03-TIME and I03-SPACE at their end states; UP-N2 (UNTRACED)",
      "an event that changes an up share: no initiating count, support set or component map")
claim("III-15-SPECTATOR", "Wholes.ce_spectator_goal", ["I03_identity", "I03_TIME", "I03_MAPS", "CE_worked",
                                                       "UP_N2"], "QS-10A", "III-up.md III-15, the electric row",
      "the identity electric map is OPL-0007's clause for an uncoupled spectator (atom I03_identity, UNTRACED); "
      "conditional on I03-TIME, I03-SPACE, the CE worked preparation, UP-N2 and uncoupled spectators")
claim("III-15-OWNERS", "Wholes.owner_totals_goal", ["CE_worked"], "QS-10A", "III-up.md III-15; block 12")
claim("UP-T09", "Wholes.branch_residual_goal", ["OPL_0240"], "QS-10A", "III-up.md III-01, III-13; block 9",
      "OPL-0240 as a branch test only", "the event map: no charge-changing electric map (III-up D8)")
claim("III-16b-LABEL", "Wholes.shared_label_goal", ["I03_MAPS"], "QS-10A", "III-up.md III-16b",
      stop="the transition event, its opportunity and odds (III-up D8, D9)")
claim("III-17-CAP", "Wholes.capacity_goal", ["CU_P11"], "QS-10A", "III-up.md III-17; block 6",
      "conditional on CU-P11", "the supports: the missing intrinsic event maps")
claim("UP-T13", "Wholes.proton_endpoint_goal", ["BN_P05", "OPL_0102", "TAB_ordering", "OPL_0003"], "QS-10A",
      "III-up.md III-17, III-33", "conditional on BN-P05 with OPL-0102, the measured ordering (IMPORT) and OP-02")
claim("III-W2", "Wholes.two_body_goal", [], "QS-10A", "III-up.md III-13, III-16a, III-19, III-20",
      "the physical use is on RP premise 2 (held); the numerical receipts use the IMPORT evaluations of HD and DY")
claim("UP-T11", "Wholes.encounter_counts_goal", ["BNC_E01_charges", "BNC_E01_class"], "QS-10A", "III-up.md III-19",
      "the dictionary counts (1, -1) + (2, 1) = (3, 0) are on the BN-E15 dictionary (IMPORT, comparison only; not a "
      "hypothesis); " + II_UNIF,
      "dynamics, angular distribution and formation: no derived interaction or two-to-one map")
claim("UP-T12", "Wholes.survival_goal", ["DY_T3"], "QS-10A", "III-up.md III-20", "conditional on DY T3",
      "the trigger, daughter map and branch fractions (III-up D9)")
claim("III-31-COUNT", "Wholes.annihilation_count_goal", [], "QS-10A", "III-up.md III-31",
      "the quoted rest energies are IMPORT evaluations", "the outgoing multiplicity and momentum distribution of "
      "p pbar annihilation at rest (sample not supplied)")
claim("III-16a-ELEC", "Wholes.deuteron_preparations_goal", EL6, "QS-10A", "III-up.md III-16a",
      stop="no derived U_bind and no supported two-to-one map (III-up D7)")
claim("III-16a-BAL", "Wholes.capture_balances_goal", ["BNC_E01_charges", "BNC_E01_class", "SP_A2", "UP_N1"],
      "QS-10A", "III-up.md III-16a", "the deuteron's j = 1 is an evaluated value (IMPORT); the colour trial count on "
      "the line assignment (CC-P05, UP-N1); the dictionary counts on BN-E15 (IMPORT, comparison only); " + II_UNIF,
      "the capture event: no derived U_bind and no supported two-to-one map")
claim("CONST-BASELINE", "Constants.baseline_goal", ["HIST_oil", "HIST_step", "HIST_photo", "HIST_torsion"],
      "QS-10B", "manuscript 3.5; P_REPORT.md 1a; QS-01_plan.md section 7 step 3",
      "the forward maps rest on the HIST atoms and, for the windows, MX-P05/MX-P06 and the flavour Form")
claim("CONST-FULLRANK", "Constants.full_rank_goal", [], "QS-10B", "P_REPORT.md 1a, The full-rank theorem",
      "the candidates' forward equations come from the Forms (UNTRACED)")
AS_ = ["AS_P03", "AS_P04", "AS_P05", "AS_P06", "AS_P07", "AS_P08", "AS_P09"]
claim("UP-T05", "Anti.involution_goal", AS_, "QS-11", "III-up.md III-22, Twice")
claim("UP-T05-READ", "Anti.reversal_readings_goal", AS_, "QS-11", "III-up.md III-22, III-28")
claim("III-22-CHOICE", "Anti.colour_choice_goal", ["CC_P05", "UP_N1", "BNC_E01_class"], "QS-11",
      "III-up.md III-22, The choice of colour factor", "conditional on the colour trial count as the baryon reading "
      "(CC-P05 with UP-N1) and on BN-T11b's requirement b_c(s_hbar) = -b_c(s_h); " + II_UNIF)
claim("III-22-SPIN", "Anti.spin_factor_goal", ["AS_P06"], "QS-11", "III-up.md III-22, The spin factor")
claim("III-22-FAMILY", "Anti.reversed_family_goal", ["AS_P03"], "QS-11", "III-up.md III-22")
claim("III-32", "Anti.antiproton_endpoint_goal", ["AS_P11_partner", "BN_P05", "OPL_0102", "TAB_ordering",
                                                  "OPL_0003"], "QS-11", "III-up.md III-32",
      "conditional on the identification of pbar with C p (AS-P11, UNTRACED)",
      "equal survival of pi+ and pi-: the seven exports supply no survival distribution")
claim("III-29-SELF", "Anti.self_conjugacy_goal", ["AS_P03", "AS_P04"], "QS-11", "III-up.md III-29",
      stop="which neutral mesons are self-conjugate needs a modal and sense-resolving readout (III-up D14)")
V1 = EL6 + ["CU_P11"] + CO5 + ["FL_P1", "FL_P2", "FL_P3", "FL_P4"] + ["SP_A1", "SP_A2", "SP_A3", "SP_M1", "C_LIFT",
     "C_DOMAIN", "IP1", "IP2", "IP3_coupling", "IP4", "GP2", "GP3", "GP4", "GP5", "GP6", "EQP1", "EQP2", "EQP3",
     "EQP4", "EQP5", "EQP6", "UP_N1", "I03_TIME", "I03_MAPS", "I03_identity", "CE_worked", "UP_N2"]
claim("UP-V1", "Export.up_verdict_goal", V1, "QS-11", "III-up.md III-33, UP-V1",
      "conditionally constructed on [electric P1-P6, CU-P11, CC-P01-P05, flavour P1-P4, spin A1-A3 with M1, C-LIFT "
      "and C-DOMAIN, IP1-IP4, GP2-GP6, EQP1-EQP6, UP-N1]; persistence through the CE event also on [I03-TIME, "
      "I03-SPACE (with OPL-0007's identity on an unaffected input), the CE worked preparation, UP-N2]; the exclusion "
      "of a separated up on [CU-P11] (claim UP-T02); the gravitational-response clause carries III-10's own "
      "conditions [WM ownership, RP premise 2] for a moving whole (III-10 Status), which III-33's list for UP-V1 "
      "does not repeat; " + II_UNIF,
      "independent identification stopped at [the missing laboratory-to-mode registration of the modal probe on "
      "independently tagged wholes, and the missing joint preparation map I-orth (4)]")
claim("UP-V2", "Export.anti_up_verdict_goal", V1 + AS_ + ["WM_ownership", "RP_P2"], "QS-11",
      "III-up.md III-33, UP-V2", "the premises of UP-V1 with [AS-P03-P09] for the product C and, for the equal "
      "gravitational and inertial responses, [WM ownership, RP premise 2]; C selected over C' conditional on [the "
      "colour trial count as the baryon reading] (claim III-22-CHOICE); the identification of the physical "
      "antiparticle with C is UNTRACED (AS-P11)", "independent identification stopped where UP-V1's stops")

HELPERS = {  # targets that are statement schemas used by other targets or by role theorems, not claims
    "Electric.least_energy_goal": "the least-placement predicate, used by least_energies_goal and "
                                  "deuteron_preparations_goal",
    "Constants.nonempty_goal": "schema of nonemptiness (role Nonempty)",
    "Constants.unfixed_goal": "schema of freedom in the strong form (role Unfixed)",
    "Constants.fixed_by_goal": "schema of identification (role Fixes)",
    "Constants.needed_goal": "schema of indispensability (roles Needed, Minimal)",
}

# ------------------------------------------------------------------------------------------- the map
MAP = []


def m(sid, kind, refs, note=""):
    MAP.append({"source_id": sid, "kind": kind, "refs": refs, **({"note": note} if note else {})})


for k in range(1, 15):
    pass
TESTS = {"UP-T01": ["UP-T01", "III-21-MULTIPLET"], "UP-T02": ["UP-T02", "UP-T02-RETURN"],
         "UP-T03": ["UP-T03", "III-09-PROBE", "UP-O2-WHOLES"],
         "UP-T04": ["UP-T04"], "UP-T05": ["UP-T05", "UP-T05-READ"],
         "UP-T06": ["III-10-MOTION", "III-10-RELEASE", "III-10-DELTA", "UP-T05"],
         "UP-T07": ["UP-T07-SPLIT", "UP-T07-PERSIST", "UP-T07-NEUTRAL"],
         "UP-T08": ["UP-T08-FREE", "UP-T08-EL"], "UP-T09": ["UP-T09", "III-W2"], "UP-T10": ["UP-T10", "UP-E2"],
         "UP-T11": ["UP-T11", "III-W2", "III-16a-BAL"], "UP-T12": ["UP-T12"], "UP-T13": ["UP-T13"],
         "UP-T14": ["UP-T02"]}
for t, refs in TESTS.items():
    m(t, "target", refs)
m("UP-T06", "stop", ["III-10-DELTA"], "deciding observation named: differential release of two bodies with "
  "different s_G at the same orientation in an independently measured varying tide; antihydrogen against hydrogen")
m("UP-T08", "stop", ["UP-T08-FREE"], "binding stopped at the missing relative-support interaction")
m("UP-T14", "row", ["observations.json AP rows of the free fractional-charge searches"],
  "zero yield on CU-P11 (empty support); a named search's number is not evaluated (absent exposures)")
OBL = {"UP-O1": ["UP-O1-PERSIST", "UP-O1-CIRCLE", "UP-O1-ADD", "III-09-THIRDS", "UP-T07-PERSIST"],
       "UP-O2": ["UP-E1", "UP-E1-FE", "UP-E1-RS", "UP-T03", "UP-O2-WHOLES"],
       "UP-O3": ["UP-T05", "UP-T05-READ", "UP-O3-EL"],
       "UP-O4": ["UP-T02", "UP-T10", "UP-E2"],
       "UP-O5": ["UP-T09", "III-15-OWNERS", "III-W2", "UP-T11", "UP-T13", "III-16b-LABEL"],
       "UP-O6": ["III-09-IN-SUM", "III-10-RELEASE", "III-10-MOTION", "III-10-WORK", "III-11-WORK"],
       "UP-O7": ["UP-O7", "UP-T03", "III-09-PROBE", "UP-O7-LEAST", "UP-V1-LEAST"],
       "UP-O8": ["UP-T01", "III-33-LINES", "UP-T04", "UP-T13"]}
for o, refs in OBL.items():
    m(o, "target", refs)
m("UP-E1", "target", ["UP-E1", "UP-E1-FE", "UP-E1-RS"])
m("UP-E2", "target", ["UP-E2", "UP-E2-256", "UP-T10"])
m("UP-V1", "target", ["UP-V1", "UP-T02", "UP-O1-ADD", "UP-V1-LEAST", "III-15-SPECTATOR", "III-10-MOTION",
                      "III-09-IN-SUM"])
m("UP-V2", "target", ["UP-V2", "III-22-CHOICE", "III-32"])
SECTIONS = {
    "III-21": (["UP-T01", "III-21-READBACK", "III-21-CMP", "III-21-NEUTRAL", "III-21-MULTIPLET"],
               "the evidence census: observations.json edition 1; numerical reductions from primary data are "
               "QS-10B's"),
    "III-01": (["UP-T09"], "the program of section III-18 is rerun as numeric.json; the adapter is the Core types"),
    "III-09": (["III-09-THIRDS", "UP-O1-CIRCLE", "UP-O7-LEAST", "III-09-FAMILY", "III-09-PROBE", "III-09-FL",
                "III-09-SP", "III-09-COL", "III-09-IN-OWN", "III-09-IN-CENTRE", "III-09-IN-SUM"],
               "stop: allocation of the rest energy among the stores (no ownership map)"),
    "III-10": (["III-10-TIDAL", "III-10-CHANGED", "III-10-PASSIVE", "III-10-TILT", "III-10-WORK", "III-10-STROKE",
                "III-10-MOTION", "III-10-RELEASE", "III-10-DELTA", "III-10-VELOCITY"],
               "stop: lambda_G and ownership; general relativity's A2 and A6 (comparison): the burden is on that "
               "premise, lambda_G = 0, which no conservation argument supplies"),
    "III-11": (["UP-T07-SPLIT", "UP-T07-PERSIST", "UP-T07-NEUTRAL", "III-11-SIGNS", "III-11-PULSE", "III-11-WORK"],
               "stop: no modal sampling profile in the supplied receiver"),
    "III-12": (["UP-T08-FREE", "UP-T08-EL", "III-29-EL"], "stop: no derived U_bind(R, ...)"),
    "III-13": (["III-13-FL", "III-13-PORT", "III-13-PORT-NUM", "UP-T09", "III-W2"],
               "stop: no two-particle coupling and no charge-changing electric map; the receipts T_e,max = 0.781249 "
               "MeV and E_nu^th = 1.805732 MeV are rows on IMPORT evaluations (numeric.json)"),
    "III-14": (["UP-T02", "UP-T10", "III-14-SP", "III-14-RANGE", "UP-E2"],
               "stop: the colour, flavour, inertia and coupling admissions (D4, D5, D15)"),
    "III-15": (["III-15-CE", "III-15-OWNERS", "III-15-SPECTATOR"], "stop: an event that changes an up share"),
    "III-16a": (["III-16a-ELEC", "III-16a-BAL", "III-W2"], "stop: U_bind and the two-to-one map; the receipt "
                "E_gamma = 2.223682 MeV is a row on IMPORT evaluations (numeric.json)"),
    "III-16b": (["III-16b-LABEL", "UP-T09"], "stop: the charge-changing map and the one-to-three map"),
    "III-17": (["III-17-CAP", "UP-T13"], "stop: the supports (intrinsic event maps)"),
    "III-18": (["III-09-THIRDS", "III-11-PULSE", "III-15-OWNERS"], "the 414 checks rerun in numeric.json"),
    "III-19": (["UP-T11", "III-19-SP", "III-W2"], "stop: dynamics; the proposed spin-sector anchor (UNTRACED) goes "
               "to the author and nothing rests on it; the pi+ p kinematics table is a row on IMPORT evaluations "
               "(numeric.json)"),
    "III-20": (["III-20-SCALAR", "UP-T12", "III-15-CE", "III-W2"], "stop: trigger, daughter map, branch fractions; "
               "p = 29.792141 MeV/c and lambda = rp = 3.841278e7 /s are rows on IMPORT evaluations (numeric.json)"),
    "III-22": (["UP-T05", "UP-T05-READ", "III-22-CHOICE", "III-22-SPIN", "III-22-FAMILY", "UP-O7", "III-22-SP",
                "III-22-COL"], "stop: laboratory-to-mode registration and I-orth (4)"),
    "III-28": (["III-10-RELEASE", "UP-T05-READ", "III-11-SIGNS"], "deciding observation: antihydrogen against "
               "hydrogen in one apparatus"),
    "III-29": (["III-29-EL", "III-29-COL", "III-29-SELF", "III-13-OVERLAP"], "stop: binding as in III-12"),
    "III-30": (["UP-T10", "III-30-BIJ", "III-15-CE"], "stop: intrinsic branches that change a share"),
    "III-31": (["III-31-COUNT", "UP-T11"], "uncovered observable: p pbar annihilation at rest"),
    "III-32": (["UP-T13", "III-32", "UP-T12"], "stop: equal survival of the reversed pair is not supplied"),
    "III-33": (["UP-T01", "III-33-LINES", "UP-T04", "UP-T13", "UP-V1", "UP-V2"], ""),
}
for s, (refs, note) in SECTIONS.items():
    m(s, "target", refs, note)
GAPS = {"D1": "CU-P11 (atom CU_P11, UNTRACED); claims UP-T02, UP-T10",
        "D2": "R: the laboratory-to-mode registration; claims III-09-PROBE, UP-T03, UP-O7, UP-V1",
        "D3": "R: the joint preparation map I-orth (4); UP-N1 (atom UP_N1); claims UP-O7, UP-V1",
        "D4": "R: the colour whole-packet closing; claim III-22-CHOICE is conditional on CC-P05",
        "D5": "R: G_F and the species identification P4; claims III-13-FL, III-30-BIJ",
        "D6": "R: the ownership map; claims III-09-IN-SUM, III-10-RELEASE",
        "D7": "R: U_bind(R, ...); claims UP-T08-FREE, III-16a-ELEC",
        "D8": "R: the charge-changing electric map and weak source coupling; claims UP-T09, III-16b-LABEL",
        "D9": "R: the opportunity distribution and daughter map; claim UP-T12",
        "D10": "R: a signed whole-state readout preserved by every admitted event; claim III-33-LINES",
        "D11": "UP-N2 (atom UP_N2, UNTRACED); claim III-15-CE",
        "D12": "the value of lambda_G and OP-G2, OP-G3, OP-G5 (held); claims III-10-DELTA, III-10-RELEASE",
        "D13": "the primary evidence: observations.json edition 1 (the III-pat bundle now on file); reductions in "
               "QS-10B",
        "D14": "R: a modal and sense-resolving readout of a tagged neutral meson; claim III-29-SELF",
        "D15": "R: the complete-packet admission on inertia, GC and EC; III-14 table"}
for g, note in GAPS.items():
    m("III-up " + g, "stop", [], note)
PREMISES = {
    "OPL-0006": ("hint", "the author's Collapse setup (msg_714), quoted in every event target's source; atoms "
                 "I03_TIME, I03_MAPS state it at their label"),
    "OPL-0108": ("hint", "the proton setup (msg_112)"), "OPL-0109": ("hint", "the colour question (msg_113)"),
    "OPL-0110": ("hint", "charge cancellation (msg_114)"), "OPL-0021": ("hint", "decoupling (msg_660)"),
    "OPL-0025": ("hint", "the weak force (msg_660)"),
    "Electric P1-P6": ("condition", "atoms EL_P1 to EL_P6"), "CU-P11": ("condition", "atom CU_P11"),
    "CU-P02/CU-P13": ("condition", "atom CU_P02_P13"), "CC-P01-P05": ("condition", "atoms CC_P01 to CC_P05"),
    "Flavour P1-P6": ("condition", "atoms FL_P1 to FL_P6"),
    "Spin A1-A3, M1, C-LIFT, C-DOMAIN, CAL": ("condition", "atoms SP_A1, SP_A2, SP_A3, SP_M1, C_LIFT, C_DOMAIN, "
                                                           "SP_CAL"),
    "IP1-IP4 and the IP3 clock": ("condition", "atoms IP1, IP2, IP3_coupling, IP4, IP3_clock"),
    "GP2-GP6 and GP1's interpretation": ("condition", "atoms GP2 to GP6, GP1_interpretation"),
    "EQP1-EQP6 and canonical evolution": ("condition", "atoms EQP1 to EQP6, EC_canonical"),
    "AS-P03-P09, AS-P11, AS-P02": ("condition", "atoms AS_P03 to AS_P09, AS_P11_modes, AS_P11_partner, AS_P02"),
    "BNC-E01": ("condition", "atoms BNC_E01_charges (OBSERVED as reported), BNC_E01_class (IMPORT); rows ROSTER-*"),
    "BN-E15": ("comparison", "atom BN_E15 (IMPORT, comparison only); Evidence.Comparison"),
    "BN-P05 with L2, OPL-0102": ("condition", "atoms BN_P05, OPL_0102"),
    "BN-E03 searches and bounds": ("row", "observations.json AP rows and PDG2026-searches rows"),
    "I03-TIME, I03-SPACE, OPL-0005, OPL-0007": ("condition", "atoms I03_TIME, I03_MAPS, I03_identity (OPL-0007's "
                                                              "identity on unaffected inputs)"),
    "COL-P08-P16, the CE worked preparation": ("condition", "atom CE_worked"),
    "OPL-0003/0004": ("condition", "atoms OPL_0003, OPL_0004"), "DY T3": ("condition", "atom DY_T3"),
    "RP premise 2; RP premises 3 and 5": ("condition", "atoms RP_P2, RP_P3, RP_P5 (held by the author)"),
    "WM ownership and MS-P3": ("condition", "atoms WM_ownership, MS_P3"),
    "Quoted rest energies, lifetimes, release and binding values (HD, DY)": ("row", "IMPORT evaluations; "
                                                                                    "numeric.json; claim III-31-COUNT"),
    "UP-N1": ("condition", "atom UP_N1"), "UP-N2": ("condition", "atom UP_N2"),
}
for p, (kind, note) in PREMISES.items():
    m(p, kind, [], note)
LAWS = {
    "law: persistence of J_n, E_n": ["UP-O1-PERSIST", "UP-T07-PERSIST"], "law: the Fourier readout (UP-E1)": ["UP-E1"],
    "law: least-energy placement and share families": ["UP-O7-LEAST", "III-09-FAMILY"],
    "law: (UP-E2)": ["UP-E2"], "law: CU-P11": ["UP-T02"], "law: C and C^2 = 1": ["UP-T05"],
    "law: the physical antiparticle as C": ["III-32"], "law: OPL-0240": ["UP-T09"],
    "law: closed energy and momentum": ["UP-T13"], "law: OPL-0102": ["UP-T13"], "law: S(u) = exp(-rpu)": ["UP-T12"],
    "law: monopole universality and delta a": ["III-10-RELEASE", "III-10-DELTA"], "law: (W2)": ["III-W2"],
    "law: UP-N1 and UP-N2": ["III-09-FL", "III-15-CE"],
    "law: the proposed spin-sector anchor": [], "law: comparison premises": []}
for law, refs in LAWS.items():
    m(law, "target" if refs else "explanation", refs,
      "" if refs else "IMPORT comparison only or UNTRACED with nothing resting on it; criterion 2")
for code in ("EL", "CO", "FL", "SP", "IN", "GC", "EC", "TAB", "UP", "REV", "EV", "HIST", "ROW", "COND"):
    m("code " + code, "condition", [], "atoms of code %s in claims.json atoms" % code if code != "COND" else
      "COND conditions are carried by name in each claim's conditions field and in the target docstrings; they "
      "add no mathematical content, so no atom")

REQUIRED = (["UP-T%02d" % i for i in range(1, 15)] + ["UP-O%d" % i for i in range(1, 9)] +
            ["UP-E1", "UP-E2", "UP-V1", "UP-V2"] + list(SECTIONS) + ["III-up D%d" % i for i in range(1, 16)] +
            list(PREMISES) + list(LAWS))

DOMAINS = {
    "Electric": {"domain": "fixed-end interval K_Q = [0, L_Q], values in an oriented plane", "measure": "d xi",
                 "clock": "tau_Q", "units": "L_Q, v_Q, alpha_Q; action s_Q (CU-P13 calibration IMPORT)",
                 "types": "Quarks.Core.Types.Electric"},
    "Colour": {"domain": "marked circle of radius a_C with sign return, half-integral bands", "measure":
               "d theta/(2 pi)", "clock": "tau_C", "units": "M_C, nu_C; trial unit J_* = M nu/8 (CC-P05)",
               "types": "Quarks.Core.Types.Colour"},
    "Flavour": {"domain": "real fixed-end scalar interval K_F = [0, L_F]", "measure": "d xi/L_F", "clock": "tau_F",
                "units": "L_F, v_F, I_F; no supplied action unit", "types": "Quarks.Core.Types.Flavour"},
    "Spin": {"domain": "round unit three-sphere, winding k = 1", "measure": "normalized d mu on S^3",
             "clock": "the spin clock", "units": "Omega_S, s_S (CAL IMPORT)", "types": "Quarks.Core.Types.Spin"},
    "Inertia": {"domain": "circle of radius a_I, real mean-zero wave", "measure": "d theta/(2 pi)",
                "clock": "the centre's own clock", "units": "a_I, v_I, kappa_I, C; no supplied action unit",
                "types": "Quarks.Core.Types.Inertia"},
    "GravCoupling": {"domain": "held receiver circle with registered axis e, metric factor 1 + lambda T_ee",
                     "measure": "normalized", "clock": "receiver clock", "units": "a_G, v_G, kappa_G, lambda_G",
                     "types": "Quarks.Core.Types.GravCoupling"},
    "ChargeCoupling": {"domain": "receiver circle of radius R_E, registered projection z", "measure": "normalized",
                       "clock": "the common apparatus clock (EQP1)", "units": "R_E, c_E, kappa_E, g, eta",
                       "types": "Quarks.Core.Types.ChargeCoupling"},
}

UNIT_OF_STEP = {"Electric": "QS-03", "Colour": "QS-04", "Flavour": "QS-05", "Spin": "QS-06", "Inertia": "QS-07",
                "GravCoupling": "QS-08", "ChargeCoupling": "QS-09", "Wholes": "QS-10A", "Constants": "QS-10B",
                "Anti": "QS-11", "Export": "QS-11"}
QS08_IN = ["IP3 (coupling)", "WM-ownership", "RP-P2"]


def main():
    contract = json.load(open(os.path.join(Q, "reports", "contract.json"), encoding="utf-8"))
    deps = json.load(open(os.path.join(Q, "reports", "QS-02B", "deps.json"), encoding="utf-8"))
    decls = {d["name"]: d for d in deps["declarations"] if not d["isGenerated"]}
    problems = []
    atoms = []
    for a in ATOMS:
        e = {"name": H + a[0], "id": a[1], "code": a[2], "label": a[3], "source": a[4]}
        if len(a) > 5:
            e["flavour"] = a[5]
        atoms.append(e)
    atom_names = {a["name"] for a in atoms}
    # C1
    lean_atoms = {n for n, d in decls.items() if n.startswith(H)}
    for n in sorted(lean_atoms - atom_names):
        problems.append("C1 atom %s is not registered" % n)
    for n in sorted(atom_names - lean_atoms):
        problems.append("C1 registered atom %s is not a declaration" % n)
    for a in atoms:
        if a["label"] not in contract["labels"]:
            problems.append("C1 atom %s has no rule-7 label" % a["name"])
    # C2
    tnames = sorted(n for n in decls if ".Targets." in n)
    targets = []
    for n in tnames:
        d = decls[n]
        short = n[len(T):]
        srcids = [c["id"] for c in C if c["target"] == n]
        entry = {"name": n, "type_sha256": hashlib.sha256(d["typeCanon"].encode("utf-8")).hexdigest(),
                 "value_sha256": hashlib.sha256(d["valueCanon"].encode("utf-8")).hexdigest(),
                 "source_ids": srcids or ["helper: " + HELPERS.get(short, "")]}
        if not srcids and short not in HELPERS:
            problems.append("C2 target %s is neither a claim's target nor a registered helper" % n)
        targets.append(entry)
    for c in C:
        if c["target"] not in decls:
            problems.append("C2 claim %s: target %s is not a declaration" % (c["id"], c["target"]))
        for h in c["h_heads"]:
            if h not in atom_names:
                problems.append("C2 claim %s: h_head %s is not an atom" % (c["id"], h))
    ids = [c["id"] for c in C]
    for i in set(ids):
        if ids.count(i) > 1:
            problems.append("C2 claim id %s repeated" % i)
    # C3
    byname = {a["name"]: a for a in atoms}
    for c in C:
        u = contract["units"][c["unit"]]
        codes = set(u.get("codes", []))
        if c["unit"] == "QS-08":
            code_atoms = {"IN": QS08_IN}
        else:
            code_atoms = u.get("code_atoms", {})
        for h in c["h_heads"]:
            a = byname.get(h)
            if not a:
                continue
            if a["code"] not in codes:
                problems.append("C3 claim %s (%s): atom %s of code %s outside %s" % (c["id"], c["unit"], h, a["code"],
                                                                                   sorted(codes)))
            elif a["code"] in code_atoms and a["id"] not in code_atoms[a["code"]]:
                problems.append("C3 claim %s: atom %s not among %s's %s atoms" % (c["id"], h, c["unit"], a["code"]))
            step = c["target"][len(T):].split(".")[0]
            if step in contract["steps"]["space"] and a["code"] in contract["space_codes"] and \
                    contract["space_codes"][a["code"]] != step and not (step == "GravCoupling" and a["code"] == "IN"):
                problems.append("C3 claim %s: a %s atom in the %s step" % (c["id"], a["code"], step))
    # C4
    mapped = {x["source_id"] for x in MAP}
    for r in REQUIRED:
        if r not in mapped:
            problems.append("C4 source ID %s is not in the map" % r)
    for x in MAP:
        for ref in x["refs"]:
            if ref.startswith("observations.json"):
                continue
            if ref not in ids:
                problems.append("C4 map entry %s refers to unknown claim %s" % (x["source_id"], ref))
    # C5
    spaces = list(DOMAINS)
    if len({json.dumps(v, sort_keys=True) for v in DOMAINS.values()}) != 7:
        problems.append("C5 two domains are identical")
    for n in tnames:
        step = n[len(T):].split(".")[0]
        if step not in spaces:
            continue
        uses = set(decls[n]["typeUses"]) | set(decls[n]["valueUses"])
        for u in uses:
            if u.startswith("Quarks.Core.Types."):
                seg = u.split(".")[3]
                if seg in spaces and seg != step and ".Port." not in u:
                    problems.append("C5 %s uses %s" % (n, u))
            if u.startswith("Quarks.Up.Targets.") and u.split(".")[3] != step:
                problems.append("C5 %s uses another step's target %s" % (n, u))
    out = {
        "edition": 1, "date": "2026-11-30", "writer": "QS-02B, a Claude agent (make_claims.py)",
        "note": ("The up claims frozen as Lean statements (QS-01_plan.md section 4, card 02B): the premise atoms "
                 "Quarks.Core.H.* with their codes and rule-7 labels, the claims with the exact allowed heads per "
                 "claim, the frozen targets with the sha256 of their canonical statement and body (ReadDeps), the "
                 "observables of the Fixes role, and the claim-to-source map. A closure may assume only its claim's "
                 "h_heads; a claim with none is mathematics. Later editions add the other flavours' targets and "
                 "the reserved atoms with their own hashes."),
        "conditions_all": [PART_II, "the gravity paper's premises are held by the author (OP-G1 to OP-G8 do not "
                           "exist); every step that uses RP premise 1, 2, 3 or 5 is conditional on it by name "
                           "(atoms RP_P2, RP_P3, RP_P5; HIST_torsion for OP-G1)",
                           "where a claim names II-unification in its conditions, the published SC or BN stands in "
                           "for II-B and II-U, not yet agreed"],
        "conditions_all_note": "Every claim inherits conditions_all (III-up.md, 'Inputs and their status': 'this "
                               "document is conditional on it in the same way'); it is recorded once here and "
                               "applies to every claim and every target, whether or not the claim repeats it.",
        "atoms": atoms, "reserved_atoms": RESERVED, "label_notes": LABEL_NOTES,
        "qs08_in_atoms": QS08_IN,
        "claims": C, "targets": targets,
        "observables": sorted(n for n in decls if n.startswith("Quarks.Core.Evidence.Obs.")),
        "domains": DOMAINS, "map": MAP,
    }
    json.dump(out, open(os.path.join(Q, "reports", "claims.json"), "w", encoding="utf-8", newline="\n"),
              indent=1, ensure_ascii=False)
    cov = {"unit": "QS-02B", "atoms": len(atoms), "claims": len(C), "targets": len(targets),
           "helpers": len(HELPERS), "map_entries": len(MAP), "required_source_ids": len(REQUIRED),
           "domains": len(DOMAINS), "problems": problems, "passed": not problems}
    json.dump(cov, open(os.path.join(Q, "reports", "QS-02B", "coverage.json"), "w", encoding="utf-8", newline="\n"),
              indent=1, ensure_ascii=False)
    print(json.dumps({k: v for k, v in cov.items() if k != "problems"}))
    for p in problems:
        print(p)
    return 0 if not problems else 1


if __name__ == "__main__":
    sys.exit(main())
