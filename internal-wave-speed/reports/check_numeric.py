"""Recompute SPEED-1 comparisons from the frozen ledger and its two particle tables."""
import argparse
import hashlib
import json
import math
import re
from collections import Counter
from fractions import Fraction
from pathlib import Path

REPORTS = Path(__file__).resolve().parent
ROOT = REPORTS.parent.parent
C = 299792458.0
H = 6.62607015e-34
EV = 1.602176634e-19
HBAR = H / (2 * math.pi)
HC = HBAR * C / (1e6 * EV) * 1e15  # MeV fm
NUM = r"\d+(?:\.\d+)?"
WINDOWS = [(5.284, 5.302), (8.81, 11.13), (504.9, 508.7), (17760, 17772)]


def length(fm):
    return {"m": fm * 1e-15, "fm": fm}


def read_table(bundle, name, ledger):
    raw = (bundle / name).read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == ledger["bundle"]["files"][name], name
    frozen = name == "particles_summary.md"
    rows = []
    for line in raw.decode("utf-8-sig").splitlines():
        if not line.startswith("| "):
            continue
        col = [cell.strip() for cell in line.strip("|").split("|")]
        if col[0] in ("Entry", "Name in the documents"):
            continue
        key, particle, charge, spin, energy = (
            [col[i] for i in (1, 2, 4, 7, 12)] if frozen
            else [col[i] for i in (0, 1, 3, 6, 10)]
        )
        if not energy:
            kind = "blank"
        elif key.startswith("Q"):
            kind = "scheme"
        elif energy.startswith("<"):
            kind = "limit"
        elif " - i " in energy:
            kind = "pole"
        elif "(range)" in energy:
            kind = "range"
        elif energy.startswith("~"):
            kind = "approx"
        else:
            kind = "point"
        mev = None
        if kind in ("point", "approx", "range", "pole"):
            raw_value = energy.split(" [")[0]
            nums = re.findall(NUM, raw_value)
            if kind != "range" or len(nums) == 3:
                assert "MeV" in raw_value or "GeV" in raw_value, raw_value
                mev = float(nums[1 if kind == "range" else 0])
                mev *= 1000 if "GeV" in raw_value else 1
                assert mev > 0
        rows.append((key, particle, charge, spin, kind, mev))
    return rows


def compatibility(rows, Lq, a_spin):
    # An explicit owned-energy budget for the measured comparisons. Where the listing
    # leaves j unresolved it contributes no tested spin floor. The other five stores
    # have no measured nonzero unit on these tags. Their conditional floors are covered
    # for arbitrary finite numerators by shared_sizes.
    worst = None
    n = 0
    for key, name, charge, spin, kind, energy in rows:
        if energy is None:
            continue
        q = abs(Fraction(charge)) if charge and charge != "?" else 0
        if spin == "2++ or 4":
            l = 8  # Both alternatives pass if the larger one passes.
        elif spin == ">=5/2":
            l = 5  # A witness at the listed lower endpoint.
        elif spin in ("", "?"):
            l = 0  # No tested spin floor for this row.
        else:
            l = 2 * Fraction(spin)
        assert l >= 0 and int(l) == l
        eq = float(q) * math.pi * HC / Lq
        es = math.sqrt(l * (l + 2)) * HC / a_spin
        residual = energy - eq - es
        assert residual >= 0, (name, kind)
        if worst is None or residual < worst["remaining_MeV"]:
            worst = {"entry": key, "whole": name, "remaining_MeV": residual}
        n += 1
    return {"central_locations_checked": n, "least_remaining": worst}


def main(bundle):
    ledger_path = ROOT / "quarks/reports/observations.json"
    raw = ledger_path.read_bytes()
    ledger = json.loads(raw)
    rows = {row["id"]: row for row in ledger["rows"]}
    assert ledger["edition"] == 1 and ledger["predicate_rows"]["restEnergy"].startswith("none")
    ids = ["S003M", "S004M", "S035M", "S016M", "S000M", "S066MAE", "S066MNE",
           "S066MNM", "S066MNT", "S067DM3", "S067DM1", "S126M"]
    source_rows = {}
    for key in ids:
        row = rows["PDG-" + key]
        assert row["label"] == "IMPORT"
        source_rows[key] = {col: row.get(col) for col in ("id", "source", "label", "value", "reduction")}
    assert rows["ROSTER-H01a-Q"]["label"] == rows["SPIN-H01a"]["label"] == "OBSERVED"
    selected = {}
    for key in ids[:4]:
        value = source_rows[key]["value"]
        match = re.match(rf"({NUM})\s*\+-\s*({NUM}) MeV", value)
        assert match, value
        energy, sigma = map(float, match.groups())
        bound = math.pi * HC / energy
        selected[key] = {
            "evaluated_MeV": energy, "standard_uncertainty_MeV": sigma,
            "unit_charge_CAP_central": length(bound),
            "linearized_uncertainty_fm_from_energy_only": bound * sigma / energy,
            "one_action_doublet_CAP_per_sS_over_hbar": length(math.sqrt(3) * HC / energy),
        }
    # These are two different calibrations. The historical coefficient comes from the
    # selected oil-step and sodium-slope reductions in the manuscript's own units.
    delta = 4.774e-10
    slope = 4.128e-15
    s_hist = delta * slope / (600 * math.pi) * 1e-7
    assert math.isclose(s_hist, 1.045493e-34, rel_tol=5e-7)
    electron = selected["S003M"]["unit_charge_CAP_central"]["fm"]
    Lq = 4 * electron
    a_spin = 1e11  # fm per s_S/hbar, precisely 100 micrometres in that ratio
    tables = {}
    expected_counts = [(78, 8, 0, 1, 1, 13, 9), (622, 305, 75, 1, 2, 12, 153)]
    for name, counts in zip(("particles_summary.md", "all_particles_2026.md"), expected_counts):
        table = read_table(bundle, name, ledger)
        kinds = Counter(row[4] for row in table)
        assert tuple(kinds[k] for k in ("point", "range", "approx", "pole", "limit", "scheme", "blank")) == counts
        points = [row for row in table if row[4] == "point"]
        lightest = min(row[-1] for row in points)
        assert math.isclose(lightest, selected["S003M"]["evaluated_MeV"])
        tables[name] = {
            "counts": dict(kinds), "distinct_point_values": len({row[-1] for row in points}),
            "minimum_point_MeV": lightest,
            "greatest_unit_charge_weighted_floor_fm": max(
                abs(float(Fraction(row[2]))) * math.pi * HC / row[-1]
                for row in points if row[2] not in ("", "?")),
            **compatibility(table, Lq, a_spin),
        }
        assert math.isclose(tables[name]["greatest_unit_charge_weighted_floor_fm"], electron)
    ends = {"S066MAE": (0.45, 90), "S066MNE": (27, 90),
            "S066MNM": (0.19e6, 90), "S066MNT": (18.2e6, 95)}
    spin_limits = {}
    for key, (ev, cl) in ends.items():
        row_value = source_rows[key]["value"]
        listed = re.search(rf"<\s*({NUM})\s*(MeV|eV)", row_value)
        assert listed and math.isclose(float(listed[1]) * (1e6 if listed[2] == "MeV" else 1), ev)
        spin_limits[key] = {"upper_eV": ev, "coverage_percent": cl,
                            "conditional_lower_per_sS_over_hbar": length(math.sqrt(3) * HC * 1e6 / ev)}
    higgs_text = source_rows["S126M"]["value"]
    higgs = re.match(rf"({NUM})\s*\+-\s*({NUM}) GeV", higgs_text)
    assert higgs and float(higgs[1]) == 125.13, higgs_text
    # The same PDG ID has two ordering reductions. The flat ledger row prints one,
    # so check both central inputs against the dated primary bundle extract itself.
    nu_raw = (bundle / "neutrinos.md").read_bytes()
    assert hashlib.sha256(nu_raw).hexdigest() == ledger["bundle"]["files"]["neutrinos.md"]
    nu_text = nu_raw.decode("utf-8")
    assert "0.002445+-0.000023 eV**2" in nu_text and "-0.00252" in nu_text
    assert "7.60" in source_rows["S067DM3"]["value"]
    # Illustrative absolute energies, keeping each of the two separate ordering reductions.
    # Both triples obey the endpoint for ANY nonnegative normalized electron weights.
    neutrinos = {}
    for ordering, delta32 in (("normal", 0.002445), ("inverted", -0.00252)):
        d2 = 0.01**2 + (0.000076 if delta32 > 0 else -delta32)
        energies = [math.sqrt(d2 - 0.000076), math.sqrt(d2), math.sqrt(d2 + delta32)]
        assert math.isclose(energies[1]**2 - energies[0]**2, 0.000076)
        assert math.isclose(energies[2]**2 - energies[1]**2, delta32)
        floor = math.sqrt(3) * HC * 1e6 / a_spin
        assert floor < min(energies) and max(energies) < 0.45
        neutrinos[ordering] = {"witness_eV": energies, "shared_doublet_floor_eV": floor,
                               "upper_on_effective_eV_for_all_weights": max(energies)}
    # Review round (R13): the normal-ordering summary value used above, with its locator.
    source_rows["S067DM1-NO"] = {
        "id": "PDG-S067DM1", "source": "III-pat/neutrinos.md line 1528", "label": "IMPORT",
        "value": "0.002445+-0.000023 eV**2",
        "reduction": "the listing's value type FC, assuming normal ordering"}
    # Review round (R13): 600 pi = 2 pi 300 carries the 1916 paper's 300 V per statvolt.
    exact = 300 / 299.792458
    statvolt_exact = {
        "ratio_300_over_299_792458": exact, "historical_action_J_s": s_hist * exact,
        "historical_line_one_MeV": length(math.pi * HC * s_hist * exact / HBAR),
        "historical_electron_CAP": length(electron * s_hist * exact / HBAR)}
    # Review round (R2): the same premises bound a rate without SPEED-C, RP2 or SIZE-S.
    rate_bounds = {
        "electric_vQ_over_LQ_max_per_s_at_sQ_hbar":
            selected["S003M"]["evaluated_MeV"] * 1e6 * EV / (math.pi * HBAR),
        "spin_sS_OmegaS_max_eV_on_S066MAE": 0.45 / math.sqrt(3)}
    rate, gaps = 5.29, (1, 2, 96, 3358)
    assert all(lo <= rate * d <= hi for d, (lo, hi) in zip(gaps, WINDOWS))
    assert all((rate / 2) * (2 * d) == rate * d for d in gaps)
    data = {
        "unit": "SPEED-1", "ledger_sha256": hashlib.sha256(raw).hexdigest(),
        "ledger_rows": len(rows), "observed_rows": sum(r["label"] == "OBSERVED" for r in rows.values()),
        "eligible_whole_rest_energy_rows": 0, "evaluations_are_anchors": False,
        "comparison_inputs": source_rows, "C_m_per_s_on_RP2": C, "h_SI": H, "eV_J": EV,
        "hbar_c_MeV_fm": HC, "line_at_one_MeV": length(math.pi * HC),
        "periodic_at_one_MeV_per_action_ratio": length(HC),
        "twisted_common_phase_at_one_MeV_per_action_ratio": length(HC / 2),
        "doublet_at_one_MeV_per_action_ratio": length(math.sqrt(3) * HC),
        "scalar_inventory_S126M_conditional_per_unit_sI_over_hbar": length(HC / (1000 * float(higgs[1]))),
        "historical_action_J_s": s_hist, "historical_electron_CAP": length(electron * s_hist / HBAR),
        "historical_line_one_MeV": length(math.pi * HC * s_hist / HBAR),
        "historical_fractional_uncertainties_oil_slope": [0.009 / 4.774, 0.005],
        "historical_with_exact_statvolt": statvolt_exact,
        "rate_bounds_without_speed_c": rate_bounds,
        "evaluated_tag_bounds": selected, "spin_endpoint_comparisons": spin_limits,
        "flavour_windows": {"units": "rad/ns", "maximum": 5087 / 960,
                            "minimum_length": length(math.pi * C * 1e6 / (5087 / 960)),
                            "witness_gaps": gaps, "witness_spacing": rate},
        "finite_joint_witness": {"electric_length": length(Lq),
                                 "spin_radius_per_sS_over_hbar": length(a_spin), "tables": tables,
                                 "neutrinos_evaluated_orderings": neutrinos,
                                 "photon": {"internal_spin_eV": 0, "externally_carried_helicity": True}},
        "result": "PASS",
    }
    (REPORTS / "numeric.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(f"SPEED-1 numeric PASS. {len(rows)} ledger rows; frozen and wider point rows 78 and 622.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="the frozen III-pat evidence directory")
    main(parser.parse_args().bundle)
