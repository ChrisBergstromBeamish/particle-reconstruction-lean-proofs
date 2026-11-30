"""DELTA-1 review, part 3: sensitivity of the decisive quantities to an
angle-dependent shift of 1% per anchor row (the level at which Pavan's varied
setups agree, a GEANT-acceptance systematic not inside the point errors), and to
the Coulomb-size shift of up to 1.0% suggested by the secondary Bussey values
near 194 MeV (comparison only).  Worst case over independent +-1% shifts of the
three anchor rows."""

import csv
import itertools
import json
import math
from collections import defaultdict
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PAVAN = HERE.parents[2] / "quarks" / "evidence" / "III-delta" / "pavan2001_TRIUMF_piplus_p_dsdo.csv"


def sets():
    g = defaultdict(list)
    with PAVAN.open(encoding="utf-8-sig", newline="") as f:
        for r in csv.DictReader(f):
            if r["dsigma_dOmega_cm_mb_per_sr"]:
                g[(float(r["T_pi_MeV"]), r["target"], r["arm_set_identified_by_this_agent"])].append(
                    (float(r["angle_cm_deg"]), float(r["dsigma_dOmega_cm_mb_per_sr"])))
    return {k: sorted(v) for k, v in sorted(g.items())}


def abc(pts, ys):
    x = np.cos(np.radians([p[0] for p in pts]))
    left, right = 0, len(pts) - 1
    mid = min(range(1, len(pts) - 1), key=lambda i: abs(x[i] - (x[left] + x[right]) / 2))
    idx = [left, mid, right]
    V = np.vstack([np.ones(3), x[idx], x[idx] ** 2]).T
    return np.linalg.solve(V, np.array([ys[i] for i in idx])), idx


def main():
    out = []
    for key, pts in sets().items():
        ys = [p[1] for p in pts]
        (a, b, c), idx = abc(pts, ys)
        base_m = a - c / 3 - 3 * b * b / (16 * c)
        base_r = c / a
        hi_m, lo_r, hi_r = -math.inf, math.inf, -math.inf
        for signs in itertools.product((-1, 1), repeat=3):
            y2 = list(ys)
            for i, s in zip(idx, signs):
                y2[i] *= 1 + 0.01 * s
            (a2, b2, c2), _ = abc(pts, y2)
            hi_m = max(hi_m, a2 - c2 / 3 - 3 * b2 * b2 / (16 * c2))
            lo_r = min(lo_r, c2 / a2)
            hi_r = max(hi_r, c2 / a2)
        out.append(dict(set=list(key), margin=base_m, margin_max_under_1pct=hi_m, c_over_a=base_r,
                        c_over_a_range_under_1pct=[lo_r, hi_r]))
    (HERE / "review_check3.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    for o in out:
        print(o["set"], "margin %+.3f -> max %+.3f" % (o["margin"], o["margin_max_under_1pct"]),
              "c/a %.3f in [%.3f, %.3f]" % (o["c_over_a"], *o["c_over_a_range_under_1pct"]))


if __name__ == "__main__":
    main()
