"""DELTA-1. Reproduce the Pavan comparison from the hash-pinned local tables."""

import argparse
import csv
import hashlib
import json
import math
import re
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path


HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parents[1] / "quarks" / "evidence" / "III-delta"
MANIFEST_SHA256 = "56df8cc16ed60d653d74ca34909547d7609009fd305d33ef52022cc24e597f62"
PAVAN = "pavan2001_TRIUMF_piplus_p_dsdo.csv"
ANGLE_BOUND_DEG = 0.1


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest():
    manifest = EVIDENCE / "MANIFEST.txt"
    if sha256(manifest) != MANIFEST_SHA256:
        raise ValueError("III-delta evidence edition changed")
    entries = {}
    for line in manifest.read_text(encoding="utf-8-sig").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([\w.-]+)", line)
        if match:
            digest, name = match.groups()
            if name in entries or sha256(EVIDENCE / name) != digest:
                raise ValueError(f"Invalid manifest entry for {name}")
            entries[name] = digest
    files = {p.name for p in EVIDENCE.iterdir() if p.is_file()} - {manifest.name}
    if entries.keys() != files or PAVAN not in entries:
        raise ValueError("Incomplete III-delta manifest")
    return entries


@dataclass(frozen=True)
class Point:
    line: int
    theta: float
    y: float
    sigma: float

    @property
    def x(self):
        return math.cos(math.radians(self.theta))

    @property
    def dx(self):
        return math.sin(math.radians(self.theta)) * math.radians(ANGLE_BOUND_DEG)


def dot(left, right):
    return sum(a*b for a, b in zip(left, right, strict=True))


def variance(weights, sigmas):
    return sum((w*s)**2 for w, s in zip(weights, sigmas, strict=True))


def covariance(rows, sigmas):
    return [[sum(a*b*s*s for a, b, s in zip(u, v, sigmas, strict=True))
             for v in rows] for u in rows]


def quad_form(matrix, v):
    return dot(v, [dot(row, v) for row in matrix])


# Pure middle-pair shapes up to a constant factor (README section 1):
# degree one 1, degree three 4*(1+3x^2)/4, degree five 4*(1-2x^2+5x^4)/4.
# Each carries the stationary points of f inside [-1, 1] for the angle extrema.
SHAPES = {
    "flat": dict(f=lambda x: 1.0, df=lambda x: 0.0, stationary=[0.0]),
    "cubic": dict(f=lambda x: 1+3*x*x, df=lambda x: 6*x, stationary=[0.0]),
    "quintic": dict(f=lambda x: 1-2*x*x+5*x**4, df=lambda x: -4*x+20*x**3,
                    stationary=[-1/math.sqrt(5), 0.0, 1/math.sqrt(5)]),
}


def pure_comparison(points, norm, cubic, shape=None):
    # K is the value at x = 0 in K f(x). A measured row fixes K.
    # Review R3/R5: `shape` selects a SHAPES entry (degree five added); the
    # original calls pass cubic=True/False and give identical results.
    spec = SHAPES[shape or ("cubic" if cubic else "flat")]
    f, df = spec["f"], spec["df"]

    def f_bounds(point):
        left, right = [math.cos(math.radians(point.theta + d))
                       for d in (-ANGLE_BOUND_DEG, ANGLE_BOUND_DEG)]
        values = [f(left), f(right)]
        values += [f(s) for s in spec["stationary"] if right <= s <= left]
        return min(values), max(values)

    def scale_feasible(t):
        # One K with |y_i - K f_i| <= t sigma_i for some f_i in its angle range.
        lo = max((p.y-t*p.sigma)/f_bounds(p)[1] for p in points)
        hi = min((p.y+t*p.sigma)/f_bounds(p)[0] for p in points)
        return lo <= hi

    def point_errors_needed():
        # Review R5: the least number of quoted point errors (minimax).
        low, high = 0.0, 1e4
        for _ in range(200):
            mid = (low+high)/2
            if scale_feasible(mid):
                high = mid
            else:
                low = mid
        return high

    ref = min(points, key=lambda p: abs(p.theta-90))
    k = ref.y/f(ref.x)
    dk = ref.sigma/f(ref.x)
    k_angle = abs(k*df(ref.x)*ref.dx/f(ref.x))
    samples = []
    intervals = []
    for p in points:
        ratio = f(p.x)/f(ref.x)
        prediction = k*f(p.x)
        residual = p.y-prediction
        sigma = math.hypot(p.sigma, ratio*ref.sigma) if p != ref else 0.0
        dangle = (abs(k*df(p.x)*p.dx) + ratio*abs(k*df(ref.x)*ref.dx)) if p != ref else 0.0
        samples.append(dict(line=p.line, prediction=prediction, residual=residual,
                            residual_point_sigma=sigma, residual_norm_sigma=norm*abs(residual),
                            residual_angle_bound_linear=dangle, residual_fraction=residual/p.y))
        f_min, f_max = f_bounds(p)
        intervals.append(((p.y-p.sigma)/f_max, (p.y+p.sigma)/f_min))

    # Every adequate scale must be in every interval. The quotient of extrema
    # also bounds the fractional remainder at at least one measured angle.
    q = [p.y/f(p.x) for p in points]
    lower = max(lo for lo, _ in intervals)
    upper = min(hi for _, hi in intervals)
    i_hi = max(range(len(q)), key=q.__getitem__)
    i_lo = min(range(len(q)), key=q.__getitem__)
    return dict(K=k, K_point_sigma=dk, K_norm_sigma=norm*k, K_angle_bound_linear=k_angle,
                anchor_line=ref.line, anchor_deg=ref.theta,
                scaled_reading_max_line=points[i_hi].line, scaled_reading_min_line=points[i_lo].line,
                largest_lower_K=lower, smallest_upper_K=upper,
                compatible_with_point_and_angle_intervals=lower <= upper,
                fractional_remainder_lower_bound=(max(q)-min(q))/(max(q)+min(q)),
                fractional_remainder_lower_bound_with_errors=max(0.0, (lower-upper)/(lower+upper)),
                point_errors_needed_with_angle_ranges=point_errors_needed(),
                plot=samples)


def lagrange_columns(anchors):
    xs = [p.x for p in anchors]
    columns = []
    for i, xi in enumerate(xs):
        xj, xk = [x for j, x in enumerate(xs) if j != i]
        d = (xi-xj)*(xi-xk)
        columns.append([xj*xk/d, -(xj+xk)/d, 1/d])
    return columns


def quadratic_comparison(points, norm):
    left, right = points[0], points[-1]
    mid = min(points[1:-1], key=lambda p: abs(p.x-(left.x+right.x)/2))
    anchors = [left, mid, right]
    sigmas = [p.sigma for p in anchors]
    columns = lagrange_columns(anchors)
    rows = list(zip(*columns, strict=True))
    beta = [dot(row, [p.y for p in anchors]) for row in rows]
    a, b, c = beta
    point_cov = covariance(rows, sigmas)
    norm_cov = [[norm*norm*u*v for u in beta] for v in beta]
    # At fixed measured y the sensitivities satisfy V dβ = -diag(q') dx.
    angle_terms = [(b+2*c*p.x)*p.dx for p in anchors]
    angle_bound = [sum(abs(w*s) for w, s in zip(row, angle_terms, strict=True)) for row in rows]

    samples = []
    residual_weights = []
    held_out = []
    for p in points:
        xrow = [1, p.x, p.x*p.x]
        value = dot(xrow, beta)
        w = [dot(xrow, col) for col in columns]
        if p in anchors:
            if not math.isclose(value, p.y, abs_tol=1e-10):
                raise ArithmeticError("Lagrange inverse did not reproduce an input")
            sigma, angle = 0.0, 0.0
        else:
            sigma = math.sqrt(p.sigma**2+variance(w, sigmas))
            angle = abs((b+2*c*p.x)*p.dx) + sum(abs(u*v) for u, v in zip(w, angle_terms, strict=True))
            held_out.append(p)
            residual_weights.append(w)
        r = p.y-value
        samples.append(dict(line=p.line, role="fix" if p in anchors else "test",
                            prediction=value, residual=r, residual_point_sigma=sigma,
                            residual_norm_sigma=norm*abs(r), residual_angle_bound_linear=angle))

    residual_cov = covariance(residual_weights, sigmas)
    for i, p in enumerate(held_out):
        residual_cov[i][i] += p.sigma**2

    def derived(value, gradient):
        return dict(value=value, point_sigma=math.sqrt(max(0, quad_form(point_cov, gradient))),
                    norm_sigma=norm*abs(value),
                    angle_bound_linear=sum(abs(dot(gradient, col)*s)
                                           for col, s in zip(columns, angle_terms, strict=True)))

    # Inverse of the conditional coherent two-amplitude calculation.
    s2 = a-c/3
    p2 = 4*c/3
    split = dict(linear_square=derived(s2, [1, 0, -1/3]),
                 cubic_square=derived(p2, [0, 0, 4/3]),
                 real_cross_product=derived(b/2, [0, 0.5, 0]))
    if c > 0:
        margin = s2-3*b*b/(16*c)
        split["phase_feasibility_margin"] = derived(margin, [1, -3*b/(8*c), -1/3+3*b*b/(16*c*c)])
    split["central_coefficients_realizable"] = p2 >= 0 and s2 >= 0 and b*b <= 4*p2*s2
    if c > 0:
        m = split["phase_feasibility_margin"]
        m["in_point_errors"] = m["value"]/m["point_sigma"]
    # Review R1/R3/R6: the ratio c/a with the full point covariance. A common
    # multiplicative scale cancels in the ratio, so its normalization sigma is 0.
    ratio = derived(c/a, [-c/(a*a), 0, 1/a])
    ratio["norm_sigma"] = 0.0
    ratio["point_errors_from_3"] = (c/a-3)/ratio["point_sigma"]
    ratio["point_errors_from_0"] = (c/a)/ratio["point_sigma"]
    if c > 0:
        ratio["scalar_form_bound"] = 3/(1+9*b*b/(16*c*c))
    c_errors = c/math.sqrt(point_cov[2][2])
    return dict(anchor_lines=[p.line for p in anchors], anchor_angles_deg=[p.theta for p in anchors],
                c_over_a=ratio, c_in_point_errors=c_errors,
                abc=beta, point_cov=point_cov, norm_cov=norm_cov,
                point_sigma=[math.sqrt(point_cov[i][i]) for i in range(3)],
                norm_sigma=[norm*abs(v) for v in beta], angle_bound_linear=angle_bound,
                held_out_lines=[p.line for p in held_out], held_out_point_cov=residual_cov,
                coherent_inverse=split, plot=samples)


def peak_coherence_intervals(peak):
    # A point-box implication at the nominal LH2 angles. For r=1/20,
    # |s-rp|² = a-b/20-33c/100. Lagrange columns give its exact data weights.
    rows = peak["LH2"]["plot_rows"]
    readings = {r["theta_deg"]: Point(r["csv_line"], r["theta_deg"], r["dsdo"], r["point_sigma"])
                for r in rows}
    anchors = [readings[angle] for angle in (74.8, 110.9, 129.0)]
    weights = [dot([1, -1/20, -33/100], col) for col in lagrange_columns(anchors)]
    upper = sum(w*p.y+abs(w)*p.sigma for w, p in zip(weights, anchors))
    # Existence certificate in the published point AND angle boxes. These
    # endpoints test feasibility only. The point estimates use the printed rows.
    offsets = {74.8: -ANGLE_BOUND_DEG, 110.9: -ANGLE_BOUND_DEG, 129.0: ANGLE_BOUND_DEG}
    corners = [Point(p.line, p.theta+offsets[p.theta], p.y+sign*p.sigma, p.sigma)
               for p, sign in zip(anchors, (-1, 1, -1))]
    q = quadratic_comparison(corners, 0.025)
    a, b, c = q["abc"]
    witness_rows = []
    for p in readings.values():
        dt = offsets.get(p.theta, 0)
        x = math.cos(math.radians(p.theta+dt))
        residual = a+b*x+c*x*x-p.y
        if abs(residual) > p.sigma+1e-10:
            raise ArithmeticError("LH2 interval witness is outside a point interval")
        witness_rows.append(dict(csv_line=p.line, nominal_deg=p.theta, shift_deg=dt,
                                 predicted_minus_observed=residual, point_sigma=p.sigma))
    ch = peak["2 mm CH2"]
    if (not q["coherent_inverse"]["central_coefficients_realizable"] or upper >= 0 or
        not ch["quadratic"]["coherent_inverse"]["central_coefficients_realizable"] or
        any(abs(r["quadratic"]["residual"]) > r["point_sigma"]+1e-10 for r in ch["plot_rows"])):
        raise ArithmeticError("Peak coherent-shape certificate failed")
    return dict(LH2_nominal=dict(lines=[p.line for p in anchors], square_weights=weights,
                                  square_upper_mb_sr=upper, r=1/20),
                LH2_with_angle_ranges=dict(abc=q["abc"], rows=witness_rows,
                                           phase_feasibility_margin=q["coherent_inverse"]["phase_feasibility_margin"]["value"]),
                CH2_nominal="The principal three-row inverse itself lies in all six point intervals and the amplitude cone.")


def analyse():
    hashes = check_manifest()
    groups = defaultdict(list)
    deleted = []
    with (EVIDENCE / PAVAN).open(encoding="utf-8-sig", newline="") as stream:
        for line, r in enumerate(csv.DictReader(stream), start=2):
            if not r["dsigma_dOmega_cm_mb_per_sr"]:
                deleted.append(dict(line=line, energy_MeV=float(r["T_pi_MeV"]),
                                    theta_deg=float(r["angle_cm_deg"]), note=r["note"]))
                continue
            key = (float(r["T_pi_MeV"]), r["target"], r["detection"], r["arm_set_identified_by_this_agent"])
            groups[key].append((Point(line, float(r["angle_cm_deg"]), float(r["dsigma_dOmega_cm_mb_per_sr"]),
                                      float(r["point_uncertainty_mb_per_sr"])), r))

    sets = []
    for (energy, target, detection, arm), entries in sorted(groups.items()):
        table, = {r["source_table_arXiv_nucl-ex_0103006"] for _, r in entries}
        energy_error, = {float(r["T_pi_uncertainty_MeV"]) for _, r in entries}
        norm_percent, = {float(r["normalization_uncertainty_percent"]) for _, r in entries}
        points = sorted((p for p, _ in entries), key=lambda p: p.theta)
        norm = norm_percent/100
        flat = pure_comparison(points, norm, False)
        curved = pure_comparison(points, norm, True)
        quintic = pure_comparison(points, norm, False, shape="quintic")
        quadratic = quadratic_comparison(points, norm)
        plot_rows = []
        for p, one, three, five, both in zip(points, flat.pop("plot"), curved.pop("plot"),
                                            quintic.pop("plot"), quadratic.pop("plot"), strict=True):
            plot_rows.append(dict(csv_line=p.line, measurement_label="OBSERVED",
                                  theta_deg=p.theta, cos_theta=p.x, dsdo=p.y,
                                  point_sigma=p.sigma, common_norm_sigma=norm*p.y,
                                  degree_one=one, degree_three=three, quadratic=both,
                                  degree_five=five))
        sets.append(dict(energy_MeV=energy, energy_sigma_MeV=energy_error, target=target, detection=detection,
                         arm_set=arm, source_table=table, norm_percent=norm_percent, count=len(points),
                         degree_one=flat, degree_three=curved, quadratic=quadratic, plot_rows=plot_rows,
                         degree_five=quintic))

    peak = {s["target"]: s for s in sets if s["energy_MeV"] == 193.15}
    lh, ch = peak["LH2"]["plot_rows"], peak["2 mm CH2"]["plot_rows"]
    offsets = []
    for l, c in zip(lh, ch, strict=True):
        if l["theta_deg"] != c["theta_deg"]:
            raise ValueError("Peak target comparison requires matched angles")
        offsets.append(100*(c["dsdo"]/l["dsdo"]-1))
    total = sum(s["count"] for s in sets)
    if (total, len(deleted), len(groups)) != (107, 1, 18):
        raise ValueError("Unexpected coverage for the pinned Pavan edition")

    # Review R1, R3, R5, R6: the cos^2 test, the scalar-form margin and the
    # minimax point errors, set by set.
    def label(s):
        return f'{s["energy_MeV"]} MeV {s["target"]} {s["arm_set"]}'
    two_arm = [s for s in sets if s["arm_set"] != "single-arm"]
    margins = [(s, s["quadratic"]["coherent_inverse"]["phase_feasibility_margin"]) for s in sets]
    above = [(s, m) for s, m in margins if s["energy_MeV"] > 193.15]
    at_or_below = [(s, m) for s, m in margins if s["energy_MeV"] <= 193.15]
    needed = {k: [s[k]["point_errors_needed_with_angle_ranges"] for s in sets]
              for k in ("degree_one", "degree_three", "degree_five")}
    best_pure = [min(("degree_one", "degree_three", "degree_five"),
                     key=lambda k: s[k]["point_errors_needed_with_angle_ranges"]) for s in sets]
    cos2_test = dict(
        c_positive_sets=sum(s["quadratic"]["abc"][2] > 0 for s in sets),
        min_c_in_point_errors_two_arm=min(s["quadratic"]["c_in_point_errors"] for s in two_arm),
        c_in_point_errors_single_arm={label(s): s["quadratic"]["c_in_point_errors"]
                                      for s in sets if s not in two_arm},
        peak_c_over_a={s["target"]: dict(value=s["quadratic"]["c_over_a"]["value"],
                                          point_sigma=s["quadratic"]["c_over_a"]["point_sigma"],
                                          angle_bound_linear=s["quadratic"]["c_over_a"]["angle_bound_linear"],
                                          point_errors_from_3=s["quadratic"]["c_over_a"]["point_errors_from_3"],
                                          point_errors_from_0=s["quadratic"]["c_over_a"]["point_errors_from_0"])
                       for s in sets if s["energy_MeV"] == 193.15},
        scalar_margin_negative_above_peak=sum(m["value"] < 0 for _, m in above),
        sets_above_peak=len(above),
        scalar_margin_in_point_errors_above_peak=[min(m["in_point_errors"] for _, m in above),
                                                  max(m["in_point_errors"] for _, m in above)],
        scalar_margin_in_point_errors_at_or_below_peak=[min(m["in_point_errors"] for _, m in at_or_below),
                                                        max(m["in_point_errors"] for _, m in at_or_below)],
        point_errors_needed_range={k: [min(v), max(v)] for k, v in needed.items()},
        degree_three_least_discrepant_sets=sum(k == "degree_three" for k in best_pure))
    return dict(unit="DELTA-1", evidence="quarks/evidence/III-delta", manifest_sha256=MANIFEST_SHA256,
                verified_sha256=hashes, primary_csv=PAVAN, units="mb/sr, degrees in the pion c.m., MeV lab kinetic energy",
                tested_shapes=["K", "K*(1+3*x^2)", "K*(1-2*x^2+5*x^4)", "a+b*x+c*x^2"],
                uncertainty="Independent quoted point errors within a set for propagation. One common scale per set. "
                            "Angle sensitivity bounds use ±0.1 degree. Energy is a shared run coordinate. "
                            "Pure-shape interval checks include exact angle extrema and one point error per value.",
                counts=dict(verified_files=len(hashes), values=total, deleted=len(deleted), sets=len(sets),
                            energies=len({s["energy_MeV"] for s in sets}),
                            peak_values=len(ch)+len(lh), held_out_quadratic=total-3*len(sets),
                            sets_incompatible_flat=sum(not s["degree_one"]["compatible_with_point_and_angle_intervals"]
                                                       for s in sets),
                            sets_incompatible_cubic=sum(not s["degree_three"]["compatible_with_point_and_angle_intervals"]
                                                        for s in sets),
                            sets_incompatible_quintic=sum(not s["degree_five"]["compatible_with_point_and_angle_intervals"]
                                                          for s in sets)),
                cos2_test=cos2_test,
                deleted=deleted, peak_CH2_excess_percent_in_angle_order=offsets,
                peak_coherence_intervals=peak_coherence_intervals(peak), sets=sets)


def draw_peak(sets):
    from reportlab.graphics import renderSVG
    from reportlab.graphics.charts.lineplots import LinePlot
    from reportlab.graphics.shapes import Circle, Drawing, Line, String
    from reportlab.lib.colors import HexColor, white

    drawing = Drawing(760, 300)
    ink, blue, orange, grey = map(HexColor, ("#172129", "#006891", "#a44805", "#596670"))
    peak = {s["target"]: s for s in sets if s["energy_MeV"] == 193.15}
    for panel, target in enumerate(("LH2", "2 mm CH2")):
        s = peak[target]
        rows = s["plot_rows"]
        a, b, c = s["quadratic"]["abc"]
        chart = LinePlot()
        chart.x, chart.y = 55 + 375*panel, 65
        chart.width, chart.height = 291, 185
        angles = [rows[0]["theta_deg"] + (rows[-1]["theta_deg"]-rows[0]["theta_deg"])*i/160
                  for i in range(161)]
        cosines = [math.cos(math.radians(t)) for t in angles]
        chart.data = [
            [(t, s["degree_one"]["K"]) for t in angles],
            [(t, s["degree_three"]["K"]*(1+3*x*x)) for t, x in zip(angles, cosines)],
            [(t, a+b*x+c*x*x) for t, x in zip(angles, cosines)]]
        chart.xValueAxis.valueMin, chart.xValueAxis.valueMax = 70, 165
        chart.xValueAxis.valueSteps = [75, 90, 105, 120, 135, 150, 165]
        chart.yValueAxis.valueMin, chart.yValueAxis.valueMax = 0, 32
        chart.yValueAxis.valueSteps = [0, 5, 10, 15, 20, 25, 30]
        for axis in (chart.xValueAxis, chart.yValueAxis):
            axis.labels.fontSize = 9
            axis.strokeColor = grey
            axis.labels.fillColor = ink
        for i, color in enumerate((grey, blue, orange)):
            chart.lines[i].strokeColor = color
            chart.lines[i].strokeWidth = 1.6
        chart.lines[0].strokeDashArray = [3, 3]
        chart.lines[2].strokeDashArray = [6, 3]
        drawing.add(chart)
        for r in rows:
            x = chart.x + chart.width*(r["theta_deg"]-70)/95
            y = chart.y + chart.height*r["dsdo"]/32
            dy = chart.height*r["point_sigma"]/32
            drawing.add(Line(x, y-dy, x, y+dy, strokeColor=ink))
            for end in (y-dy, y+dy):
                drawing.add(Line(x-3, end, x+3, end, strokeColor=ink))
            drawing.add(Circle(x, y, 2, fillColor=white, strokeColor=ink))
        drawing.add(String(chart.x, 279, target, fontSize=14, fontName="Helvetica-Bold", fillColor=ink))
        drawing.add(String(chart.x, 259, "Differential cross section (mb/sr)", fontSize=10))
        drawing.add(String(chart.x+145, 36, "Pion angle (degrees, c.m.)", textAnchor="middle", fontSize=10))
    for x, color, dash, label in ((75, grey, [3, 3], "Pure degree one"),
                                  (253, blue, None, "Pure degree three"),
                                  (447, orange, [6, 3], "Three-row quadratic")):
        drawing.add(Line(x, 13, x+24, 13, strokeColor=color, strokeWidth=1.6, strokeDashArray=dash))
        drawing.add(String(x+30, 9, label, fontSize=10, fillColor=ink))
    svg = renderSVG.drawToString(drawing)
    svg = svg.replace("<title>...</title>", "<title>Peak pion angular distributions at 193.15 MeV</title>")
    svg = svg.replace("<desc>...</desc>",
                      "<desc>Two panels show the six Pavan angles for each target. The constant and cubic "
                      "projection curves intersect the measurement at 91 degrees. The cubic curve rises "
                      "above the data at backward angles. Error bars show the point uncertainties.</desc>")
    (HERE / "peak.svg").write_text(svg, encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plot", action="store_true", help="also render the peak figure using ReportLab")
    args = parser.parse_args()
    result = analyse()
    out = HERE / "compare.json"
    out.write_text(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False)+"\n", encoding="utf-8")
    print(json.dumps(result["counts"]))
    print(json.dumps(result["cos2_test"]))
    for s in result["sets"]:
        if s["energy_MeV"] == 193.15:
            print(s["target"], "abc", s["quadratic"]["abc"], "point sigma", s["quadratic"]["point_sigma"])
    if args.plot:
        draw_peak(result["sets"])
