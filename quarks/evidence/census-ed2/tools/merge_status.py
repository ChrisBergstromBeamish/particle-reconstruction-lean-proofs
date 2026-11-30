# -*- coding: utf-8 -*-
"""Merge the three readers' status files, check coverage and statuses, and check every quote against the
listing text the readers worked from (headers.jsonl). Prints problems and a compact list of the rows to review.
Usage: python -I -B -X utf8 merge_status.py <work folder> <show: MEASURED|QUARK-MODEL|NOT-MEASURED|ASSUMED|none>"""
import collections
import csv
import json
import os
import sys

work, show = sys.argv[1], sys.argv[2]
STATUSES = {"MEASURED", "NOT-MEASURED", "QUARK-MODEL", "ASSUMED", "NOT-STATED"}
STRENGTHS = {"", "determined", "favoured", "consistent", "conditional"}
text_of = {}
file_of = {}
for line in open(os.path.join(work, "headers.jsonl"), encoding="utf-8"):
    r = json.loads(line)
    t = " ".join([r["header"]] + [s for _, s in r.get("spin_parity_sections", [])] + [s for _, s in r["body_hits"]])
    for nd in r["nodes"]:
        text_of[nd] = t
        file_of[nd] = r["file"]
rows = []
for i in (1, 2, 3):
    with open(os.path.join(work, "qn_status_part%d.tsv" % i), encoding="utf-8") as fh:
        rd = csv.reader(fh, delimiter="\t", quoting=csv.QUOTE_NONE)
        head = next(rd)
        for rec in rd:
            if not rec or not rec[0].strip():
                continue
            rec = (rec + [""] * 7)[:7]
            rows.append(dict(zip(["entry", "quantity", "status", "strength", "quote", "source", "note"], [x.strip() for x in rec])))
problems = []
seen = collections.Counter((r["entry"], r["quantity"]) for r in rows)
for k, v in seen.items():
    if v != 1:
        problems.append("duplicate %s %s" % k)
missing = [(e, q) for e in text_of for q in ("J", "P", "charge") if (e, q) not in seen]
for r in rows:
    if r["status"] not in STATUSES:
        problems.append("status %s %s %s" % (r["entry"], r["quantity"], r["status"]))
    if r["strength"] not in STRENGTHS:
        problems.append("strength %s %s %s" % (r["entry"], r["quantity"], r["strength"]))
    if r["entry"] not in text_of:
        problems.append("unknown entry %s" % r["entry"])
        continue
    if r["quote"]:
        for part in r["quote"].split(" … "):
            p = part.strip().strip("…").strip()
            if p and p not in text_of[r["entry"]]:
                problems.append("quote not found %s %s: %s" % (r["entry"], r["quantity"], p[:80]))
print("rows", len(rows), "entries", len(set(r["entry"] for r in rows)), "missing", missing[:10], "problems", len(problems))
for p in problems[:30]:
    print("  ", p)
print("status counts", collections.Counter((r["quantity"], r["status"]) for r in rows))
if show != "none":
    for r in rows:
        if r["status"] == show:
            print("%s|%s|%s|%s|%s" % (r["entry"], r["quantity"], r["strength"], r["quote"][:170], r["note"][:110]))
