# -*- coding: utf-8 -*-
"""Write the review blocks the classifying readers work from: per listing file, the entries it holds (with the
database's own rows, J, P and charge), the listing header, the spin or parity sections and the other sentences.
Usage: python -I -B -X utf8 make_review.py <pdgall-2026.0.sqlite> <headers.jsonl> <output prefix> <parts>"""
import json
import sqlite3
import sys

db, hj, prefix, parts = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
con = sqlite3.connect("file:%s?mode=ro" % db.replace("\\", "/"), uri=True)
rows = [json.loads(l) for l in open(hj, encoding="utf-8")]
blocks = []
for r in rows:
    ent = []
    for nd in r["nodes"]:
        desc = con.execute("select description from pdgid where pdgid=?", (nd,)).fetchone()
        prs = con.execute("select name, charge, quantum_j, quantum_p from pdgparticle where pdgid=? order by id", (nd,)).fetchall()
        ent.append("%s %s: %s" % (nd, desc[0] if desc else "", "; ".join("%s (charge %s, J %s, P %s)" % p for p in prs) or "no particle row"))
    b = ["### FILE %s" % r["file"], "ENTRIES: " + " || ".join(ent),
         "PRINTED STATUS: " + (", ".join(r["printed_status"]) or "(none printed in the header)"),
         "HEADER (page 1): " + r["header"]]
    for pg, sec in r.get("spin_parity_sections", []):
        b.append("SPIN/PARITY SECTION (page %d): %s" % (pg, sec))
    seen = set()
    for pg, s in r["body_hits"]:
        if s in seen:
            continue
        seen.add(s)
        b.append("SENTENCE (page %d): %s" % (pg, s))
    blocks.append("\n".join(b))
n = len(blocks)
for i in range(parts):
    lo, hi = i * n // parts, (i + 1) * n // parts
    with open("%s_%d.txt" % (prefix, i + 1), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n\n".join(blocks[lo:hi]) + "\n")
    print("part", i + 1, "blocks", hi - lo, "chars", sum(len(x) for x in blocks[lo:hi]))
