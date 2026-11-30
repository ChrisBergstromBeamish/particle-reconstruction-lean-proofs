# -*- coding: utf-8 -*-
"""Check that listing_map.txt covers every particle entry of the database and write the fetch lists.
Usage: python -I -B -X utf8 make_fetch_list.py <pdgall-2026.0.sqlite> <tools folder> <number of batches>"""
import os
import sqlite3
import sys

db, tools, nb = sys.argv[1], sys.argv[2], int(sys.argv[3])
con = sqlite3.connect("file:%s?mode=ro" % db.replace("\\", "/"), uri=True)
entries = [r[0] for r in con.execute("select pdgid from pdgid where data_type='PART' order by sort")]
HOLDER = {"Q001": "Q123", "Q002": "Q123", "Q003": "Q123", "S001": "S066", "S002": "S066", "S036": "S066"}
mp = {}
for line in open(os.path.join(tools, "listing_map.txt"), encoding="utf-8"):
    line = line.strip()
    if not line or line.startswith("#"):
        continue
    node, fname = line.split()
    mp[node] = fname
missing = [e for e in entries if HOLDER.get(e, e) not in mp]
print("entries", len(entries), "mapped files", len(set(mp.values())), "missing", missing)
files = sorted(set(mp.values()))
urls = ["https://pdg.lbl.gov/2026/listings/" + f for f in files]
urls += ["https://pdg.lbl.gov/2026/tables/" + f for f in ("rpp2026-sum-gauge-higgs-bosons.pdf", "rpp2026-sum-leptons.pdf",
                                                         "rpp2026-sum-quarks.pdf", "rpp2026-sum-mesons.pdf",
                                                         "rpp2026-sum-baryons.pdf")]
for i in range(nb):
    part = urls[i::nb]
    with open(os.path.join(tools, "fetch_batch_%d.txt" % (i + 1)), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(part) + "\n")
    print("batch", i + 1, len(part))
