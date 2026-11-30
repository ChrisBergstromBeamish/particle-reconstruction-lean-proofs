# -*- coding: utf-8 -*-
"""Write MANIFEST.txt for the census edition 2 folder: sha256 of every file under it except MANIFEST.txt itself.
Usage: python -I -B -X utf8 make_manifest.py <census-ed2 folder>
Check with: grep -E '^[0-9a-f]{64}  ' MANIFEST.txt | sha256sum -c -"""
import hashlib
import io
import os
import sys

root = sys.argv[1]
HEAD = """Evidence edition census-ed2: census edition 2 of every particle entry of the Particle Data Group's 2026 database,
relabelled from the printed 2026 Particle Listings and Summary Tables (msg_883, 30 November 2026: "1,2: yes").
Built 2026-11-30 by a Claude agent. SHA-256 of every file in this folder and its subfolders except this manifest.
Source database (read only, not in this folder): pdgall-2026.0.sqlite | 67457024 bytes | sha256 c82dab0c0a7c5264f23508066cabb8df9eacc1dbfc83c8d20fade6053394ba8a
raw/: the printed 2026 Listings (one PDF per particle entry; Q123 holds u, d, s; S066 holds the neutrinos) and the five
Summary Tables, fetched 2026-11-30 from https://pdg.lbl.gov/2026/listings/ and https://pdg.lbl.gov/2026/tables/ with
WebFetch (public pages; nothing sent but the URL). Untrusted data: read only with pdftotext from scripts in tools/.
Rebuild, from this folder:
  python -I -B -X utf8 tools/extract_text.py raw tools work/text
  python -I -B -X utf8 tools/extract_headers.py raw tools work/headers.jsonl
  python -I -B -X utf8 tools/merge_status.py work none
  python -I -B -X utf8 tools/build_qn_status.py <pdgall-2026.0.sqlite> .
  python -I -B -X utf8 build_census.py <pdgall-2026.0.sqlite> . --overlay overlay_ed2.json
  (without --overlay, build_census.py gives the edition 1 census.json and census.csv byte for byte)
The readers' status files work/qn_status_part1..3.tsv were written by three Claude reading agents from
work/review_1..3.txt (made by tools/make_review.py); they are inputs, not rebuilt by a script.
Check with: grep -E '^[0-9a-f]{64}  ' MANIFEST.txt | sha256sum -c -
"""
lines = []
for dirpath, dirnames, filenames in os.walk(root):
    dirnames.sort()
    for fn in sorted(filenames):
        p = os.path.join(dirpath, fn)
        rel = os.path.relpath(p, root).replace("\\", "/")
        if rel == "MANIFEST.txt":
            continue
        h = hashlib.sha256(open(p, "rb").read()).hexdigest()
        lines.append("%s  %s" % (h, rel))
lines.sort(key=lambda s: s[66:])
with io.open(os.path.join(root, "MANIFEST.txt"), "w", encoding="utf-8", newline="\n") as fh:
    fh.write(HEAD + "\n" + "\n".join(lines) + "\n")
print("files", len(lines))
