# -*- coding: utf-8 -*-
"""From each fetched listing PDF, take the header text (everything before the first data table) and the
sentences of the whole listing that carry a high-signal phrase on spin, parity or the quark model.
Reads the PDFs with pdftotext in reading order (never executes them).
Usage: python -I -B -X utf8 extract_headers.py <raw folder> <tools folder> <output jsonl>
Each output line: {"file", "nodes", "pages", "printed_status", "header", "body_hits": [[page, sentence], ...]}.
Text is pdftotext's, with runs of white space made single spaces; sub- and superscripts can be displaced."""
import json
import os
import re
import subprocess
import sys

raw, tools, outp = sys.argv[1], sys.argv[2], sys.argv[3]
nodes_of = {}
for line in open(os.path.join(tools, "listing_map.txt"), encoding="utf-8"):
    line = line.strip()
    if line and not line.startswith("#"):
        n, f = line.split()
        nodes_of.setdefault(f, []).append(n)
HOLDS = {"Q123": ["Q002", "Q001", "Q003"], "S066": ["S001", "S002", "S036"]}

HEADER_END = re.compile(r"\b(VALUE \(|VALUE DOCUMENT|DOCUMENT ID)")
BODY_PHRASE = re.compile(r"(?i)(quark[- ]model|not been measured|has been measured|have been measured|been determined|"
                         r"spin[- ]parity|J\s*P\s*C?\s*\)?\s*=|spin of the|parity of the|the spin is|the parity is|"
                         r"quantum numbers)")
CITE = re.compile(r"Citation: F\. Takahashi et al\. \(Particle Data Group\), Int\. J\. Mod\. Phys\. A 41, 2630011 \(2026\)")


def norm(s):
    return " ".join(s.split())


out = open(outp, "w", encoding="utf-8", newline="\n")
n = 0
for fname in sorted(nodes_of):
    path = os.path.join(raw, fname)
    r = subprocess.run(["pdftotext", "-enc", "UTF-8", path, "-"], capture_output=True)
    text = r.stdout.decode("utf-8", errors="replace")
    pages = text.split("\f")
    first = norm(pages[0])
    first = CITE.sub(" ", first)
    m = HEADER_END.search(first)
    header = first[: m.start()] if m else first[:3000]
    header = norm(header)[:4000]
    status = []
    # Extraction can put the stars after other header text ("Status: Seen in ... ∗∗∗"): the first run of stars
    # within 200 characters after "Status:" (the S can be displaced: "?S)tatus:").
    star = re.search(r"tatus:.{0,200}?((?:∗\s*){1,4})", header)
    if star:
        status.append("Status: " + "∗" * star.group(1).count("∗"))
    for phrase in ("OMITTED FROM SUMMARY TABLE", "NEEDS CONFIRMATION", "Needs conﬁrmation", "Needs confirmation"):
        if phrase in header:
            status.append(phrase.replace("ﬁ", "fi").upper())
    hits = []
    sections = []
    for pi, pg in enumerate(pages, start=1):
        flat = CITE.sub(" ", norm(pg))
        for sent in re.split(r"(?<=[.;])\s+(?=[A-Z(])", flat):
            sent = sent.strip()
            if BODY_PHRASE.search(sent) and len(sent) < 600:
                if pi == 1 and sent[:60] in header:
                    continue
                hits.append([pi, sent])
        # A property section whose title (a line in capitals) names SPIN or PARITY: its first 1500 characters.
        lines = pg.split("\n")
        for li, ln in enumerate(lines):
            s = ln.strip()
            if re.search(r"\b(SPIN|PARITY)\b", s) and s.upper() == s and len(s) < 120:
                sections.append([pi, norm(" ".join(lines[li:li + 60]))[:1500]])
    nodes = []
    for nd in nodes_of[fname]:
        nodes.extend(HOLDS.get(nd, [nd]))
    out.write(json.dumps({"file": fname, "nodes": nodes, "pages": len(pages) - 1, "printed_status": sorted(set(status)),
                          "header": header, "body_hits": hits[:40], "spin_parity_sections": sections[:6]},
                         ensure_ascii=False) + "\n")
    n += 1
out.close()
print("listings", n)
