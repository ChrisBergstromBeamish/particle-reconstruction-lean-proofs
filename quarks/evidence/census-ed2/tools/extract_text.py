# -*- coding: utf-8 -*-
"""Hash every fetched PDF, read its title, check the title against the entry code of listing_map.txt, and
extract its text with pdftotext (reading only; the PDFs are never executed).
Usage: python -I -B -X utf8 extract_text.py <raw folder> <tools folder> <text output folder>
Writes <text output folder>/<file>.txt (pdftotext -layout) and prints one line per file whose title does not
match, plus totals. Also writes <tools folder>/raw_files.tsv: file, bytes, sha256, pdf title, pages."""
import hashlib
import os
import re
import subprocess
import sys

raw, tools, out = sys.argv[1], sys.argv[2], sys.argv[3]
os.makedirs(out, exist_ok=True)
node_of = {}
for line in open(os.path.join(tools, "listing_map.txt"), encoding="utf-8"):
    line = line.strip()
    if line and not line.startswith("#"):
        n, f = line.split()
        node_of[f] = n


def info(path, data, txt_path):
    """The /Title string of the PDF's information dictionary (read as bytes) and the page count of the text."""
    m = re.search(rb"/Title\s*\(([^)]{0,200})\)", data)
    title = m.group(1).decode("latin-1") if m else ""
    pages = ""
    if os.path.exists(txt_path):
        pages = str(open(txt_path, encoding="utf-8", errors="replace").read().count("\f"))
    return title, pages


rows = []
bad = 0
for name in sorted(os.listdir(raw)):
    path = os.path.join(raw, name)
    data = open(path, "rb").read()
    sha = hashlib.sha256(data).hexdigest()
    txt_path = os.path.join(out, name + ".txt")
    subprocess.run(["pdftotext", "-layout", "-enc", "UTF-8", path, txt_path], check=False)
    title, pages = info(path, data, txt_path)
    node = node_of.get(name, "")
    ok = ""
    if node:
        m = re.match(r"([A-Za-z]\d{3})", title or "")
        ok = "match" if (m and m.group(1).upper() == node.upper()) else "CHECK"
        if ok == "CHECK":
            bad += 1
            print("CHECK", name, "map node", node, "pdf title", repr(title))
    rows.append((name, len(data), sha, title, pages, node, ok))
with open(os.path.join(tools, "raw_files.tsv"), "w", encoding="utf-8", newline="\n") as fh:
    fh.write("file\tbytes\tsha256\tpdf_title\tpages\tmap_node\ttitle_check\n")
    for r in rows:
        fh.write("\t".join(str(x) for x in r) + "\n")
print("files", len(rows), "title checks not matching", bad, "pages total", sum(int(r[4] or 0) for r in rows))
