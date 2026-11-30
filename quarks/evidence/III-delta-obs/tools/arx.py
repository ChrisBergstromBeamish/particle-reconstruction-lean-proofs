"""Print arXiv API Atom entries: year, id, title, first 300 chars of summary.
Usage: python -I arx.py <xml file>"""
import re, sys
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
t = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"<opensearch:totalResults>(\d+)", t)
print("total:", m.group(1) if m else "?")
for e in re.findall(r"<entry>(.*?)</entry>", t, re.S):
    ti = " ".join(re.search(r"<title>(.*?)</title>", e, re.S).group(1).split())
    i = re.search(r"<id>(.*?)</id>", e).group(1)
    p = re.search(r"<published>(.*?)</published>", e).group(1)[:4]
    s = " ".join(re.search(r"<summary>(.*?)</summary>", e, re.S).group(1).split())
    print(p, i, "|", ti[:140])
    if len(sys.argv) > 2:
        print("    ", s[:400])
