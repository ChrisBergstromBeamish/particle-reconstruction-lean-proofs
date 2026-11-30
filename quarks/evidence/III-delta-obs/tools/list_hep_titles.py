import json, sys, glob, os
sys.stdout.reconfigure(encoding="utf-8", errors="replace")

seen = {}
for path in sys.argv[1:]:
    try:
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
    except Exception as e:
        continue
    for r in d.get("results", []):
        rid = r.get("inspire_id") or r.get("recid")
        title = r.get("title", "")
        year = r.get("year", "")
        coll = r.get("collaborations", "")
        abstract = (r.get("abstract") or "")[:300].replace("\n", " ")
        if rid not in seen:
            seen[rid] = (title, year, abstract)
kw = [k.lower() for k in os.environ.get("KW", "").split(",") if k]
for rid, (t, y, a) in sorted(seen.items(), key=lambda x: str(x[1][1])):
    s = (t + " " + a).lower()
    if not kw or any(k in s for k in kw):
        print(rid, "|", y, "|", t, "|", a[:250])
