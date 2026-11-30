"""Print full abstracts for given inspire ids from saved HEPData search JSON files.
Usage: python -I abstracts.py <id1,id2,...> <json files...>"""
import json, sys
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
ids = set(sys.argv[1].split(","))
done = set()
for p in sys.argv[2:]:
    try:
        d = json.load(open(p, encoding="utf-8"))
    except Exception:
        continue
    for r in d.get("results", []):
        rid = str(r.get("inspire_id") or r.get("recid"))
        if rid in ids and rid not in done:
            done.add(rid)
            print("==", rid, "|", r.get("year"), "|", r.get("title"))
            print("JOURNAL:", r.get("journal_info"), "| DOI:", r.get("doi"))
            au = r.get("authors") or []
            print("AUTHORS:", "; ".join(a.get("full_name", "") if isinstance(a, dict) else str(a) for a in au))
            print("ABSTRACT:", r.get("abstract"))
            print()
print("NOT FOUND:", sorted(ids - done))
