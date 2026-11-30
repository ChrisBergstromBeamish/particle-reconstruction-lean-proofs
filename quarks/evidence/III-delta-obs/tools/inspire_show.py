"""Print INSPIRE literature search hits: id, title, journal, DOI, arXiv, authors, abstract.
Usage: python -I inspire_show.py <json files...>"""
import json, sys
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
for p in sys.argv[1:]:
    d = json.load(open(p, encoding="utf-8"))
    hits = d.get("hits", {}).get("hits", [])
    print("#####", p, "hits:", d.get("hits", {}).get("total"))
    for h in hits:
        m = h.get("metadata", {})
        t = (m.get("titles") or [{}])[0].get("title")
        pub = m.get("publication_info") or []
        j = "; ".join(f"{x.get('journal_title')} {x.get('journal_volume')} ({x.get('year')}) {x.get('page_start')}" for x in pub)
        doi = ", ".join(x.get("value") for x in (m.get("dois") or []))
        ax = ", ".join(x.get("value") for x in (m.get("arxiv_eprints") or []))
        au = "; ".join(a.get("full_name") for a in (m.get("authors") or [])[:12])
        ab = " || ".join(x.get("value") for x in (m.get("abstracts") or []))
        print("--", m.get("control_number"), "|", t)
        print("   J:", j, "| DOI:", doi, "| arXiv:", ax)
        print("   AU:", au)
        print("   AB:", ab)
