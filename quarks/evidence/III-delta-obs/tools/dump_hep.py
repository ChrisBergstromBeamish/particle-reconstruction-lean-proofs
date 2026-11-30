"""Print the record metadata and every table of a HEPData csv archive, read in place.
Usage: python -I dump_hep.py <raw_dir> <inspire_id> [maxlines]
Reads only; executes nothing from the archive."""
import json, sys, tarfile, os

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
raw, rid = sys.argv[1], sys.argv[2]
maxl = int(sys.argv[3]) if len(sys.argv) > 3 else 400

rec = os.path.join(raw, f"hepdata_ins{rid}_record.json")
with open(rec, encoding="utf-8") as f:
    d = json.load(f)
r = d.get("record", d)
print("TITLE:", r.get("title"))
print("YEAR:", r.get("year"), "| JOURNAL:", r.get("journal_info"), "| DOI(pub):", r.get("doi"))
print("HEPDATA DOI:", r.get("hepdata_doi"))
authors = r.get("authors") or []
print("AUTHORS:", "; ".join(a.get("full_name", "") for a in authors))
print("ABSTRACT:", r.get("data_abstract") or r.get("abstract"))
for k in ("collaborations", "comment"):
    if r.get(k):
        print(k.upper() + ":", r.get(k))
print("-" * 60)

tpath = os.path.join(raw, f"hepdata_ins{rid}_csv.tar.gz")
n = 0
with tarfile.open(tpath, "r:*") as tf:
    for m in sorted(tf.getmembers(), key=lambda m: m.name):
        if not m.isfile():
            continue
        data = tf.extractfile(m).read().decode("utf-8", errors="replace")
        print("#### FILE:", m.name)
        for line in data.splitlines():
            print(line)
            n += 1
            if n > maxl:
                print("... truncated")
                sys.exit(0)
