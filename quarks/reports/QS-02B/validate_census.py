import json
import re
import sys
from collections import Counter

path = sys.argv[1]
with open(path, encoding="utf-8") as fh:
    data = json.load(fh)

rows = data["rows"]
errors = []

FIELDS = ["id", "label", "label_note", "class", "use", "source", "locators", "what",
          "publication", "edition", "table_or_channel", "units", "value", "uncertainty",
          "covariance", "apparatus", "calibration", "selection", "exposure", "reduction",
          "forward_observable", "domain", "intended_use", "eligibility", "appendix_status",
          "bears_on", "links"]
LABELS = {"OBSERVED", "IMPORT", "UNTRACED", "EXPLANATION", "DERIVED", "HINT"}
CLASSES = {"primary", "reduction", "evaluated", "comparison", "assignment", "dictionary",
           "template", "estimate", "candidate"}
USES = {"anchor", "constraint", "test", "held-out", "comparison", "candidate", "census"}
NOT_OBSERVED = {"evaluated", "comparison", "assignment", "dictionary", "template", "estimate"}
NOT_ANCHOR = NOT_OBSERVED | {"candidate"}
FLAVOURS = ["up", "down", "strange", "charm", "bottom", "top", "hadrons", "anti"]
ID_RE = re.compile(r"^AP-(up|down|strange|charm|bottom|top|hadrons|anti)-\d\d$")

ids = [r.get("id") for r in rows]
dup = [k for k, v in Counter(ids).items() if v > 1]
if dup:
    errors.append("duplicate ids: %s" % dup)
idset = set(ids)

def strings_of(obj):
    if isinstance(obj, str):
        yield obj
    elif isinstance(obj, list):
        for x in obj:
            yield from strings_of(x)
    elif isinstance(obj, dict):
        for x in obj.values():
            yield from strings_of(x)

BANNED = [
    (re.compile(r"\brecord", re.I), "record"),
    (re.compile(r"\bfit(s|ted|ting)?\b", re.I), "fit"),
    (re.compile(r"\btun(e|ed|ing)\b", re.I), "tune"),
    (re.compile(r"paper\s*1|paper one", re.I), "paper 1"),
    (re.compile(r"\bweight", re.I), "weight"),
    (re.compile(r"\bmapping", re.I), "mapping"),
    (re.compile(r"bookkeeping", re.I), "bookkeeping"),
    (re.compile(r"\bconfirmed\b", re.I), "confirmed"),
]
MASS_RE = re.compile(r"\bmass(es)?\b", re.I)
GR_RE = re.compile(r"general relativity|general-relativity|\bGR\b")

for r in rows:
    rid = r.get("id", "<no id>")
    for f in FIELDS:
        if f not in r:
            errors.append("%s: missing field %s" % (rid, f))
    for f in ["id", "label", "class", "use", "source"]:
        v = r.get(f)
        if not isinstance(v, str) or not v.strip():
            errors.append("%s: field %s empty or not a string" % (rid, f))
    if not ID_RE.match(rid):
        errors.append("%s: id format" % rid)
    if r.get("label") not in LABELS:
        errors.append("%s: bad label %r" % (rid, r.get("label")))
    if r.get("class") not in CLASSES:
        errors.append("%s: bad class %r" % (rid, r.get("class")))
    if r.get("use") not in USES:
        errors.append("%s: bad use %r" % (rid, r.get("use")))
    if r.get("class") in NOT_OBSERVED and r.get("label") == "OBSERVED":
        errors.append("%s: class %s labelled OBSERVED" % (rid, r.get("class")))
    if r.get("use") == "anchor" and r.get("class") in NOT_ANCHOR:
        errors.append("%s: class %s used as anchor" % (rid, r.get("class")))
    if r.get("label") == "UNTRACED" and not str(r.get("label_note", "")).strip():
        errors.append("%s: UNTRACED without label_note" % rid)
    for f in FIELDS:
        if f in ("locators", "links"):
            if not isinstance(r.get(f), list):
                errors.append("%s: %s not a list" % (rid, f))
            continue
        v = r.get(f)
        if not isinstance(v, str):
            errors.append("%s: %s not a string (%r)" % (rid, f, v))
        elif v.strip() in ("0", "0.0", ""):
            errors.append("%s: %s is blank or zero" % (rid, f))
    if not r.get("locators"):
        errors.append("%s: no locators" % rid)
    for l in r.get("links", []):
        if l not in idset:
            errors.append("%s: link to unknown id %s" % (rid, l))
        if l == rid:
            errors.append("%s: links to itself" % rid)
    for s in strings_of(r):
        for rx, name in BANNED:
            if rx.search(s):
                errors.append("%s: banned word %s in %r" % (rid, name, s[:80]))
        for m in MASS_RE.finditer(s):
            ctx = s[max(0, m.start() - 20):m.end() + 2]
            if "'relative atomic mass'" not in ctx:
                errors.append("%s: 'mass' outside a listing name: %r" % (rid, ctx))
        if GR_RE.search(s) and "comparison" not in s:
            errors.append("%s: GR mention without 'comparison': %r" % (rid, s[:100]))

for s in strings_of(data.get("note", "")):
    for rx, name in BANNED:
        if rx.search(s):
            errors.append("note: banned word %s" % name)
    if MASS_RE.search(s):
        errors.append("note: mass")

counts = Counter(i.split("-")[1] for i in ids)
print("rows:", len(rows))
for f in FLAVOURS:
    print("  %-8s %d" % (f, counts.get(f, 0)))
print("labels:", dict(Counter(r["label"] for r in rows)))
print("classes:", dict(Counter(r["class"] for r in rows)))
print("uses:", dict(Counter(r["use"] for r in rows)))
if errors:
    print("ERRORS (%d):" % len(errors))
    for e in errors:
        print("  " + e)
    sys.exit(1)
print("OK: all checks passed")
