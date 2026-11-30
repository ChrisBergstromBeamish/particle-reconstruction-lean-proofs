# -*- coding: utf-8 -*-
"""Re-audit passed units of the quark sequence on the current freeze edition: rerun each unit's own recorded guard
command (from its receipt.json), with --json pointed at guard_<edition tag>.json. Prints each unit's result and the
freeze_sha256 the guard reports. Usage: python -I -B -X utf8 quarks/tools/reaudit.py <tag> <unit> [<unit> ...]
(from the project root .)"""
import json
import re
import shlex
import subprocess
import sys

tag = sys.argv[1]
for unit in sys.argv[2:]:
    rec = open("quarks/reports/%s/receipt.json" % unit, encoding="utf-8").read()
    m = re.search(r"guard_quarks\.py audit (--unit %s [^\"]*?--kernel)" % re.escape(unit), rec)
    if not m:
        print("%s: no recorded guard command" % unit)
        continue
    args = [a for a in shlex.split(m.group(1).replace("\\\\", "/"))]
    out = "quarks/reports/%s/guard_%s.json" % (unit, tag)
    cmd = [sys.executable, "-I", "-B", "quarks/tools/guard_quarks.py", "audit"] + args + ["--json", out]
    r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace")
    last = (r.stdout.strip().splitlines() or [""])[-1]
    try:
        g = json.load(open(out, encoding="utf-8"))
        print("%s: %s | problems %d | freeze_sha256 %s" % (unit, last, len(g.get("problems", [])), g.get("freeze_sha256", "")[:16]))
        for p in g.get("problems", [])[:3]:
            print("   ", str(p)[:220])
    except Exception as e:  # noqa: BLE001
        print("%s: %s | %s | %s" % (unit, last, r.stderr.strip()[-300:], e))
