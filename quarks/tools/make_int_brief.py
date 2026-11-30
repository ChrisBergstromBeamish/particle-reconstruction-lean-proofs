"""Write an integrator brief for a quark unit from RUN_INTEGRATE_TEMPLATE.md.

Usage: python -I -B make_int_brief.py <ID> <reply path> <message path> <copy folder> <addendum file or -> <out>
"""
import sys

unit, reply, message, copy, addendum, out = sys.argv[1:7]
root = "reports/quarks/"
t = open(root + "RUN_INTEGRATE_TEMPLATE.md", encoding="utf-8").read()
t = t.replace("__ID__", unit).replace("__REPLY__", reply).replace("__MESSAGE__", message)
t = t.replace("<producer copy root>`", copy + "`")
if addendum != "-":
    t = t.rstrip("\n") + "\n\n" + open(addendum, encoding="utf-8").read()
open(out, "w", encoding="utf-8", newline="").write(t)
print("written", out)
