"""Write the Codex producer header with the writable copy's folder name in place of patterns_codex.

Usage: python -I -B header_for_copy.py <header.md> <copy folder name> <out.md>
"""
import sys

src, name, out = sys.argv[1], sys.argv[2], sys.argv[3]
text = open(src, encoding="utf-8").read()
old = "\\lean\\patterns_codex"
new = "\\lean\\" + name
count = 0
for tail in ("`", "\\"):
    count += text.count(old + tail)
    text = text.replace(old + tail, new + tail)
if count == 0:
    sys.exit("no copy path found in the header")
open(out, "w", encoding="utf-8", newline="").write(text)
print("replaced", count)
