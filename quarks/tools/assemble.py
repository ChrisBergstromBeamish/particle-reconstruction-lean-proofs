# -*- coding: utf-8 -*-
"""Assemble one dispatch prompt of the quark construction sequence (spec: QS-01_plan.md section 5). Edition 2, after
QS-02A's audit (quarks/reports/QS-02A/gaps.json, QS-02A-D1 and D6).

The common block replaces the single line "[COMMON BLOCK]" of the prompt's copy-ready text. It holds, in order:
the author's words (RUN_QS-01.md's section, msg_847 as archived whole, and msg_853's decisions line read from its
archive file), the author's setup as III-up records it, the session's own statement of msg_853's consequences (under
its own heading), rules 7 to 10 with the known-false list, the premise rule, the six unfounded objections, the
words/sources/evidence section, the Iron Man protocol (G.1 and G.2 checked inside it, carried once), the obligations
we are not required to follow (III-up's paragraph first, then the species appendix's own list where it has one), and
the plan's common instructions (section 3's operating paragraph, the conventions, the input bindings, the premise
register, the guardrails and stop rules, the tests, the page). The prompt's section-4 card follows, then the resolved
bindings (absolute path and sha256 of every existing file of every binding the card names), the bindings not yet
produced, the namespaces of the prompt's steps, and the evidence digest. Writes
  reports\\quarks\\dispatch\\<ID>.md            the expanded prompt
  reports\\quarks\\dispatch\\<ID>_receipt.json  source, passage and binding hashes
A missing or ambiguous delimiter, a G.1/G.2 mismatch or a second placeholder stops the assembly (exit 1).
Usage: python -I -B -X utf8 assemble.py <ID>      (for example QS-02A), or: assemble.py ALL"""
import glob
import hashlib
import io
import json
import os
import re
import sys

RL = r"<working folder>"
APP = os.path.join(RL, r"PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\appendices")
COMMON = os.path.join(RL, r"PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\scratchpad_copy\fourparts\companion\OP\common.md")
EVID = os.path.join(RL, r"PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\scratchpad_copy\fourparts\companion\PAT\evidence\III-pat")
ARCH = os.path.join(RL, r"PHYSICS_SPRINT_ONE_v0.1\wp10_gr\chris_words_2026-11-12")
MSG847 = os.path.join(ARCH, "msg_847_2026-11-29_prompt_sequence_one_quark_then_six_codex_iron_man_lean.txt")
MSG853 = os.path.join(ARCH, "msg_853_2026-11-29_go_accept_all_suggestions_quark_plan.txt")
PAT = r"."
QR = os.path.join(PAT, r"reports\quarks")
QQ = os.path.join(PAT, "quarks")
PLAN = os.path.join(QR, "QS-01_plan.md")
RUN01 = os.path.join(QR, "RUN_QS-01.md")
DESK = r"<local folder>\Claude Code Handoff docs"
WS01 = os.path.join(RL, r"PHYSICS_SPRINT_ONE_v0.1\wp39_second_paper\codex_engine\exchanges\qs01\ws_empty")
OUT = os.path.join(QR, "dispatch")
IDS = ["QS-02A", "QS-02B", "QS-03", "QS-04", "QS-05", "QS-06", "QS-07", "QS-08", "QS-09", "QS-10A", "QS-10B", "QS-11",
       "QS-12", "QS-13", "QS-14", "QS-15", "QS-16", "QS-17", "QS-18"]
FLAVOUR = {"02A": "Up", "02B": "Up", "03": "Up", "04": "Up", "05": "Up", "06": "Up", "07": "Up", "08": "Up", "09": "Up",
           "10A": "Up", "10B": "Up", "11": "Up", "12": "All", "13": "Down", "14": "Strange", "15": "Charm",
           "16": "Bottom", "17": "Top", "18": "All"}
SPECIES = ("Up", "Down", "Strange", "Charm", "Bottom", "Top")
APPENDIX = {f: "III-%s.md" % f.lower() for f in SPECIES}
STEP = {"02A": [], "02B": ["Quarks.Core.Types", "Quarks.Core.Premises", "Quarks.Core.Evidence", "Quarks.Up.Targets.*"],
        "03": ["Quarks.Up.Electric"], "04": ["Quarks.Up.Colour"], "05": ["Quarks.Up.Flavour"], "06": ["Quarks.Up.Spin"],
        "07": ["Quarks.Up.Inertia"], "08": ["Quarks.Up.GravCoupling"], "09": ["Quarks.Up.ChargeCoupling"],
        "10A": ["Quarks.Up.Wholes"], "10B": ["Quarks.Up.Constants"], "11": ["Quarks.Up.Anti", "Quarks.Up.Export"],
        "12": ["Quarks.<F>.Targets.* for Down, Strange, Charm, Bottom, Top"], "18": ["Quarks.All.Constants", "Quarks.All.Table"]}
for _c, _f in (("13", "Down"), ("14", "Strange"), ("15", "Charm"), ("16", "Bottom"), ("17", "Top")):
    STEP[_c] = ["Quarks.%s.%s" % (_f, s) for s in ("Electric", "Colour", "Flavour", "Spin", "Inertia", "GravCoupling",
                                                    "ChargeCoupling", "Wholes", "Constants", "Anti", "Export")]
SESSION_STATEMENT = ("The session's statement of what msg_853 accepts (these are the session's words, not the author's): "
                     "the library Quarks is published in particle-reconstruction-lean-proofs as the folder quarks/ beside "
                     "internal-spaces/; each quark's page goes first to the author's <local folder>, then to the site in a new "
                     "section beside Internal Spaces, each as its own release; the sequence keeps its 19 prompts (QS-02A "
                     "to QS-18).")

receipt = {}


def die(msg):
    sys.stderr.write("ASSEMBLY STOPPED: " + msg + "\n")
    sys.exit(1)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read(path):
    raw = io.open(path, "rb").read()
    receipt["sources"][path] = sha(raw)
    return raw.decode("utf-8").replace("\r\n", "\n")


def passage(name, text):
    receipt["passages"][name] = sha(text.encode("utf-8"))
    return text


def between(text, start, end, name):
    if text.count(start) != 1:
        die("%s: start delimiter found %d times: %r" % (name, text.count(start), start))
    i = text.index(start)
    j = text.find(end, i + len(start))
    if j < 0:
        die("%s: end delimiter not found: %r" % (name, end))
    return text[i:j].rstrip("\n")


def heading_section(text, heading, name):
    """From the line that starts with `heading` to the next heading of the same or a higher level."""
    lines = text.split("\n")
    hits = [k for k, ln in enumerate(lines) if ln.startswith(heading)]
    if len(hits) != 1:
        die("%s: heading %r found %d times" % (name, heading, len(hits)))
    k = hits[0]
    level = len(heading) - len(heading.lstrip("#"))
    end = len(lines)
    for m in range(k + 1, len(lines)):
        s = lines[m]
        if s.startswith("#"):
            lv = len(s) - len(s.lstrip("#"))
            if lv <= level and s[lv:lv + 1] == " ":
                end = m
                break
    return "\n".join(lines[k:end]).rstrip("\n")


def fenced(text, name):
    blocks = re.findall(r"```text\n(.*?)\n```", text, re.S)
    if len(blocks) != 1:
        die("%s: %d fenced text blocks" % (name, len(blocks)))
    return blocks[0]


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def obligations(flavour):
    up = read(os.path.join(APP, APPENDIX["Up"]))
    head = "**Obligations that we are not required to follow.**"
    paras = [p for p in up.split("\n\n") if p.startswith(head)]
    if len(paras) != 1:
        die("III-up: the obligations paragraph found %d times" % len(paras))
    out = ["From III-up.md, section 1:\n\n" + paras[0]]
    for f in (SPECIES[1:] if flavour == "All" else ([flavour] if flavour != "Up" else [])):
        t = read(os.path.join(APP, APPENDIX[f]))
        own = [p for p in t.split("\n\n") if p.startswith("**Obligations")]
        for p in own:
            out.append("From %s, its own list:\n\n%s" % (APPENDIX[f], p))
    return "\n\n".join(out)


def binding_files(code):
    """The files of each binding (QS-01_plan.md section 2, 'Exact input bindings for the dispatch cards')."""
    rep = os.path.join(QQ, "reports")
    core = os.path.join(QQ, "Quarks", "Core")
    files = {
        "Base": [os.path.join(APP, "I-index.md"), os.path.join(DESK, r"Internal_dimension_to_particles\publish_v1\III-patterns_manuscript.md"),
                 os.path.join(PAT, r"reports\pilot\P\REPORT.md"), os.path.join(APP, "U-III.md")],
        "Wh": [os.path.join(APP, "III-hadrons.md")],
        "Anti": [os.path.join(APP, "III-antimatter.md")],
        "Page": [os.path.join(DESK, "PHYSICS_Internal_Space_Summary_Electric_Charge_v2.html")],
        "Pilot": [os.path.join(PAT, r"reports\pilot\PILOT_BRIEF.md"), os.path.join(PAT, r"reports\pilot\P\REPORT.md"),
                  os.path.join(PAT, r"reports\pilot\scripts\guard.py"), os.path.join(WS01, "LEAN_MODULES.md"),
                  r"README.md"],
        "Contract": [os.path.join(rep, "contract.json"), os.path.join(rep, "freeze.json"), os.path.join(QQ, r"tools\guard_quarks.py"),
                     os.path.join(QQ, r"tools\ReadDeps.lean"), os.path.join(rep, "claims.json"), os.path.join(rep, "observations.json"),
                     os.path.join(core, "Types.lean"), os.path.join(core, "Premises.lean"), os.path.join(core, "Evidence.lean")],
        "Evidence": sorted(glob.glob(os.path.join(EVID, "*"))) + [os.path.join(rep, "observations.json")],
        "Event": [os.path.join(APP, "I-03.md"), os.path.join(APP, "OP-02.md")],
    }
    for f in SPECIES:
        files[f] = [os.path.join(APP, APPENDIX[f])]
    return files


def resolve(code, card):
    files = binding_files(code)
    named = []
    for tok in re.findall(r"`([^`]+)`", card):
        key = tok.split()[0].split("(")[0]
        if key in files and key not in named:
            named.append(key)
    fl = FLAVOUR[code]
    for k in ([fl] if fl in SPECIES else []) + ["Contract"]:
        if code != "02A" and k not in named:
            named.append(k)
    present, absent = {}, []
    for k in named:
        for p in files[k]:
            if os.path.isfile(p):
                present.setdefault(k, {})[p] = sha_file(p)
            else:
                absent.append("%s | %s | not yet produced" % (k, p))
    return named, present, absent


def assemble(pid):
    receipt.clear()
    receipt.update({"edition": 2, "sources": {}, "passages": {}})
    code = pid.replace("QS-", "")
    if code not in FLAVOUR:
        die("unknown prompt ID %s" % pid)
    plan = read(PLAN)

    head = [ln for ln in plan.split("\n") if ln.startswith("### %s \u2014 " % pid)]
    if len(head) != 1:
        die("prompt heading for %s found %d times" % (pid, len(head)))
    body = fenced(heading_section(plan, head[0], pid), pid)
    if body.count("[COMMON BLOCK]") != 1 or "\n[COMMON BLOCK]\n" not in "\n" + body + "\n":
        die("%s: the line [COMMON BLOCK] must occur exactly once, on its own line" % pid)
    group = "### QS-02 through QS-12" if code < "13" else "### QS-13 through QS-18"
    lines = heading_section(plan, group, group).split("\n")
    rows = [k for k, ln in enumerate(lines) if ln.startswith("| **%s** |" % code) or ln.startswith("| **%s \u00b7 " % code)]
    if len(rows) != 1:
        die("card row for %s found %d times" % (code, len(rows)))
    hdr = max(k for k, ln in enumerate(lines[:rows[0]]) if ln.startswith("| ID |"))
    intro = "\n".join(lines[1:hdr]).strip()
    card = intro + "\n\n" + lines[hdr] + "\n" + lines[hdr + 1] + "\n" + lines[rows[0]]

    run01 = read(RUN01)
    words = heading_section(run01, "## The author's words", "author's words")
    m847 = read(MSG847)
    m853 = read(MSG853)
    quote = "go. I accept all your suggestions."
    if m853.count(quote) != 1:
        die("msg_853: the quotation is not in its archive file exactly once")
    dec = ("msg_853 (29 November 2026), the author's answers to the plan's questions, word for word: \"%s\"" % quote)
    up = read(os.path.join(APP, "III-up.md"))
    setup = heading_section(up, "## The question and the author's setup", "III-up setup")
    rules = read(os.path.join(RL, "PHYSICS_RULES.md"))
    known_false = read(os.path.join(RL, "PHYSICS_KNOWN_FALSE.md"))
    premise_rule = read(os.path.join(RL, "PREMISE_RULE.md"))
    common = read(COMMON)
    objections = between(common, "**The unfounded objections (rule 9):**", "### Precedence and material that travels with the block",
                         "objections")
    words_sources = heading_section(common, "### Words, sources and evidence", "words, sources and evidence")
    iron = fenced(read(os.path.join(RL, "PHYSICS_IRON_MAN_PROTOCOL.md")), "Iron Man protocol")
    g = fenced(read(os.path.join(RL, "PHYSICS_CODEX_WRITING_GUARDRAILS.md")), "guardrails")
    if "G.1" not in g:
        die("G.1 not found in the guardrails file")
    if norm(g[g.find("G.1"):]) not in norm(iron):
        die("G.1/G.2 of the guardrails file do not match the passage inside the Iron Man protocol")
    obl = obligations(FLAVOUR[code])
    op = re.search(r"All runners are \*\*Claude agents\*\*\.[^\n]*", plan)
    if not op:
        die("section 3's operating paragraph not found")
    plan_common = op.group(0) + "\n\n" + "\n\n".join(heading_section(plan, h, h) for h in (
        "### Project and file conventions", "### Exact input bindings for the dispatch cards",
        "### Premise and law register used by the cards", "## 6. Guardrails and stop rules",
        "## 7. Tests, constants and definition of complete", "## 8. The page, picture and animation"))

    parts = [
        ("The author's words for this sequence (RUN_QS-01.md, its section of his archived words)", words),
        ("msg_847 as archived, whole (its last sentence is corrected by msg_849, quoted above)", m847),
        ("The author's decisions on the plan (msg_853, read from its archive file)", dec),
        ("The author's setup, as the agreed appendix III-up records it", setup),
        ("The session's statement of msg_853's consequences (the session's words)", SESSION_STATEMENT),
        ("Rules 7 to 10 and the standing notes (PHYSICS_RULES.md, whole)", rules),
        ("Statements known to be false (PHYSICS_KNOWN_FALSE.md, whole)", known_false),
        ("The premise rule (PREMISE_RULE.md, whole)", premise_rule),
        ("The unfounded objections and their answers (the four-part sequence's common instructions)", objections),
        ("Words, sources and evidence (the four-part sequence's common instructions)", words_sources),
        ("The Iron Man protocol, the author's text word for word (it contains G.1 and G.2)", "```text\n" + iron + "\n```"),
        ("Obligations that we are not required to follow (rule 9: every reviewer receives them)", obl),
        ("The plan's common instructions (QS-01_plan.md: section 3's operating paragraph, conventions, input bindings, "
         "premise register, guardrails and stop rules, tests and the definition of complete, the page)", plan_common),
    ]
    block = "\n\n".join("=== %s ===\n\n%s" % (t, passage(t, x)) for t, x in parts)
    block += "\n\n=== End of the common block ==="
    prompt = body.replace("[COMMON BLOCK]", block, 1)

    named, present, absent = resolve(code, card)
    res_lines = ["%s | %s | sha256 %s" % (k, p, h) for k in named for p, h in present.get(k, {}).items()]
    ev_lines = ["%s | %s | sha256 %s" % (k, p, h) for k in ("Evidence", "Event") for p, h in present.get(k, {}).items()]
    if not ev_lines:
        ev_lines = ["none"]
    steps = STEP.get(code, [])
    prompt += ("\n\n=== Your card (QS-01_plan.md section 4) ===\n\n" + card + "\n\nThe approved plan, for any section the "
               "card or the text names: " + PLAN + "\n"
               "\n=== Resolved bindings ===\n" + "\n".join(res_lines) + "\n"
               "\n=== Bindings not yet produced (earlier prompts' outputs) ===\n" + ("\n".join(absent) if absent else "none") + "\n"
               "\n=== Namespaces of this prompt's steps ===\n" + ("\n".join(steps) if steps else "none (no physics)") + "\n"
               "The atom allowlist: quarks/reports/claims.json, once QS-02B has written it.\n"
               "\n=== Evidence digest ===\n" + "\n".join(ev_lines) + "\n")
    os.makedirs(OUT, exist_ok=True)
    pb = prompt.encode("utf-8")
    io.open(os.path.join(OUT, pid + ".md"), "w", encoding="utf-8", newline="\n").write(prompt)
    receipt.update({"prompt": pid, "flavour": FLAVOUR[code], "characters": len(prompt), "prompt_sha256": sha(pb),
                    "bindings": {k: present.get(k, {}) for k in named}, "not_yet_produced": absent})
    io.open(os.path.join(OUT, pid + "_receipt.json"), "w", encoding="utf-8", newline="\n").write(json.dumps(receipt, indent=1))
    print("%s: %d characters, %d sources, %d passages, %d resolved binding files" % (
        pid, len(prompt), len(receipt["sources"]), len(receipt["passages"]), len(res_lines)))


def main():
    if len(sys.argv) != 2:
        die(__doc__)
    sys.stdout.reconfigure(encoding="utf-8")
    arg = sys.argv[1].upper()
    for pid in (IDS if arg == "ALL" else [arg]):
        assemble(pid)


if __name__ == "__main__":
    main()
