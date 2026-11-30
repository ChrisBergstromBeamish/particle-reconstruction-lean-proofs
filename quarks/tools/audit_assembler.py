# -*- coding: utf-8 -*-
r"""Independent audit of the session's assembler quarks/tools/assemble.py (QS-02A, 29 November 2026). Not physics.

The audit does not reuse the assembler's slicing code. For each of the 19 prompts it:
  A1  rehashes every source file named in the dispatch receipt and compares with the receipt;
  A2  reruns the assembler itself in a sandbox (its output folder redirected to a temporary folder) and compares the
      prompt and receipt byte for byte with the dispatched ones (reproducibility);
  A3  slices every passage of QS-01_plan.md section 5 with its own code from the original files, and checks that the
      prompt carries it byte for byte (after the assembler's CRLF-to-LF reading), once, in the order of section 5;
  A4  checks G.1 and G.2 of PHYSICS_CODEX_WRITING_GUARDRAILS.md against the passage inside the Iron Man protocol,
      exactly and with whitespace normalized, and that the prompt carries them once;
  A5  checks the obligations list of section 5: III-up section 1's paragraph "**Obligations that we are not required
      to follow.**" byte for byte in every prompt, and a species appendix's own list where it has one;
  A6  checks the prompt body (the copy-ready text with its one [COMMON BLOCK] line replaced) and the attached card
      (the section-4 table row), and the section-5 requirement to attach "resolved files, namespaces and atom
      allowlist" and to supply "the resolved paths and source hashes" of the card's bindings;
  A7  checks the receipt's own fields (prompt hash, characters);
  A8  checks that section 3's operating paragraph and an evidence digest travel with the prompt;
  A3b checks that the author's-words section holds only text sliced from hashed sources.
Every unmet section-5 requirement is a mismatch, including a prompt not written to the dispatch folder and a missing
block of resolved bindings (read structurally and recomputed). Writes the findings as JSON. Exit status 0 only when no
prompt has a mismatch (edition 2, after review findings R17, R27 and R28).

  python -I -B quarks/tools/audit_assembler.py --out quarks/reports/QS-02A/assembler_audit.json"""
import argparse
import hashlib
import importlib.util
import io
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ASSEMBLER = os.path.join(HERE, "assemble.py")
RL = r"<working folder>"
APP = os.path.join(RL, r"PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\appendices")
COMMON = os.path.join(RL, r"PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\scratchpad_copy\fourparts\companion\OP\common.md")
QR = r"reports\quarks"
PLAN = os.path.join(QR, "QS-01_plan.md")
RUN01 = os.path.join(QR, "RUN_QS-01.md")
DISPATCH = os.path.join(QR, "dispatch")
ARCHIVE = os.path.join(RL, r"PHYSICS_SPRINT_ONE_v0.1\wp10_gr\chris_words_2026-11-12")
IDS = ["QS-02A", "QS-02B", "QS-03", "QS-04", "QS-05", "QS-06", "QS-07", "QS-08", "QS-09", "QS-10A", "QS-10B", "QS-11",
       "QS-12", "QS-13", "QS-14", "QS-15", "QS-16", "QS-17", "QS-18"]
SPECIES = {"QS-13": "Down", "QS-14": "Strange", "QS-15": "Charm", "QS-16": "Bottom", "QS-17": "Top"}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def text(path):
    return io.open(path, "rb").read().decode("utf-8").replace("\r\n", "\n")


def lines_between(t, start_pred, stop_pred):
    """The lines from the first line meeting start_pred (exactly one) to the line before the first later line meeting
    stop_pred; trailing newlines removed."""
    ls = t.split("\n")
    starts = [i for i, ln in enumerate(ls) if start_pred(ln)]
    if len(starts) != 1:
        return None, "start found %d times" % len(starts)
    i = starts[0]
    j = next((k for k in range(i + 1, len(ls)) if stop_pred(ls[k])), len(ls))
    return "\n".join(ls[i:j]).rstrip("\n"), None


def heading_level(ln):
    m = re.match(r"^(#+) ", ln)
    return len(m.group(1)) if m else None


def section_by_heading(t, heading):
    lvl = heading_level(heading)
    return lines_between(t, lambda ln: ln.startswith(heading),
                         lambda ln: heading_level(ln) is not None and heading_level(ln) <= lvl)


def run_assembler_sandboxed(pid, outdir):
    spec = importlib.util.spec_from_file_location("assemble_sandbox_%s" % pid.replace("-", "_"), ASSEMBLER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.OUT = outdir
    mod.receipt = {"sources": {}, "passages": {}}
    old_argv, old_stdout = sys.argv, sys.stdout
    sys.argv = ["assemble.py", pid]
    buf = io.StringIO()
    try:
        sys.stdout = buf
        buf.reconfigure = lambda **k: None
        mod.main()
        return None
    except SystemExit as e:
        return "assembler exited %s" % e.code
    finally:
        sys.argv, sys.stdout = old_argv, old_stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    plan = text(PLAN)
    findings = {"auditor": "quarks/tools/audit_assembler.py (QS-02A)", "assembler": ASSEMBLER,
                "assembler_sha256": sha(open(ASSEMBLER, "rb").read()), "prompts": {}, "notes": []}

    # The passages of section 5, sliced independently.
    run01 = text(RUN01)
    words, err = section_by_heading(run01, "## The author's words")
    up = text(os.path.join(APP, "III-up.md"))
    setup, err2 = section_by_heading(up, "## The question and the author's setup")
    common = text(COMMON)
    obj_start = common.index("**The unfounded objections (rule 9):**")
    obj_end = common.index("### Precedence and material that travels with the block", obj_start)
    objections = common[obj_start:obj_end].rstrip("\n")
    # "sliced as make_message.py slices it": to the next line that starts with "### " or "=== ".
    ws_mm, _ = lines_between(common, lambda ln: ln.startswith("### Words, sources and evidence"),
                             lambda ln: ln.startswith("### ") or ln.startswith("=== "))
    ws_mm = ws_mm.strip("\n")
    ws_h, _ = section_by_heading(common, "### Words, sources and evidence")
    if ws_mm != ws_h:
        findings["notes"].append("A3: the words-and-sources section differs between make_message.py's slicing and a heading slice")
    iron_src = text(os.path.join(RL, "PHYSICS_IRON_MAN_PROTOCOL.md"))
    iron_blocks = re.findall(r"```text\n(.*?)\n```", iron_src, re.S)
    guard_src = text(os.path.join(RL, "PHYSICS_CODEX_WRITING_GUARDRAILS.md"))
    gblocks = re.findall(r"```text\n(.*?)\n```", guard_src, re.S)
    g12 = gblocks[0][gblocks[0].index("G.1"):] if len(gblocks) == 1 and "G.1" in gblocks[0] else None
    iron = iron_blocks[0] if len(iron_blocks) == 1 else None
    g_exact = g12 is not None and iron is not None and g12 in iron
    norm = lambda s: re.sub(r"\s+", " ", s).strip()  # noqa: E731
    g_norm = g12 is not None and iron is not None and norm(g12) in norm(iron)
    findings["g1_g2"] = {"guardrails_payload_sha256": sha(g12.encode("utf-8")) if g12 else None,
                         "exact_substring_of_iron_man": g_exact, "whitespace_normalized_substring": g_norm,
                         "punctuation_compared": True}
    whole = {name: text(os.path.join(RL, name)) for name in ("PHYSICS_RULES.md", "PHYSICS_KNOWN_FALSE.md", "PREMISE_RULE.md")}
    plan_secs = []
    for h in ("### Project and file conventions", "### Exact input bindings for the dispatch cards",
              "### Premise and law register used by the cards", "## 6. Guardrails and stop rules",
              "## 7. Tests, constants and definition of complete", "## 8. The page, picture and animation"):
        s, e = section_by_heading(plan, h)
        plan_secs.append((h, s, e))
    up_obl = [p for p in up.split("\n\n") if p.startswith("**Obligations that we are not required to follow.**")]
    findings["iii_up_obligations_paragraphs"] = len(up_obl)
    species_lists = {}
    for f in ("Down", "Strange", "Charm", "Bottom", "Top"):
        t = text(os.path.join(APP, "III-%s.md" % f.lower()))
        species_lists[f] = [p for p in t.split("\n\n") if re.match(r"^\*\*Obligations[^*]*(not required|reported for the list)", p)]
    findings["species_obligation_lists"] = {f: len(v) for f, v in species_lists.items()}

    # The author's words against the archive.
    arch = {}
    for n in ("847", "849", "851", "853"):
        fs = [f for f in os.listdir(ARCHIVE) if f.startswith("msg_%s_" % n)]
        if fs:
            arch[n] = text(os.path.join(ARCHIVE, fs[0]))
    if "847" in arch and "I'd like to error on the side of NOT using lean" in arch["847"] and \
            "NOT using lean" not in (words or ""):
        findings["notes"].append(
            "Source note (RUN_QS-01.md, not the assembler): the archived msg_847 ends with \"I'd like to error on the side of NOT "
            "using lean.\"; the passage quotes msg_847 without that sentence and gives msg_849 as \"his correction of the last "
            "sentence of msg_847\" with the corrected words (the archived msg_849: \"my mistake. I meant the second one. I'd like "
            "to error on the side of NOT using lean --> I'd like to error on the side of NOT using Codex\"). The passage's "
            "heading says \"archived word for word\"; trailing spaces and one double space of the archive are also normalized.")
    if "853" in arch and "go. I accept all your suggestions." in arch["853"]:
        findings["notes"].append("msg_853: the assembler's hard-coded quotation \"go. I accept all your suggestions.\" matches the "
                                 "archive word for word; the sentence after it (\"So: ...\") is the session's statement of the "
                                 "four recommendations the author accepted, as the archive's preface lists them.")

    total_bad = 0
    tmp = tempfile.mkdtemp(prefix="qs02a_assembler_")
    for pid in IDS:
        f = {"mismatches": [], "spec_gaps": [], "checks": {}}
        ppath = os.path.join(DISPATCH, pid + ".md")
        rpath = os.path.join(DISPATCH, pid + "_receipt.json")
        f["dispatched"] = os.path.isfile(ppath) and os.path.isfile(rpath)
        if not f["dispatched"]:
            sd0 = os.path.join(tmp, pid + "_undispatched")
            os.makedirs(sd0, exist_ok=True)
            e = run_assembler_sandboxed(pid, sd0)
            if e is not None:
                f["mismatches"].append("A0 the prompt is not in %s and the assembler fails on it: %s" % (DISPATCH, e))
                f["passed"] = False
                findings["prompts"][pid] = f
                total_bad += 1
                print("%-7s FAILS TO ASSEMBLE  %s" % (pid, e))
                continue
            f["mismatches"].append("A0 not written to the dispatch folder (it assembles; audited on the sandboxed output)")
            ppath, rpath = os.path.join(sd0, pid + ".md"), os.path.join(sd0, pid + "_receipt.json")
        pb = open(ppath, "rb").read()
        prompt = pb.decode("utf-8")
        rec = json.load(open(rpath, encoding="utf-8"))
        # A1
        changed = [p for p, h in rec["sources"].items() if not os.path.isfile(p) or sha(open(p, "rb").read()) != h]
        f["checks"]["A1_sources_unchanged"] = not changed
        if changed:
            f["mismatches"].append("A1 sources changed since assembly: %s" % changed)
        # A2
        sd = os.path.join(tmp, pid)
        os.makedirs(sd, exist_ok=True)
        e = run_assembler_sandboxed(pid, sd)
        same = e is None and open(os.path.join(sd, pid + ".md"), "rb").read() == pb and \
            open(os.path.join(sd, pid + "_receipt.json"), "rb").read() == open(rpath, "rb").read()
        f["checks"]["A2_reproduced_byte_for_byte"] = same
        if not same:
            f["mismatches"].append("A2 the assembler does not reproduce the dispatched prompt and receipt (%s)" % (e or "bytes differ"))
        # A3
        passages = [("author's words", words), ("III-up setup", setup)] + [(n, t.rstrip("\n") if n != "PHYSICS_RULES.md" else t)
                                                                          for n, t in whole.items()]
        passages += [("objections", objections), ("words, sources and evidence", ws_mm), ("Iron Man protocol", iron)]
        passages += [(h, s) for h, s, _ in plan_secs]
        pos = 0
        for name, s in passages:
            if s is None:
                f["mismatches"].append("A3 %s could not be sliced independently" % name)
                continue
            cnt = prompt.count(s)
            at = prompt.find(s, pos)
            ok = cnt >= 1 and at >= 0
            f["checks"]["A3 " + name] = ok and cnt == 1
            if not ok:
                f["mismatches"].append("A3 the prompt does not carry %s byte for byte in order" % name)
            elif cnt != 1:
                f["mismatches"].append("A3 %s occurs %d times" % (name, cnt))
            else:
                pos = at + len(s)
        dec = "msg_853 (29 November 2026), the author's answers to the plan's questions, word for word: \"go. I accept all your suggestions.\""
        f["checks"]["A3 decisions"] = prompt.count(dec) == 1
        if prompt.count(dec) != 1:
            f["mismatches"].append("A3 the msg_853 decisions line is missing or repeated")
        # A4
        cnt_g1 = prompt.count("G.1. DO NOT SUBTLY RECONCILE WITH GENERAL RELATIVITY")
        cnt_g2 = prompt.count("G.2. DO NOT SUBTLY DISPROVE OR EDITORIALIZE AGAINST THE PHYSICS")
        f["checks"]["A4 G.1 and G.2 once"] = cnt_g1 == 1 and cnt_g2 == 1
        if not (cnt_g1 == 1 and cnt_g2 == 1):
            f["mismatches"].append("A4 G.1 occurs %d times and G.2 %d times" % (cnt_g1, cnt_g2))
        if not g_norm:
            f["mismatches"].append("A4 G.1/G.2 of the guardrails file do not match the passage inside the protocol")
        # A5
        fl = SPECIES.get(pid)
        has_up = len(up_obl) == 1 and prompt.count(up_obl[0]) == 1
        f["checks"]["A5 III-up obligations paragraph"] = has_up
        if not has_up:
            f["mismatches"].append("A5 the III-up section-1 paragraph \"Obligations that we are not required to follow\" is not "
                                   "carried byte for byte (QS-01_plan.md section 5: it travels with every prompt)")
        if fl:
            own = species_lists[fl]
            carried = all(prompt.count(p) == 1 for p in own)
            f["checks"]["A5 species list"] = carried
            if own and not carried:
                f["mismatches"].append("A5 the species list of III-%s.md is not carried" % fl.lower())
            pat_files = [p for p in rec["sources"] if os.path.basename(p).startswith("III-pat-")]
            if pat_files:
                f["mismatches"].append("A5 the obligations section carries the seven pattern appendices' lists (%s) in place of "
                                       "III-up's, a source section 5 does not name" % ", ".join(sorted(os.path.basename(p) for p in pat_files)))
        # A6
        head = [ln for ln in plan.split("\n") if ln.startswith("### %s — " % pid)]
        body_ok = False
        if len(head) == 1:
            sec, _ = section_by_heading(plan, head[0])
            blocks = re.findall(r"```text\n(.*?)\n```", sec, re.S)
            if len(blocks) == 1 and blocks[0].count("[COMMON BLOCK]") == 1:
                before, after = blocks[0].split("[COMMON BLOCK]")
                body_ok = prompt.startswith(before) and ("=== End of the common block ===" + after) in prompt
        f["checks"]["A6 body"] = body_ok
        if not body_ok:
            f["mismatches"].append("A6 the prompt body differs from the copy-ready text with its one placeholder replaced")
        code = pid.replace("QS-", "")
        row = [ln for ln in plan.split("\n") if ln.startswith("| **%s** |" % code) or ln.startswith("| **%s · " % code)]
        f["checks"]["A6 card row"] = len(row) == 1 and prompt.count(row[0]) == 1
        if not f["checks"]["A6 card row"]:
            f["mismatches"].append("A6 the section-4 card row is not attached once")
        if "[COMMON BLOCK]" in prompt:
            f["mismatches"].append("A6 a placeholder remains")
        # Section 5 also requires the resolved files, namespaces and atom allowlist with the card, and the resolved paths
        # and source hashes of the card's bindings for the runner and reviewer. The block is read structurally: a heading
        # "=== Resolved bindings ===", then lines "<binding> | <absolute path> | sha256 <hex>", each recomputed, and the
        # same map in the receipt under "bindings".
        blk = re.search(r"=== Resolved bindings ===\n(.*?)(?:\n=== |\Z)", prompt, re.S)
        lines = [ln for ln in (blk.group(1).split("\n") if blk else []) if ln.strip()]
        ok_lines = 0
        for ln in lines:
            m = re.match(r"^(\S[^|]*?) \| (.+?) \| sha256 ([0-9a-f]{64})$", ln.strip())
            if m and os.path.isabs(m.group(2)) and os.path.isfile(m.group(2)) and sha(open(m.group(2), "rb").read()) == m.group(3):
                ok_lines += 1
        rb = rec.get("bindings")
        if not lines or ok_lines != len(lines) or not isinstance(rb, dict) or not rb:
            f["mismatches"].append("A6 the card is attached without a verifiable block of resolved bindings (\"=== Resolved "
                                   "bindings ===\", one line \"<binding> | <absolute path> | sha256 <hex>\" per binding, the "
                                   "namespaces of its steps, the atom allowlist once claims.json exists) and the receipt has no "
                                   "\"bindings\" map (QS-01_plan.md section 5, \"Attach its single section-4 card with resolved "
                                   "files, namespaces and atom allowlist\"; section 2, \"The assembler supplies the resolved paths "
                                   "and source hashes to the runner and reviewer\")")
        # A8: section 3's operating rules and the evidence digest (section 5: "Use the same block, card and evidence
        # digest for the independent reviewer").
        op = re.search(r"All runners are \*\*Claude agents\*\*\.[^\n]*", plan)
        if not op or op.group(0) not in prompt:
            f["mismatches"].append("A8 section 3's operating paragraph (one independent Claude Iron Man review, one "
                                   "consolidated round of edits, the continuation of a Large prompt at about 600 thousand "
                                   "tokens) is not carried")
        if "=== Evidence digest ===" not in prompt:
            f["mismatches"].append("A8 no evidence digest is attached (the paths and sha256 of the card's Evidence and Event "
                                   "bindings; \"none\" for a card without them)")
        # A3b: the author's-words section holds only text sliced from hashed sources.
        if dec in prompt:
            arch853 = [p for p in rec["sources"] if os.path.basename(p).startswith("msg_853_")]
            if not arch853:
                f["mismatches"].append("A3b the msg_853 quotation in the author's-words section is hard-coded in the assembler "
                                       "and hashed in no receipt (read it from the archive file through read())")
            if "So: the library Quarks is published" in prompt.split("=== The author's setup")[0]:
                f["mismatches"].append("A3b a sentence in the session's own words (\"So: the library Quarks is published ...\") "
                                       "stands in the section headed as the author's words")
        # A7
        f["checks"]["A7 receipt"] = rec.get("prompt_sha256") == sha(pb) and rec.get("characters") == len(prompt)
        if not f["checks"]["A7 receipt"]:
            f["mismatches"].append("A7 the receipt's prompt hash or length does not match the prompt")
        f["prompt_sha256"] = sha(pb)
        f["passed"] = not f["mismatches"]
        total_bad += 0 if f["passed"] else 1
        findings["prompts"][pid] = f
        print("%-7s %s%s%s" % (pid, "PASS" if f["passed"] else "MISMATCH", "".join("\n   " + m for m in f["mismatches"]),
                               "".join("\n   gap: " + m[:150] for m in f["spec_gaps"])))
    findings["prompts_with_mismatch"] = [p for p, f in findings["prompts"].items() if not f["passed"]]
    findings["prompts_with_spec_gap"] = [p for p, f in findings["prompts"].items() if f["spec_gaps"]]
    json.dump(findings, open(args.out, "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    import shutil
    shutil.rmtree(tmp, ignore_errors=True)
    for n in findings["notes"]:
        print("note: " + n)
    print("%d of %d prompts without mismatch; %d with a section-5 gap" % (len(IDS) - total_bad, len(IDS),
                                                                         len(findings["prompts_with_spec_gap"])))
    return 0 if total_bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
