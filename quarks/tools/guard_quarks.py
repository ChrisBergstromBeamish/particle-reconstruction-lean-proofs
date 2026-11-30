# -*- coding: utf-8 -*-
"""The quark guard (QS-02A, 29-30 November 2026): nothing frozen changes, no premise is added, nothing leaves the scope.

Derived from the pilot's guard (reports/pilot/scripts/guard.py, retained unchanged for the pilot's frozen library). That
guard hard-codes the project root and the Pilot.* namespace heads, so a Quarks.* module would fall outside several of
its checks. This guard resolves the actual project root, reads the elaborated declarations written by
quarks/tools/ReadDeps.lean (which follows Pilot/Meta.lean), and applies the policy of quarks/reports/contract.json.
Every unknown module, namespace, role, binder or head fails closed. Edition 2 (the one edit round after the
independent review, quarks/reports/QS-02A/review.json): hypotheses are read from every propositional position of every
binder and constructor argument; generated declarations are known from the environment, never from their names;
premise, goal, comparison and space classes are closed transitively through the library's own definitions.

  python -I -B guard_quarks.py freeze <manifest.json> [--root R] [--spec spec.json] [<file> ...]
      Write the sha256 of every file (relative to the root when inside it) to the manifest; a spec names sections of
      files or globs (quarks/reports/freeze_spec.json is the spec of quarks/reports/freeze.json).
  python -I -B guard_quarks.py check [--root R] <manifest.json> [<manifest.json> ...]
      G1: fail if any frozen file changed or is missing.
  python -I -B guard_quarks.py audit --unit QS-NN --deps deps.json [--register r.json ...] [--claims claims.json]
                                     [--observations observations.json] [--freeze m.json ...] [--axioms axioms.txt]
                                     [--kernel] [--root R] [--contract contract.json] [--json report.json]
      G1 to G14 (the codes are listed in contract.json, "checks"). quarks/reports/freeze.json is always checked; a
      --freeze manifest is checked in addition. Exit status 0 only when every check passes.
  python -I -B guard_quarks.py axioms-file --deps deps.json [--register r.json ...] --out Axioms.lean
      Write a Lean file with one `#print axioms` line for every public theorem of the read Quarks modules.
  python -I -B guard_quarks.py kernel [--root R] <Module> [<Module> ...]
      G13: replay each module through the kernel with the toolchain's leanchecker.

Nothing is written except the manifest (freeze), the axioms file (axioms-file) and the optional JSON report (audit)."""
import argparse
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CONTRACT = os.path.normpath(os.path.join(HERE, "..", "reports", "contract.json"))
DEFAULT_FREEZE = os.path.normpath(os.path.join(HERE, "..", "reports", "freeze.json"))
FREEZE_SHA_FILE = DEFAULT_FREEZE + ".sha256"
ROLES = ["Leaf", "Proof", "Split", "Closed", "ForAll", "Unfixed", "Fixes", "Needed", "Nonempty", "Minimal", "Lemma"]
THEOREM_ROLES = ["Proof", "Split", "Closed", "ForAll", "Unfixed", "Fixes", "Needed", "Nonempty", "Minimal", "Lemma"]
STRICT_ROLES = ["Proof", "Split", "Closed", "ForAll", "Unfixed", "Fixes", "Needed", "Nonempty", "Minimal"]
# Names Lean reserves for generated declarations; a hand-written declaration (one with its own declaration range)
# under such a name fails G5.
RESERVED_LAST = re.compile(r"^(rec|recOn|casesOn|noConfusion|noConfusionType|below|brecOn|binductionOn|ibelow|ctorIdx|"
                           r"ctorElim|ctorElimType|sizeOf_spec|inj|injEq|hinj|elim|eq_\d+|eq_def|match_\d+(_\d+)*|"
                           r"proof_\d+(_\d+)*|induct|induct_unfolding|fun_cases|mutual_induct|partial_correctness|"
                           r"fixpoint_induct|eq_unfold|unfold)$")


def lake_exe():
    env = dict(os.environ)
    env["PATH"] = os.path.join(os.path.expanduser("~"), ".elan", "bin") + os.pathsep + env.get("PATH", "")
    return shutil.which("lake", path=env["PATH"]) or "lake", env


# ----------------------------------------------------------------------------------------------------------------------
# Project root, files and hashes

def sha_file(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def sha_text(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def find_root(start=HERE):
    """The nearest ancestor holding a lakefile.toml that declares the lean_lib Quarks."""
    d = os.path.abspath(start)
    while True:
        lf = os.path.join(d, "lakefile.toml")
        if os.path.isfile(lf):
            try:
                cfg = tomllib.load(open(lf, "rb"))
            except Exception:
                cfg = {}
            if any(lib.get("name") == "Quarks" for lib in cfg.get("lean_lib", [])):
                return d
        parent = os.path.dirname(d)
        if parent == d:
            raise SystemExit("guard_quarks: no lakefile.toml declaring the lean_lib Quarks above " + start)
        d = parent


def quarks_srcdir(root):
    cfg = tomllib.load(open(os.path.join(root, "lakefile.toml"), "rb"))
    for lib in cfg.get("lean_lib", []):
        if lib.get("name") == "Quarks":
            return os.path.normpath(os.path.join(root, lib.get("srcDir", ".")))
    raise SystemExit("guard_quarks: the lakefile.toml at %s declares no lean_lib Quarks" % root)


def rel_or_abs(path, root):
    p = os.path.abspath(path)
    if os.path.normcase(p).startswith(os.path.normcase(os.path.abspath(root)) + os.sep):
        return os.path.relpath(p, root).replace("\\", "/")
    return p


def freeze(manifest, files, root, spec=None):
    """Hash the files (or the sections of a spec, whose entries may be globs) into the manifest."""
    rec, sections, meta = {}, {}, {}
    if spec:
        sp = json.load(open(spec, encoding="utf-8"))
        meta = {k: v for k, v in sp.items() if k not in ("sections",)}
        for name, entries in sp["sections"].items():
            paths = []
            for e in entries:
                pat = e if os.path.isabs(e) else os.path.join(root, e)
                hits = sorted(glob.glob(pat, recursive=True)) if any(ch in e for ch in "*?[") else [pat]
                if not hits:
                    raise SystemExit("freeze: the entry %s of section %s matches no file" % (e, name))
                paths += [h for h in hits if os.path.isfile(h)]
            sections[name] = []
            for p in paths:
                r = rel_or_abs(p, root)
                rec[r] = sha_file(p)
                sections[name].append(r)
    for f in files:
        p = f if os.path.isabs(f) else os.path.join(root, f)
        rec[rel_or_abs(p, root)] = sha_file(p)
    out = dict(meta)
    out.update({"root": root, "files": rec})
    if sections:
        out["sections"] = sections
    json.dump(out, open(manifest, "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    if os.path.normcase(os.path.abspath(manifest)) == os.path.normcase(DEFAULT_FREEZE):
        open(FREEZE_SHA_FILE, "w", encoding="utf-8", newline="\n").write(sha_file(manifest) + "  freeze.json\n")
    print("frozen %d files in %s (sha256 %s)" % (len(rec), manifest, sha_file(manifest)))


def check_manifests(manifests, problems):
    """manifests: (path, base) pairs; a relative entry resolves against base (never against the manifest's own
    root field)."""
    n = 0
    for m, base in manifests:
        if not os.path.isfile(m):
            problems.add("G1", "MISSING freeze manifest %s" % m)
            continue
        data = json.load(open(m, encoding="utf-8"))
        for rel, h in data.get("files", {}).items():
            n += 1
            p = rel if os.path.isabs(rel) else os.path.join(base, rel)
            if not os.path.isfile(p):
                problems.add("G1", "MISSING frozen file %s (manifest %s)" % (rel, os.path.basename(m)))
            elif sha_file(p) != h:
                problems.add("G1", "CHANGED frozen file %s (manifest %s)" % (rel, os.path.basename(m)))
    return n


# ----------------------------------------------------------------------------------------------------------------------
# Lean source text

def strip_lean(text):
    """Remove comments (nested block comments, line comments, docstrings) and the contents of string and character
    literals, keeping the line structure; unquote French-quoted identifiers."""
    out = []
    i, n = 0, len(text)
    ident = re.compile(r"[\w'.!?]")
    while i < n:
        if text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        c = text[i]
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == "\n":
                    out.append("\n")
                j += 1
            out.append('""')
            i = j + 1
            continue
        if c == "'" and (i == 0 or not ident.match(text[i - 1])):
            if i + 2 < n and text[i + 1] != "\\" and text[i + 2] == "'":
                out.append("' '")
                i += 3
                continue
            if i + 3 < n and text[i + 1] == "\\" and text[i + 3] == "'":
                out.append("' '")
                i += 4
                continue
        out.append(c)
        i += 1
    s = "".join(out)
    return re.sub("«([^»\n]*)»", r"\1", s)


def parse_imports(stripped):
    imps = []
    for line in stripped.split("\n"):
        s = line.strip()
        if not s or s in ("module", "prelude"):
            continue
        m = re.match(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$", s)
        if m:
            imps += m.group(1).split()
            continue
        break
    return imps


# ----------------------------------------------------------------------------------------------------------------------
# The layout of the library

class Layout:
    def __init__(self, contract):
        self.c = contract
        self.flavours = contract["flavours"]
        self.steps = contract["steps"]["order"]
        self.space_steps = contract["steps"]["space"]
        self.spaces = list(contract["spaces"].keys())
        self.seq = contract["sequence"]
        sc = contract["scope"]
        self.tracks = {w.lower(): kind for kind in ("leptons", "bosons", "hadrons") for w in sc[kind]}
        self.space_words = [w.lower() for w in contract["space_words_new"]]

    def index(self, unit):
        return self.seq.index(unit) if unit in self.seq else 10 ** 6

    def spaces_in(self, word):
        w = word.lower()
        return [s for s in self.spaces if s.lower() in w]

    def classify_segment(self, seg, level):
        """Why a namespace or module segment is not registered (level 1: the flavour position; 2: the step position
        or below)."""
        if seg.lower() in self.tracks:
            return "G12", "a %s construction opened as its own track (%s)" % (self.tracks[seg.lower()][:-1], seg)
        if level >= 2:
            sp = self.spaces_in(seg)
            if len(set(sp)) >= 2:
                return "G8", "a space merged from two (%s: %s)" % (seg, " and ".join(sorted(set(sp))))
            if seg.lower() in self.space_words or seg.lower().endswith("space"):
                return "G8", "a new internal space (%s)" % seg
        return "G5", "an unregistered namespace segment (%s)" % seg

    def bad_segment(self, seg):
        """A segment below the step that names a track, a new space or a merged space (or None)."""
        code, why = self.classify_segment(seg, 2)
        return None if code == "G5" else (code, why)

    def module_info(self, mod):
        """(class, namespace prefix, flavour, step) or (None, reason code, reason) for an unknown module."""
        p = mod.split(".")
        if p == ["Quarks"]:
            return ("root", None, None, None)
        if p[0] != "Quarks":
            return (None, "G4", "a module outside the library Quarks (%s)" % mod)
        if len(p) >= 2 and p[1] == "Core":
            core = self.c["modules"]["core"].get(mod)
            if core:
                return ("core", core["namespace"], None, p[2])
            return (None, "G4", "an undeclared Core module (%s); the Core modules are %s" % (mod, ", ".join(self.c["modules"]["core"])))
        if len(p) >= 2 and p[1] == "All":
            a = self.c["modules"]["all"].get(mod)
            if a:
                return ("all", a["namespace"], "All", p[2])
            return (None, "G4", "an undeclared module of Quarks.All (%s)" % mod)
        if len(p) >= 2 and p[1] not in self.flavours:
            code, why = self.classify_segment(p[1], 1)
            return (None, code, "module %s: %s" % (mod, why))
        if len(p) == 4 and p[2] == "Targets":
            if p[3] in self.steps:
                return ("targets", "Quarks.%s.Targets.%s" % (p[1], p[3]), p[1], p[3])
            code, why = self.classify_segment(p[3], 2)
            return (None, code, "module %s: %s" % (mod, why))
        if len(p) >= 3 and p[2] in self.steps:
            for seg in p[3:]:
                bad = self.bad_segment(seg)
                if bad:
                    return (None, bad[0], "module %s: %s" % (mod, bad[1]))
            return ("step", "Quarks.%s.%s" % (p[1], p[2]), p[1], p[2])
        if len(p) >= 3:
            code, why = self.classify_segment(p[2], 2)
            return (None, code, "module %s: %s" % (mod, why))
        return (None, "G4", "an undeclared module (%s)" % mod)

    def creator(self, info):
        cls, ns, fl, st = info
        if cls == "root":
            return "QS-02A"
        if cls == "core":
            return "QS-02B"
        if cls == "all":
            return "QS-18"
        if cls == "targets":
            return "QS-02B" if fl == "Up" else "QS-12"
        if cls == "step":
            return self.c["up_step_units"][st] if fl == "Up" else "QS-12"
        return None

    def policy_unit(self, info, audited):
        """The unit whose policy governs the declarations of a module, at the time of the audited unit."""
        cls, ns, fl, st = info
        cr = self.creator(info)
        if cls in ("targets", "step") and fl != "Up":
            filler = self.c["flavour_units"][fl]
            return filler if self.index(audited) >= self.index(filler) else cr
        return cr


class Problems:
    def __init__(self):
        self.items = []

    def add(self, code, msg):
        if (code, msg) not in self.items:
            self.items.append((code, msg))

    def codes(self):
        return sorted({c for c, _ in self.items}, key=lambda c: int(c[1:]))


def load_json(path, default=None):
    if path is None:
        return default
    return json.load(open(path, encoding="utf-8"))


# ----------------------------------------------------------------------------------------------------------------------
# The audit

def audit(args):
    contract = load_json(args.contract)
    L = Layout(contract)
    root = os.path.abspath(args.root) if args.root else find_root()
    src = quarks_srcdir(root)
    P = Problems()
    unit = args.unit
    meta = {"unit": unit, "root": root, "srcDir": src}
    if unit not in contract["units"]:
        P.add("G5", "unknown unit %s" % unit)
        return report(P, args, meta)
    uspec = contract["units"][unit]
    iface = contract["interface"]
    foundations = set(contract["foundations"])
    labels = set(contract["labels"])
    sc = contract["scope"]
    late = L.index(unit) >= L.index("QS-02B")

    # ------------------------------------------------------------------ G1: frozen files
    manifests = []
    if os.path.isfile(DEFAULT_FREEZE):
        manifests.append((DEFAULT_FREEZE, find_root(HERE)))
        if os.path.isfile(FREEZE_SHA_FILE):
            want = open(FREEZE_SHA_FILE, encoding="utf-8").read().split()[0]
            if sha_file(DEFAULT_FREEZE) != want:
                P.add("G1", "CHANGED freeze.json itself (its sha256 differs from freeze.json.sha256)")
        else:
            P.add("G1", "MISSING freeze.json.sha256 beside freeze.json")
        meta["freeze_sha256"] = sha_file(DEFAULT_FREEZE)
    else:
        P.add("G1", "MISSING quarks/reports/freeze.json (the frozen upstream)")
    for m in args.freeze or []:
        manifests.append((m, root))
    meta["frozen_files_checked"] = check_manifests(manifests, P)

    # ------------------------------------------------------------------ inputs
    deps = load_json(args.deps)
    decls = deps["declarations"]
    regs = [load_json(r) for r in (args.register or [])]
    if late and not args.claims:
        P.add("G7", "unit %s is audited without claims.json (the frozen targets, atoms and claims)" % unit)
    if late and not args.observations:
        P.add("G9", "unit %s is audited without observations.json (the evidence ledger)" % unit)
    claims = load_json(args.claims, {"atoms": [], "claims": [], "targets": []})
    observations = load_json(args.observations, None)

    leaves, splits, closures, constructions = {}, {}, {}, {}
    observables, packed_reg, inst_reg, claimed, xflav = set(), set(), set(), [], {}
    for r in regs:
        for lf in r.get("leaves", []):
            leaves[lf["name"]] = lf
        for s in r.get("splits", []):
            splits[s["theorem"]] = s
        for c in r.get("closures", []):
            closures[c["theorem"]] = c
        for c in r.get("constructions", []):
            constructions[c["name"]] = c
        observables |= set(r.get("observables", []))
        packed_reg |= {(p["structure"], p["field"]) for p in r.get("packed_fields", [])}
        inst_reg |= {i["name"] for i in r.get("instances", [])}
        claimed += r.get("claimed", [])
        for x in r.get("cross_flavour_reuse", []):
            xflav[x["name"]] = x
    atoms = {a["name"]: a for a in claims.get("atoms", [])}
    claim_by_id = {c["id"]: c for c in claims.get("claims", [])}
    observables |= set(claims.get("observables", []))
    frozen_targets = {t["name"]: t for t in claims.get("targets", [])}

    # ------------------------------------------------------------------ G4: the modules on disk, their imports, tokens
    files = {}
    for dp, dn, fs in os.walk(src):
        reld = os.path.relpath(dp, src).replace("\\", "/")
        top = reld.split("/")[0]
        if reld != "." and (top in ("tools", "reports", "pages") or top.startswith(".")):
            dn[:] = []
            continue
        for f in fs:
            if not f.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(dp, f), src).replace("\\", "/")
            files[rel[:-5].replace("/", ".")] = os.path.join(dp, f)
    infos, unit_modules = {}, []
    for mod, path in sorted(files.items()):
        info = L.module_info(mod)
        if info[0] is None:
            P.add(info[1], info[2])
            continue
        infos[mod] = info
        cr = L.creator(info)
        if L.index(cr) > L.index(unit):
            P.add("G4", "module %s belongs to %s, which has not run before %s" % (mod, cr, unit))
        if L.policy_unit(info, unit) == unit:
            unit_modules.append(mod)
    forb = {k: re.compile(v, re.M) for k, v in contract["tokens"]["forbidden"].items()}
    certified_ok = {m for m, i in infos.items() if i[0] != "targets" and L.index(L.policy_unit(i, unit)) < L.index(unit)}
    for mod, path in sorted(files.items()):
        st = strip_lean(open(path, encoding="utf-8").read())
        for k, rx in forb.items():
            m = rx.search(st)
            if m:
                P.add("G2", "forbidden %s in %s line %d" % (k, rel_or_abs(path, root), st.count("\n", 0, m.start()) + 1))
        for imp in parse_imports(st):
            check_import(mod, imp, infos, L, contract, unit, P, certified_ok)
    meta["modules_on_disk"] = sorted(files)
    meta["unit_modules"] = unit_modules

    # G14: the build is current (an olean older than its source would hide declarations from the reading).
    if files:
        lake, env = lake_exe()
        try:
            r = subprocess.run([lake, "build", "--no-build"] + sorted(files), cwd=root, env=env, capture_output=True,
                               text=True, encoding="utf-8", errors="replace", timeout=1800)
            out = (r.stdout or "") + (r.stderr or "")
            if r.returncode != 0 or "out-of-date" in out:
                P.add("G14", "the build is not current for the modules on disk (lake build --no-build: %s)" %
                      " ".join(out.split())[-300:])
        except FileNotFoundError:
            P.add("G14", "lake was not found; the currency of the build was not checked (fails closed)")

    # ------------------------------------------------------------------ the declarations and their closures
    qdecls = [d for d in decls if d["module"].split(".")[0] == "Quarks"]
    by_name = {d["name"]: d for d in qdecls}
    # The uses of a generated auxiliary (an abstracted proof, a matcher, an equation lemma) belong to the hand-written
    # declaration it was made for.
    extra = {}
    for d in qdecls:
        if not d["isGenerated"]:
            continue
        parts = d["name"].split(".")
        for k in range(len(parts) - 1, 0, -1):
            p = ".".join(parts[:k])
            if p in by_name and not by_name[p]["isGenerated"]:
                e = extra.setdefault(p, {"uses": set(), "phys": set(), "mods": set()})
                e["uses"] |= set(d["typeUses"]) | set(d["valueUses"]) | set(d.get("ctorArgUses", []))
                e["phys"] |= set(d.get("physicsUses", []))
                e["mods"] |= set(d["useModules"])
                break

    def own_uses(d):
        u = set(d["typeUses"]) | set(d["valueUses"]) | set(d.get("ctorArgUses", []))
        return u | extra.get(d["name"], {}).get("uses", set())

    def phys_uses(d):
        return set(d.get("physicsUses", [])) | extra.get(d["name"], {}).get("phys", set())

    def mod_uses(d):
        return set(d["useModules"]) | extra.get(d["name"], {}).get("mods", set())

    reach_memo = {}

    def reach(n):
        """Every constant reached from the Quarks declaration n through Quarks declarations (n excluded)."""
        if n in reach_memo:
            return reach_memo[n]
        seen, stack = set(), [n]
        while stack:
            x = stack.pop()
            d = by_name.get(x)
            if d is None:
                continue
            for u in own_uses(d):
                if u not in seen:
                    seen.add(u)
                    if u in by_name:
                        stack.append(u)
        seen.discard(n)
        reach_memo[n] = seen
        return seen

    prop_quarks = {d["name"] for d in qdecls if d["valueIsProp"] and not d["isProof"]}
    inductives = {d["name"] for d in qdecls if d["isInductiveType"]}

    def is_target(n):
        p = n.split(".")
        return (len(p) >= 4 and p[0] == "Quarks" and p[2] == "Targets") or n.startswith("Patterns.Finite.Targets.") \
            or n.startswith("Patterns.Analysis.Targets.")

    def base_premise(n):
        if any(n.startswith(p) for p in contract["premise_class"]["prefixes"]):
            return True
        if n in (iface["agrees"], iface["agrees_on"], iface["admissible"], iface["omission_witness"]):
            return True
        if n.startswith("Quarks.Core.Evidence.") and n in prop_quarks:
            return True
        if is_target(n):
            return True
        lf = leaves.get(n)
        if lf is not None:
            return lf.get("kind") != "M"
        return ".Leaf." in n and n.startswith("Quarks.")

    def premise_class(n):
        if base_premise(n):
            return True
        return n in prop_quarks and any(base_premise(u) for u in reach(n))

    def target_reach(n):
        return is_target(n) or (n in by_name and any(is_target(u) for u in reach(n)))

    def comparison_class(n):
        cp = iface["comparison_prefix"]
        return n.startswith(cp) or (n in by_name and any(u.startswith(cp) for u in reach(n)))

    def is_port(n, own):
        return any(pt["to"] == own and n.startswith("Quarks.Core.Types.%s.Port." % pt["from"]) for pt in contract["ports"])

    def any_port(n):
        return ".Port." in n and n.startswith("Quarks.Core.Types.")

    def direct_space(n):
        p = n.split(".")
        if n.startswith("Quarks.Core.Types.") and len(p) >= 4:
            return p[3] if p[3] in L.spaces else None
        if len(p) >= 3 and p[0] == "Quarks" and p[1] in L.flavours:
            s = p[3] if (p[2] == "Targets" and len(p) >= 4) else p[2]
            return s if s in L.space_steps else None
        if n in atoms:
            return contract["space_codes"].get(atoms[n].get("code"))
        return None

    space_memo = {}

    def space_set(n):
        """The spaces n reaches: its own, or, for a library name outside every space (a multi-space step, the
        evidence, the common types, a definition of the step), the spaces of everything it reaches, through the
        library's declarations, stopping at a port."""
        if n in space_memo:
            return space_memo[n]
        if any_port(n):
            return set()
        s = direct_space(n)
        if s is not None:
            return {s}
        out, seen, stack = set(), {n}, [n]
        while stack:
            x = stack.pop()
            d = by_name.get(x)
            if d is None:
                continue
            for m in mod_uses(d):
                if contract["upstream_space"].get(m):
                    out.add(contract["upstream_space"][m])
            for u in own_uses(d):
                if u in seen or any_port(u):
                    continue
                seen.add(u)
                ds = direct_space(u)
                if ds is not None:
                    out.add(ds)
                elif u in by_name:
                    stack.append(u)
        space_memo[n] = out
        return out

    def hyp_items(d):
        items = []
        for h in d["propHyps"]:
            items.append({"where": "hypothesis " + h["binder"], "head": h["head"], "uses": h["uses"], "eq": h["eqSides"],
                          "kind": "prop", "defeq": h["defEqConcl"]})
        for pk in d["packedHyps"]:
            where = ("field %s of %s in binder %s" % (pk["field"], pk["structName"], pk["binder"])) if pk["field"] else \
                ("a proposition inside the type of binder %s" % pk["binder"])
            items.append({"where": where, "head": pk["head"], "uses": pk["uses"], "eq": [], "kind": "packed",
                          "defeq": pk.get("defEqConcl", "n/a")})
        for b in d["otherBinders"]:
            for u in b["uses"]:
                if premise_class(u):
                    items.append({"where": "type of binder " + b["binder"], "head": u, "uses": [u], "eq": [],
                                  "kind": "binder-type", "defeq": "n/a"})
        return items

    ctx = {"contract": contract, "L": L, "P": P, "leaves": leaves, "splits": splits, "closures": closures,
           "claim_by_id": claim_by_id, "atoms": atoms, "observables": observables, "labels": labels, "iface": iface,
           "premise_class": premise_class, "base_premise": base_premise, "target_reach": target_reach,
           "comparison_class": comparison_class, "space_set": space_set, "is_port": is_port, "is_target": is_target,
           "by_name": by_name, "infos": infos, "unit": unit, "own_uses": own_uses, "phys_uses": phys_uses,
           "mod_uses": mod_uses, "packed_reg": packed_reg, "inst_reg": inst_reg, "frozen_targets": frozen_targets,
           "xflav": xflav, "constructions": constructions, "reach": reach}

    counts = {}
    for d in qdecls:
        name, mod = d["name"], d["module"]
        counts[mod] = counts.get(mod, 0) + 1
        info = infos.get(mod) or L.module_info(mod)
        if info[0] is None:
            P.add(info[1], "declaration %s: %s" % (name, info[2]))
            continue
        # G3: kinds and axioms, for every declaration, generated or not.
        if d["kind"] in ("axiom", "opaque", "quot"):
            P.add("G3", "%s is a declaration of kind %s" % (name, d["kind"]))
        extra_ax = set(d["axioms"]) - foundations
        if extra_ax:
            P.add("G3", "%s rests on %s" % (name, ", ".join(sorted(extra_ax))))
        if d["isGenerated"]:
            continue
        # G5: a hand-written declaration under a name Lean reserves for generated code.
        comps = name.split(".")
        if any(c.startswith("_") for c in comps) or RESERVED_LAST.match(comps[-1]):
            P.add("G5", "%s is written by hand under a name Lean reserves for generated declarations" % name)
        scope_markers(name, d.get("docString") or "", sc, P)
        check_declaration(d, info, ctx, hyp_items)

    # ------------------------------------------------------------------ registers, ledger, text
    for n, lf in leaves.items():
        if lf.get("kind") not in contract["leaf_kinds"]:
            P.add("G10", "leaf %s has kind %r" % (n, lf.get("kind")))
        if lf.get("kind") == "H":
            if not lf.get("premise") or lf.get("label") not in labels:
                P.add("G10", "H leaf %s needs its premise and one rule-7 label" % n)
            if not n.startswith(iface["premise_prefix"]):
                P.add("G10", "H leaf %s is not a Quarks.Core.H atom" % n)
        if lf.get("kind") in ("R", "O") and not lf.get("statement"):
            P.add("G10", "%s leaf %s needs its statement of what is missing" % (lf.get("kind"), n))
        if is_target(n):
            P.add("G7", "the goal %s is registered as a leaf (a goal used as evidence)" % n)
        if n not in by_name and n.startswith("Quarks."):
            P.add("G10", "leaf %s is not a declaration of the code read" % n)
        if lf.get("kind") == "M":
            if n in by_name and any(base_premise(u) for u in reach(n)):
                P.add("G10", "M leaf %s reaches a premise, evidence predicate or goal; it is not mathematics only" % n)
            if lf.get("status") == "proved" and not any(
                    x["isProof"] and x["conclHead"] == n and not x["propHyps"] and not x["packedHyps"] and not x["otherBinders"]
                    for x in qdecls):
                P.add("G10", "M leaf %s marked proved, but no theorem without binders concludes it" % n)
    for t in claimed:
        d = by_name.get(t)
        if d is None or not d["isProof"]:
            P.add("G10", "claimed theorem %s is not among the theorems read" % t)
    for n in list(splits) + list(closures) + list(constructions):
        if n not in by_name:
            P.add("G10", "registered %s is not a declaration of the code read" % n)
    for o in observables:
        if not o.startswith(iface["observable_prefix"]):
            P.add("G10", "registered observable %s is not under %s" % (o, iface["observable_prefix"]))
    if observations is not None:
        check_observations(observations, contract, labels, P)
    for r in regs + [claims]:
        scope_text(r, sc, P, "register %s" % r.get("unit", "claims") if isinstance(r, dict) else "register")

    # ------------------------------------------------------------------ G14 coverage, G3 log, G13 kernel
    requested = set(deps.get("modules", []))
    ndecl_unit = sum(counts.get(m, 0) for m in unit_modules)
    producing = uspec.get("expects_declarations", True)
    if producing and ndecl_unit == 0:
        P.add("G14", "unit %s read zero declarations in its modules %s (a successful build of zero declarations is a failed unit)"
              % (unit, ", ".join(unit_modules) or "(none on disk)"))
    for m in sorted(files):
        if m not in requested:
            P.add("G14", "module %s is on disk but was not read (give the reader every module of the library)" % m)
    if args.axioms:
        check_axioms_log(args.axioms, [d for d in qdecls if d["isProof"] and not d["isGenerated"] and not d["isPrivate"]],
                         claimed, foundations, P)
    # A built module of the library whose source is gone is replayed by the kernel check (which selects modules by
    # prefix) and can be imported by nothing: it is reported, and is to be removed from .lake/build.
    libdir = os.path.join(root, ".lake", "build", "lib", "lean")
    orphans = []
    for dp, _, fs in os.walk(libdir):
        for f in fs:
            if f.endswith(".olean"):
                mod = os.path.relpath(os.path.join(dp, f), libdir)[:-6].replace(os.sep, ".")
                if mod.split(".")[0] == "Quarks" and mod not in files:
                    orphans.append(mod)
    for m in sorted(orphans):
        P.add("G14", "the build holds the module %s, whose source is not on disk (remove its .olean, .ilean and trace)" % m)
    if args.kernel:
        targets = ["Quarks"] if "Quarks" in files and "Quarks" in requested else sorted(set(files) & requested)
        for m in targets:
            kernel_replay(root, m, P)
    elif producing:
        P.add("G13", "the kernel replay did not run (give --kernel for a producing unit)")
    meta.update({"declarations_read": len(qdecls), "unit_declarations": ndecl_unit})
    return report(P, args, meta)


def check_declaration(d, info, ctx, hyp_items):
    c, L, P = ctx["contract"], ctx["L"], ctx["P"]
    name, mod = d["name"], d["module"]
    cls, ns, fl, st = info
    unit = ctx["unit"]
    pol = L.policy_unit(info, unit)
    pspec = c["units"].get(pol, {})
    iface = c["interface"]
    premise_class, target_reach, comparison_class = ctx["premise_class"], ctx["target_reach"], ctx["comparison_class"]
    own_uses = ctx["own_uses"]
    if cls == "root":
        P.add("G5", "the root module Quarks declares %s" % name)
        return
    # G5: the namespace of the module, and every segment of the name.
    if not (name == ns or name.startswith(ns + ".")):
        parts = name.split(".")
        if len(parts) >= 2 and parts[0] == "Quarks" and parts[1] not in c["scope"]["flavour_or_core_segments"]:
            code, why = L.classify_segment(parts[1], 1)
            P.add(code, "%s (module %s): %s" % (name, mod, why))
        elif len(parts) >= 3 and parts[0] == "Quarks" and parts[1] in L.flavours and parts[2] not in L.steps + ["Targets"]:
            code, why = L.classify_segment(parts[2], 2)
            P.add(code, "%s (module %s): %s" % (name, mod, why))
        else:
            P.add("G5", "%s is outside the namespace %s of its module %s" % (name, ns, mod))
        return
    rest = name[len(ns) + 1:].split(".") if name != ns else []
    for seg in rest:
        bad = L.bad_segment(seg)
        if bad:
            P.add(bad[0], "%s: %s" % (name, bad[1]))
    items = hyp_items(d)
    uses = own_uses(d)
    # Comparison names anywhere in a premise atom, an evidence declaration or a role theorem (G9).
    cmp_ = sorted(u for u in uses if comparison_class(u))
    if cls == "core":
        check_core(d, st, rest, ctx, items, cmp_)
        return
    if cls == "targets":
        check_target(d, st, ctx, items)
        return
    # Steps and Quarks.All: the role, or a declared sub-namespace.
    if rest and rest[0] in ROLES:
        role = rest[0]
    else:
        role = "definition"
        if len(rest) >= 2 and ns + "." + rest[0] not in ctx["by_name"]:
            code, why = L.classify_segment(rest[0], 2)
            P.add(code, "%s: the sub-namespace %s is neither a role nor a declaration (%s)" % (name, rest[0], why))
            return
    allowed_roles = pspec.get("roles")
    if allowed_roles is not None and role != "definition" and role not in allowed_roles:
        P.add("G5", "%s: unit %s writes no %s declarations (%s)" % (name, pol, role, pspec.get("physical_hypotheses", "")))
    if role == "definition" and d["isProof"] and not d["isInstance"]:
        # The ext lemmas that @[ext] writes for a structure of the step, in their exact shape (equalities in, an
        # equality or an equivalence out, nothing packed, no premise), are mathematics about the structure.
        owner = ns + "." + ".".join(rest[:-1]) if len(rest) >= 2 else None
        if rest and rest[-1] in ("ext", "ext_iff") and owner in ctx["by_name"] and ctx["by_name"][owner]["isInductiveType"] \
                and all(h["head"] in ("Eq", "HEq", "Iff") for h in d["propHyps"]) and not d["packedHyps"] \
                and d["conclHead"] in ("Eq", "Iff", "HEq") and not any(premise_class(u) for u in uses):
            return
        P.add("G5", "%s: a theorem outside a role namespace" % name)
        return
    if role == "Leaf" and (d["kind"] != "def" or not d["valueIsProp"] or d["isProof"]):
        P.add("G5", "%s: a Leaf must be a proposition definition (kind %s)" % (name, d["kind"]))
    if role in THEOREM_ROLES and not d["isProof"]:
        P.add("G5", "%s: a %s declaration must be a theorem (kind %s)" % (name, role, d["kind"]))
    # G7: a goal used as evidence, directly or through a definition of the library.
    for it in items:
        for u in set([it["head"]] + it["uses"]):
            if target_reach(u):
                P.add("G7", "%s uses the goal %s as evidence (%s)" % (name, u, it["where"]))
    if role == "Leaf" and target_reach(name):
        P.add("G7", "%s: a leaf whose statement reaches a frozen goal (a goal used as evidence)" % name)
    # G11: assuming the conclusion, or a leaf renaming its goal, at every propositional position.
    if d["isProof"]:
        for it in items:
            if it["defeq"] not in ("yes", "undecided"):
                continue
            if role == "Fixes" and it["kind"] == "prop" and it["head"] == "Eq" and len(it["eq"]) == 2 and \
                    all(s in ctx["observables"] for s in it["eq"]) and not any(
                        h["synEqConcl"] for h in d["propHyps"] if "hypothesis " + h["binder"] == it["where"]):
                continue
            if it["defeq"] == "yes":
                what = "a leaf that renames its goal" if role == "Split" else "a theorem assuming its conclusion"
                P.add("G11", "%s: %s (%s, %s)" % (name, what, it["where"], it["head"]))
            else:
                P.add("G11", "%s: %s could not be shown different from the conclusion (fails closed)" % (name, it["where"]))
    # G6: the head policy of the role, and the binders of a strict role.
    check_heads(d, role, items, pol, pspec, ctx)
    if role in STRICT_ROLES:
        check_binders(d, role, ctx)
    if role in ("Closed", "ForAll"):
        check_closure(d, role, ctx)
    if role == "Split":
        s = ctx["splits"].get(name)
        if s is None:
            P.add("G10", "%s: split not registered (splits)" % name)
        elif d["conclHead"] != s.get("goal"):
            P.add("G10", "%s concludes %s, not its registered goal %s" % (name, d["conclHead"], s.get("goal")))
    if role == "Proof":
        lf = ctx["leaves"].get(d["conclHead"])
        if not lf or lf.get("kind") != "M":
            P.add("G10", "%s proves %s, which is not a registered M leaf" % (name, d["conclHead"]))
    if role == "Fixes":
        sides = d.get("conclEqSides", [])
        if d["conclHead"] != "Eq" or any(s in ctx["observables"] for s in sides):
            P.add("G6", "%s (Fixes) must conclude an equality of the constants, not of the registered observables (%s)" %
                  (name, d["conclHead"] if d["conclHead"] != "Eq" else ", ".join(sides)))
    if role == "Leaf":
        lf = ctx["leaves"].get(name)
        if not lf:
            P.add("G10", "%s: leaf not registered" % name)
        elif lf.get("kind") not in ("M", "R", "O"):
            P.add("G10", "%s: a step leaf has kind M, R or O (an H leaf is a Quarks.Core.H atom); kind %r" % (name, lf.get("kind")))
        if not (d.get("docString") or "").strip():
            P.add("G10", "%s: leaf without its docstring (kind, label and source)" % name)
    if d["isInductiveType"]:
        check_inductive(d, ctx)
    if d["isInstance"] and name not in ctx["inst_reg"]:
        P.add("G10", "%s: typeclass instance not registered (instances)" % name)
    if role in ("Closed", "ForAll", "Unfixed", "Fixes", "Needed", "Nonempty", "Minimal", "Split", "Proof", "Leaf") and cmp_:
        P.add("G9", "%s (%s) uses a comparison value as evidence: %s" % (name, role, ", ".join(cmp_[:6])))
    if cls == "step" and st in L.space_steps:
        check_space_uses(d, st, ctx)
    check_reuse(d, fl, pol, pspec, ctx)


def check_import(mod, imp, infos, L, contract, unit, P, certified_ok):
    head = imp.split(".")[0]
    if head in contract["scope"]["forbidden_dependencies"]:
        P.add("G12", "%s imports %s (%s)" % (mod, imp, contract["scope"]["forbidden_dependencies_note"]))
        return
    if head in contract["math_libraries"]:
        return
    if head == "Quarks":
        info = L.module_info(imp)
        if info[0] is None:
            P.add(info[1], "%s imports %s: %s" % (mod, imp, info[2]))
            return
        if mod == "Quarks":
            if info[0] == "targets" or imp not in certified_ok:
                P.add("G4", "the root imports %s, which is not a certified module of a unit that has passed" % imp)
            return
        mine = infos.get(mod)
        if not mine:
            return
        if L.index(L.creator(info)) > L.index(L.policy_unit(mine, unit)):
            P.add("G4", "%s imports %s, a module of the later unit %s" % (mod, imp, L.creator(info)))
        # Decouple: a space block builds on its own (QS-01_plan.md section 2). It imports the Core modules, its own
        # target module and its own submodules; another space reaches it only through a registered port.
        if mine[0] in ("step", "targets") and mine[3] in L.space_steps:
            own = info[0] == "core" or (info[0] in ("step", "targets") and info[2] == mine[2] and info[3] == mine[3])
            if not own:
                P.add("G8", "%s (the %s block) imports %s, another block; a space block builds on its own" % (mod, mine[3], imp))
        return
    if head in contract["upstream_libraries"]:
        info = infos.get(mod)
        if not info:
            return
        pol = L.policy_unit(info, unit)
        reuse = contract["units"].get(pol, {}).get("reuse", {})
        allowed = set(reuse.get("modules", [])) | set(reuse.get("names", {}).values())
        if imp in set(reuse.get("forbidden_modules", [])) or imp not in allowed:
            P.add("G4", "%s imports %s, which is not in the reuse list of %s" % (mod, imp, pol))
        return
    P.add("G4", "%s imports %s, a module outside mathlib, the library and its declared upstream" % (mod, imp))


def gr_hit(text, sc):
    return re.search(sc["gr_markers"].replace("^GR$", r"\bGR\b"), text) and not re.search(r"(?i)comparison", text)


def scope_markers(name, doc, sc, P):
    gr = re.compile(sc["gr_markers"])
    for s in name.split("."):
        if gr.search(s):
            P.add("G12", "%s: a general-relativity derivation in the library (segment %s); %s" % (name, s, sc["gr_note"]))
            break
    if doc and gr_hit(doc, sc):
        P.add("G12", "%s: its docstring names general relativity outside a comparison; %s" % (name, sc["gr_note"]))
    p1 = re.compile(sc["paper1_markers"])
    if p1.search(name) or p1.search(doc):
        P.add("G12", "%s: paper 1 as a source or premise. %s" % (name, sc["paper1_note"]))
    for kf in sc["known_false"]:
        rx = re.compile(kf["markers"])
        for text in (name, doc):
            if rx.search(text) and not any(cw in text for cw in kf.get("cited_when", [])):
                P.add("G12", "%s states the known-false entry %s (\"%s\"); its proof: %s" % (name, kf["entry"], kf["statement"], kf["proof"]))
                break


def strings_of(obj):
    if isinstance(obj, str):
        yield obj
    elif isinstance(obj, dict):
        for v in obj.values():
            yield from strings_of(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from strings_of(v)


def scope_text(obj, sc, P, where):
    for text in strings_of(obj):
        if re.search(sc["paper1_markers"], text):
            P.add("G12", "%s names paper 1 (\"%s\"): %s" % (where, text[:80], sc["paper1_note"]))
        if gr_hit(text, sc):
            P.add("G12", "%s names general relativity outside a comparison (\"%s\")" % (where, text[:80]))
        for kf in sc["known_false"]:
            if re.search(kf["markers"], text) and not any(cw in text for cw in kf.get("cited_when", [])):
                P.add("G12", "%s states the known-false entry %s (\"%s\"); its proof: %s" % (where, kf["entry"], text[:80], kf["proof"]))


def check_core(d, part, rest, ctx, items, cmp_):
    c, L, P = ctx["contract"], ctx["L"], ctx["P"]
    name = d["name"]
    iface = c["interface"]
    premise_class = ctx["premise_class"]
    if d["isProof"] and not (rest and rest[0] == "Lemma"):
        P.add("G5", "%s: a theorem in a Core module (only Lemma auxiliaries)" % name)
    for it in items:
        bad = [u for u in set([it["head"]] + it["uses"]) if premise_class(u)]
        if bad:
            P.add("G6", "%s (Core) assumes the premise-class %s (%s)" % (name, ", ".join(sorted(bad)), it["where"]))
    if d["isInductiveType"]:
        check_inductive(d, ctx)
    if d["isInstance"] and name not in ctx["inst_reg"]:
        P.add("G10", "%s: typeclass instance not registered (instances)" % name)
    uses = ctx["own_uses"](d)
    if part == "Types":
        seg = rest[0] if rest else ""
        common = c["common_types"].split(".")[-1]
        if seg not in L.spaces and seg != common:
            sp = L.spaces_in(seg)
            if len(set(sp)) >= 2:
                P.add("G8", "%s: a space merged from two (%s)" % (name, " and ".join(sorted(set(sp)))))
            else:
                P.add("G8", "%s: a new internal space (%s); the seven are %s" % (name, seg, ", ".join(L.spaces)))
            return
        own = seg if seg in L.spaces else None
        bad = sorted(u for u in uses if not ctx["is_port"](u, own) and (ctx["space_set"](u) - {own}))
        if bad:
            sp = sorted(set().union(*[ctx["space_set"](u) for u in bad]) - {own})
            if own is None:
                P.add("G8", "%s (common types) uses the spaces %s: a space merged into the common types" % (name, ", ".join(sp)))
            else:
                P.add("G8", "%s merges %s with %s (%s)" % (name, own, ", ".join(sp), ", ".join(bad[:4])))
    elif part == "Premises":
        if not d["valueIsProp"] or d["isProof"] or d["kind"] != "def":
            P.add("G5", "%s: a premise atom is a proposition definition (kind %s)" % (name, d["kind"]))
        a = ctx["atoms"].get(name)
        if a is None:
            P.add("G10", "%s: premise atom not registered in claims.json" % name)
        elif a.get("label") not in ctx["labels"]:
            P.add("G10", "%s: premise atom without one rule-7 label (%r)" % (name, a.get("label")))
        if not (d.get("docString") or "").strip():
            P.add("G10", "%s: premise atom without its docstring (source and label)" % name)
        if cmp_:
            P.add("G9", "%s: a premise atom built on a comparison value (%s)" % (name, ", ".join(cmp_[:6])))
    elif part == "Evidence":
        if not name.startswith(iface["comparison_prefix"]) and cmp_:
            P.add("G9", "%s: a comparison assignment promoted to an observation (it uses %s)" % (name, ", ".join(cmp_[:6])))


def check_target(d, st, ctx, items):
    L, P = ctx["L"], ctx["P"]
    name = d["name"]
    if d["kind"] != "def" or d["isProof"] or not d["valueIsProp"] or d["isInstance"] or d["isInductiveType"]:
        P.add("G7", "%s: a target module holds only proposition definitions (kind %s)" % (name, d["kind"]))
    if not (d.get("docString") or "").strip():
        P.add("G7", "%s: target without its docstring (source IDs)" % name)
    for it in items:
        bad = [u for u in set([it["head"]] + it["uses"]) if ctx["premise_class"](u) and not u.startswith("Quarks.Core.H.")]
        if bad:
            P.add("G7", "%s: a target that assumes the goal or evidence %s (%s)" % (name, ", ".join(sorted(bad)), it["where"]))
    ft = ctx["frozen_targets"].get(name)
    if ft:
        if d.get("typeCanon") is None or sha_text(d["typeCanon"]) != ft.get("type_sha256"):
            P.add("G7", "%s: the statement differs from its frozen form (type)" % name)
        if "value_sha256" in ft and (d.get("valueCanon") is None or sha_text(d["valueCanon"]) != ft.get("value_sha256")):
            P.add("G7", "%s: the statement differs from its frozen form (body)" % name)
    elif ctx["frozen_targets"] and L.index(ctx["unit"]) > L.index(L.policy_unit(ctx["infos"][d["module"]], ctx["unit"])):
        P.add("G7", "%s: a target of an earlier unit that is not frozen in claims.json" % name)
    if st in L.space_steps:
        check_space_uses(d, st, ctx)


def check_heads(d, role, items, pol, pspec, ctx):
    P, iface = ctx["P"], ctx["iface"]
    name = d["name"]
    premise_class = ctx["premise_class"]
    codes = set(pspec.get("codes", []))
    code_atoms = pspec.get("code_atoms", {})
    atoms = ctx["atoms"]
    # Atoms: registered, of the unit's codes, of the unit's own flavour for ROW, and for a unit that receives the
    # space results only through certified exports, carried by an export it uses.
    via = set(pspec.get("space_atoms_only_through", []) or [])
    carried = set()
    if via:
        for u in d["valueUses"]:
            x = ctx["by_name"].get(u)
            if x is not None and ctx["infos"].get(x["module"]) and ctx["L"].policy_unit(ctx["infos"][x["module"]], ctx["unit"]) in via:
                carried |= {h["head"] for h in x["propHyps"]}
    for it in items:
        for u in set([it["head"]] + it["uses"]):
            if not u.startswith(iface["premise_prefix"]):
                continue
            a = atoms.get(u)
            if a is None:
                P.add("G10", "%s assumes %s, which is not a registered atom" % (name, u))
                continue
            code = a.get("code")
            if code not in codes:
                P.add("G6", "%s assumes %s of code %s, outside the codes %s of unit %s" % (name, u, code, sorted(codes), pol))
            elif code in code_atoms and a.get("id") not in code_atoms[code]:
                P.add("G6", "%s assumes %s; unit %s may use only %s of code %s" % (name, u, pol, code_atoms[code] or "none yet", code))
            if code == "ROW" and pspec.get("flavour") in ctx["L"].flavours and a.get("flavour") != pspec.get("flavour"):
                P.add("G6", "%s assumes the ROW atom %s of flavour %s in a %s unit" % (name, u, a.get("flavour"), pspec.get("flavour")))
            if via and code in ctx["contract"]["space_codes"] and u not in carried:
                P.add("G6", "%s assumes the space atom %s directly; unit %s takes the space results only through the "
                      "certified exports of %s" % (name, u, pol, ", ".join(sorted(via))))
    if role in ("definition", "Lemma", "Leaf"):
        for it in items:
            bad = [u for u in set([it["head"]] + it["uses"]) if premise_class(u)]
            if bad:
                P.add("G6", "%s (%s) assumes the premise-class %s (%s); only a role theorem may assume a premise" % (name, role, ", ".join(sorted(bad)), it["where"]))
        return
    if role == "Proof":
        for it in items:
            P.add("G6", "%s (Proof) has the hypothesis head %s (%s); a Proof has none at theorem entry" % (name, it["head"], it["where"]))
        return
    if role == "Split":
        s = ctx["splits"].get(name)
        lv = set(s.get("leaves", [])) if s else set()
        heads = set()
        for it in items:
            heads.add(it["head"])
            if it["kind"] != "prop" or it["head"] not in lv:
                P.add("G6", "%s (Split) assumes %s (%s), not a registered leaf of that split" % (name, it["head"], it["where"]))
            for u in it["uses"]:
                if premise_class(u) and u not in lv:
                    P.add("G6", "%s (Split) uses %s inside %s, not a registered leaf of that split" % (name, u, it["where"]))
            if it["head"] not in ctx["leaves"] and not it["head"].startswith(iface["premise_prefix"]):
                P.add("G10", "%s (Split) assumes %s, which is not a registered leaf" % (name, it["head"]))
        if s and lv - heads:
            P.add("G10", "%s (Split) does not assume its registered leaves %s (exactly the registered leaves)" % (name, ", ".join(sorted(lv - heads))))
        return
    if role in ("Closed", "ForAll"):
        c = ctx["closures"].get(name)
        cl = ctx["claim_by_id"].get(c["claim"]) if c else None
        allowed = set(cl.get("h_heads", [])) | set(cl.get("condition_heads", [])) if cl else set()
        for it in items:
            if it["head"] not in allowed or it["kind"] != "prop":
                P.add("G6", "%s (%s) assumes the foreign head %s (%s); claim %s allows %s" % (name, role, it["head"], it["where"], c["claim"] if c else "?", sorted(allowed)))
            for u in it["uses"]:
                if premise_class(u) and u not in allowed:
                    P.add("G6", "%s (%s) uses %s inside %s, not assigned to its claim" % (name, role, u, it["where"]))
        return
    fixed = {"Unfixed": [iface["agrees"]], "Fixes": [iface["agrees"], "Eq"],
             "Needed": [iface["agrees_on"], iface["admissible"]], "Nonempty": [iface["agrees_on"], iface["admissible"]],
             "Minimal": [iface["agrees_on"], iface["admissible"], iface["omission_witness"]]}
    allowed = set(fixed[role])
    for it in items:
        if it["head"] not in allowed or it["kind"] != "prop":
            P.add("G6", "%s (%s) assumes the foreign head %s (%s); %s allows %s" % (name, role, it["head"], it["where"], role, sorted(allowed)))
        if role == "Fixes" and it["head"] == "Eq":
            sides = it["eq"]
            if len(sides) != 2 or any(s not in ctx["observables"] for s in sides):
                P.add("G6", "%s (Fixes): the equality %s is not between registered observable applications (sides %s)" % (name, it["where"], sides))
        for u in it["uses"]:
            if premise_class(u) and u not in allowed:
                P.add("G6", "%s (%s) uses %s inside %s" % (name, role, u, it["where"]))


def check_binders(d, role, ctx):
    """A strict role theorem binds only what its statement uses, of an inhabited data type, with no instance argument
    outside the contract's list; a Proof binds nothing."""
    P, c = ctx["P"], ctx["contract"]
    name = d["name"]
    if role == "Proof":
        for b in d["otherBinders"]:
            P.add("G6", "%s (Proof) binds %s; a Proof states its registered leaf with no binder (the leaf carries its own quantifiers)" % (name, b["binder"]))
        return
    classes = set(c["roles"]["_strict_instance_classes"])
    empty = set(c["roles"]["_uninhabited_heads"])
    for b in d["otherBinders"]:
        if b["binderInfo"] == "instImplicit" and b["head"] not in classes:
            P.add("G6", "%s (%s) takes the instance argument %s of %s, outside the classes %s" % (name, role, b["binder"], b["head"], sorted(classes)))
        if b["zeroCtorHead"] or (set(b["uses"]) & empty):
            P.add("G6", "%s (%s) binds %s of an uninhabited type (%s); the statement would hold vacuously" % (name, role, b["binder"], b["head"]))
        if not b["usedLater"]:
            P.add("G6", "%s (%s) binds %s, which its statement does not use; an unused binder can only make it vacuous" % (name, role, b["binder"]))


def check_closure(d, role, ctx):
    """A closure concludes its claim's frozen target by name, at a registered construction (or a bound argument for
    ForAll), and, when the claim freezes its whole statement, with that statement (G7, G10)."""
    P = ctx["P"]
    name = d["name"]
    c = ctx["closures"].get(name)
    cl = ctx["claim_by_id"].get(c["claim"]) if c else None
    if c is None:
        P.add("G10", "%s: closure not registered in any register (closures)" % name)
        return
    if cl is None:
        P.add("G10", "%s: claim %s is not in claims.json" % (name, c["claim"]))
        return
    if d["conclHead"] != cl.get("target"):
        P.add("G7", "%s concludes %s, not the frozen target %s of claim %s by name" % (name, d["conclHead"], cl.get("target"), cl["id"]))
    if not ctx["is_target"](d["conclHead"]):
        P.add("G7", "%s concludes %s, which is not a frozen target" % (name, d["conclHead"]))
    cons = set(cl.get("constructions", []))
    for a in d.get("conclArgs", []):
        kind, _, val = a.partition(":")
        if kind == "C" and val in cons:
            continue
        if kind == "B" and (role == "ForAll" or not cons):
            continue
        P.add("G7", "%s concludes its target at %s, not at a registered construction of claim %s (%s)" %
              (name, val[:80], cl["id"], ", ".join(sorted(cons)) or "bound arguments only"))
    if cons and not any(a in ("C:" + x for x in cons) for a in d.get("conclArgs", [])):
        P.add("G7", "%s does not conclude at a registered construction of claim %s (%s)" % (name, cl["id"], ", ".join(sorted(cons))))
    want = cl.get("closure_type_sha256")
    if want and (d.get("typeCanon") is None or sha_text(d["typeCanon"]) != want):
        P.add("G7", "%s: the closure's statement differs from the one frozen for claim %s" % (name, cl["id"]))


def check_inductive(d, ctx):
    P = ctx["P"]
    name = d["name"]
    for fld in d["propFields"]:
        if not fld["isProp"]:
            continue
        bad = [u for u in set([fld["head"]] + fld["uses"]) if ctx["premise_class"](u)]
        if bad:
            P.add("G6", "%s packs the premise-class %s in field %s" % (name, ", ".join(sorted(bad)), fld["field"]))
        if (name, fld["field"]) not in ctx["packed_reg"]:
            P.add("G10", "%s: the propositional %s %s is not registered (packed_fields)" %
                  (name, "position inside field" if fld["inner"] else "field", fld["field"]))


def check_space_uses(d, own, ctx):
    P, c = ctx["P"], ctx["contract"]
    name = d["name"]
    bad = []
    for u in sorted(ctx["own_uses"](d)):
        if ctx["is_port"](u, own):
            continue
        other = ctx["space_set"](u) - {own}
        if other:
            bad.append((u, other))
    if bad:
        sp = sorted(set().union(*[o for _, o in bad]))
        P.add("G8", "%s: a second space's action or types smuggled into the %s block (%s: %s)" %
              (name, own, ", ".join(sp), ", ".join(u for u, _ in bad[:6])))
    for m in ctx["mod_uses"](d):
        s = c["upstream_space"].get(m)
        if s and s != own:
            P.add("G8", "%s: uses the %s module %s inside the %s block" % (name, s, m, own))


def check_reuse(d, fl, pol, pspec, ctx):
    P, c, L = ctx["P"], ctx["contract"], ctx["L"]
    name = d["name"]
    reuse = pspec.get("reuse", {})
    mods = set(reuse.get("modules", []))
    names = reuse.get("names", {})
    forbidden_mods = set(reuse.get("forbidden_modules", []))
    for m in ctx["mod_uses"](d):
        if m.split(".")[0] in c["scope"]["forbidden_dependencies"]:
            P.add("G12", "%s uses %s: %s" % (name, m, c["scope"]["forbidden_dependencies_note"]))
        if m in forbidden_mods:
            P.add("G4", "%s uses the module %s, which unit %s may not reuse" % (name, m, pol))
    for pu in sorted(ctx["phys_uses"](d)):
        u, m = pu.split(" ", 1)
        head = m.split(".")[0]
        if head in c["scope"]["forbidden_dependencies"]:
            P.add("G12", "%s uses %s: %s" % (name, u, c["scope"]["forbidden_dependencies_note"]))
        elif head in c["upstream_libraries"]:
            if u in names or (m in mods and m not in forbidden_mods):
                continue
            P.add("G4", "%s uses %s (module %s), which is not in the reuse list of %s" % (name, u, m, pol))
        elif head == "Quarks":
            p = u.split(".")
            if len(p) >= 2 and p[1] in L.flavours and fl in L.flavours and p[1] != fl and u not in ctx["xflav"]:
                P.add("G4", "%s (%s) uses the %s declaration %s without a registered cross-flavour reuse" % (name, fl, p[1], u))


def check_observations(obs, contract, labels, P):
    schema = contract["observations_schema"]
    if isinstance(obs, list):
        rows = obs
    elif isinstance(obs, dict) and isinstance(obs.get("rows"), list):
        rows = obs["rows"]
    else:
        P.add("G9", "the evidence ledger is neither a list of rows nor an object with a list \"rows\"")
        return
    for r in rows:
        if not isinstance(r, dict):
            P.add("G9", "an evidence row is not an object: %r" % (r,))
            continue
        rid = r.get("id", "?")
        missing = [k for k in schema["row_fields"] if not r.get(k)]
        if missing:
            P.add("G9", "observation %s lacks %s" % (rid, ", ".join(missing)))
        cls = r.get("class")
        if cls not in schema["classes"]:
            P.add("G9", "observation %s has the class %r, not one of %s" % (rid, cls, schema["classes"]))
        if r.get("label") not in labels:
            P.add("G9", "observation %s has no rule-7 label (%r)" % (rid, r.get("label")))
        if r.get("use") not in schema["uses"]:
            P.add("G9", "observation %s has the use %r, not one of %s" % (rid, r.get("use"), schema["uses"]))
        if cls in schema["not_observed_classes"] and r.get("label") == "OBSERVED":
            P.add("G9", "observation %s: a %s row labelled OBSERVED (a comparison assignment promoted to an observation)" % (rid, cls))
        if cls in schema["not_anchor_classes"] and r.get("use") == "anchor":
            P.add("G9", "observation %s: a %s row used as an anchor" % (rid, cls))


def check_axioms_log(path, theorems, claimed, foundations, P):
    text = open(path, encoding="utf-8", errors="replace").read()
    seen = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        seen[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        seen[m.group(1)] = set()
    names = {d["name"] for d in theorems} | {t for t in claimed}
    for t in sorted(names):
        if t not in seen:
            P.add("G3", "theorem %s does not occur in the #print axioms log %s" % (t, os.path.basename(path)))
        elif seen[t] - foundations:
            P.add("G3", "#print axioms: %s depends on %s" % (t, ", ".join(sorted(seen[t] - foundations))))
    if re.search(r"(?m)^.*\berror\b", text):
        P.add("G3", "the #print axioms log %s reports an error" % os.path.basename(path))


def kernel_replay(root, module, P):
    lake, env = lake_exe()
    try:
        r = subprocess.run([lake, "env", "leanchecker", module], cwd=root, env=env, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=3600)
    except FileNotFoundError:
        P.add("G13", "lake was not found on the PATH; the kernel replay of %s did not run (fails closed)" % module)
        return
    if r.returncode != 0:
        P.add("G13", "leanchecker rejects %s: %s" % (module, (r.stderr or r.stdout).strip()[:400]))


def report(P, args, meta):
    sys.stdout.reconfigure(encoding="utf-8")
    for code, msg in P.items:
        print("%s %s" % (code, msg))
    print("guard_quarks audit %s: %d problems%s" % (meta.get("unit", "?"), len(P.items),
                                                     (" (codes " + ", ".join(P.codes()) + ")") if P.items else ""))
    if args.json:
        out = dict(meta)
        out["problems"] = [{"code": c, "message": m} for c, m in P.items]
        out["codes"] = P.codes()
        out["passed"] = not P.items
        json.dump(out, open(args.json, "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    return 0 if not P.items else 1


def axioms_file(args):
    deps = load_json(args.deps)
    names = [d["name"] for d in deps["declarations"] if d["module"].split(".")[0] == "Quarks" and d["isProof"]
             and not d["isGenerated"] and not d["isPrivate"]]
    for r in args.register or []:
        names += load_json(r).get("claimed", [])
    names = sorted(set(names))
    mods = sorted(set(deps.get("modules", [])))
    body = "".join("import %s\n" % m for m in mods)
    body += "\n/-! Generated by guard_quarks.py axioms-file: one `#print axioms` line per public theorem read. -/\n\n"
    body += "".join("#print axioms %s\n" % n for n in names)
    open(args.out, "w", encoding="utf-8", newline="\n").write(body)
    print("%d #print axioms lines written to %s" % (len(names), args.out))
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("freeze")
    f.add_argument("manifest")
    f.add_argument("files", nargs="*")
    f.add_argument("--root")
    f.add_argument("--spec", help="a JSON spec of named sections of files or globs (see quarks/reports/freeze_spec.json)")
    c = sub.add_parser("check")
    c.add_argument("manifests", nargs="+")
    c.add_argument("--root")
    a = sub.add_parser("audit")
    a.add_argument("--unit", required=True)
    a.add_argument("--deps", required=True)
    a.add_argument("--register", action="append")
    a.add_argument("--claims")
    a.add_argument("--observations")
    a.add_argument("--freeze", action="append", help="a manifest checked in addition to quarks/reports/freeze.json")
    a.add_argument("--axioms")
    a.add_argument("--kernel", action="store_true")
    a.add_argument("--root")
    a.add_argument("--contract", default=DEFAULT_CONTRACT)
    a.add_argument("--json")
    x = sub.add_parser("axioms-file")
    x.add_argument("--deps", required=True)
    x.add_argument("--register", action="append")
    x.add_argument("--out", required=True)
    k = sub.add_parser("kernel")
    k.add_argument("modules", nargs="+")
    k.add_argument("--root")
    args = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    if args.cmd == "freeze":
        if not args.files and not args.spec:
            ap.error("freeze needs files or --spec")
        freeze(args.manifest, args.files, os.path.abspath(args.root) if args.root else find_root(), args.spec)
        return 0
    if args.cmd == "check":
        P = Problems()
        root = os.path.abspath(args.root) if args.root else find_root()
        n = check_manifests([(m, root) for m in args.manifests], P)
        for code, msg in P.items:
            print(code, msg)
        print("G1 frozen files: %d checked, %d changed or missing" % (n, len(P.items)))
        return 0 if not P.items else 1
    if args.cmd == "audit":
        return audit(args)
    if args.cmd == "axioms-file":
        return axioms_file(args)
    if args.cmd == "kernel":
        P = Problems()
        root = os.path.abspath(args.root) if args.root else find_root()
        for m in args.modules:
            kernel_replay(root, m, P)
        for code, msg in P.items:
            print(code, msg)
        print("G13 kernel replay: %d modules, %d rejected" % (len(args.modules), len(P.items)))
        return 0 if not P.items else 1
    return 2


if __name__ == "__main__":
    sys.exit(main())
