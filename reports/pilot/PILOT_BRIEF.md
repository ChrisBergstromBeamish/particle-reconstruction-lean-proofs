# The decomposition pilot: decouple, recurse, collapse and solve in order, in Lean

29 November 2026. The pattern sequence's Lean package (`~/lean\patterns`). Management: the physics session (Claude). This brief governs every agent of the pilot.

## 1. The author's words (word for word; archived in `chris_words_2026-11-12`)

`msg_807` (29 November, about 14:15):
> I wonder if we can use the design engine to use decouling and recursion to break down the problem and then parameter collapse and do the repairs directly in lean without converting back to physics? would that make it easier to close the gaps?

`msg_808` (about 14:20), to the restatement in section 2:
> yes, build it

`msg_809` (about 14:24), quoting the session's line "Six need observations or original experimental data that we do not have (P2, P4, P5, P6, P7, P9).":
> I am happy to prove a list of these constants and not yet fixed (if we're not able to fix them).
> It's entirely possible that there are multiple possible values for these which fit all observed data. We should just specify an observation that would be used to fix them.

His method, 26 October 2026 (DECISIONS.md, RL-190):
> In our design engine, we figure out the number of free parameters. Rhe general idea is if we're solving 42 variable at once, it's a very hard problem. In this instance we want to figure out how many independent problems we can solve. We make use of both parameter collapse and seqyentially solving systems. We solve the first set, and create a reduced search space that satisfies the first problem. Then, we sequentially solve the 2nd set of problems.

And 27 November 2026:
> We can fix as long as there are parameters to fix. We can never have a rule. A rule means we don't understand something.
> I never make rules. The observations above can be one of two things. 1. Constraints used to help us choose geomery, or 2. observations that can be used as anchors to fully numerically define the geometry.

## 2. The restatement the author confirmed (`msg_808`)

1. **Decouple.** Lean knows exactly which result uses which premise, so it can split the open goals into independent groups by machine.
2. **Recurse.** Split each open goal into smaller goals, with the split itself a checked theorem ("these pieces give the goal"). Stop when every piece is one of four kinds: plain mathematics; a premise we already have; a missing relationship between the model's own variables; a missing observation.
3. **Collapse and solve in order.** Prove the first group. What it proves is then the only space the next group may work in, and Lean enforces that.
4. **Translate once**, at the end, from Lean back into the documents, instead of at every step.

**The guard.** The list of premises (each with its label) and every target statement are frozen before repairs start. A repair may add definitions, lemmas and proofs only. A goal that would need a new premise stops and comes to the author as a named gap. A script checks that the frozen files did not change. The differences between the Lean statements and the source text recorded by the first Lean run must pass the independent audit (the author's prompt 3) before any repair counts: until then every closure of the pilot is provisional.

## 3. The brief (the question, the method, the expected result, what each outcome means)

**The question.** For every open item of the pattern package (the goals of `Patterns/Finite/Targets.lean` and of agent B's share, the three literal discrepancies E1 and the gaps M1 to M3 and P1 to P9 of the frozen contract, section E), which pieces are mathematics we can close now, which are premises we already have, and which are missing relationships or missing observations; and, for every constant the package leaves free, a proof that it is not yet fixed and the observation that would fix it.

**Why this method can answer it.** Lean checks every step, so a split "these leaves give the goal" is a theorem and not a judgment, and a leaf cannot be hidden inside a proof. The machine reading (`Pilot/Meta.lean`) records, from the elaborated code, which declaration uses which, so the independent groups are computed and not chosen. The engine's parameter collapse (union-find over closed read sets, with the hub check) computes the blocks; its own code is run on an opaque copy as a parity check.

**The expected result.** Three lists, each item with its Lean name: (a) the items closed now, with every premise they rest on at its label; (b) the constants and other unknowns proved not yet fixed, each with the observation that would fix it and the theorem that it would; (c) the missing relationships, each stated exactly in the model's own variables. Plus the independent groups and the order in which they can be solved.

**What each outcome means.** A leaf of kind M that is proved closes mathematics only; the physics it carries is still conditional on the premises it rests on, at their labels. A constant proved not yet fixed is a result, not a defect: the observations on file allow more than one value (the author, `msg_809`), and the named observation is what would fix it. A missing relationship is what is not yet understood (rule 10); it is never closed by an added premise. If the observations named in the documents cannot fix some direction of the constants, that direction is reported exactly, with what is not yet understood about it.

## 4. What is frozen

`reports/pilot/FREEZE_finite.json` (made 29 November, 14:31): the ten modules of `Patterns/Finite/`, `reports/LEAN-2A_report.md`, the data generators and `check_certified.py`, the frozen contract `LEAN-1_verification_contract.md`, the package's `SHA256SUMS.txt` (which hashes the work files and evidence) and the author's three Lean prompts. Agent B's share (`Patterns/Analysis/`, `reports/LEAN-2B_report.md`) is frozen in `FREEZE_analysis.json` when that agent finishes. Nothing frozen may be changed by the pilot; `guard.py check` fails on any change.

The premise register is the contract's section B2 (premise register and law list) and the premise table of `reports/LEAN-2A_report.md` section 16, at the labels given there. A leaf of kind H cites one entry of that register with its label. No other premise exists for the pilot.

## 5. The four kinds of leaf

| Kind | What it is | What closes it |
|---|---|---|
| **M**, plain mathematics | a proposition about mathematical objects only, true or false whatever the physics | a Lean proof (status `proved`), or it stays `open` with an estimate of the work |
| **H**, a premise we already have | one entry of the premise register, with its rule-7 label; a raw observation from the frozen evidence is a premise of label OBSERVED (evaluated values at the label the evidence gives them) | nothing: it is cited. A result resting on it is conditional on it at its label |
| **R**, a missing relationship | a relationship between the model's own variables that the documents do not derive, stated exactly as a Lean proposition | a derivation from the three objects and raw observations, later; never an added premise |
| **O**, a missing observation | a measurement not in the frozen evidence, named as the documents name it (the quantity, the apparatus or preparation, the source line) | the measurement |

A split may assume only leaves (any kind). A leaf of kind H may name only a register entry. A goal that would need a premise outside the register gets a leaf of kind R or O, never H.

## 6. Constants not yet fixed (`msg_809`)

For the unknowns of the package (the 27 physical constants of `Patterns.Finite.Ranks.PhysicalScale`, the discrete unknowns such as the flavour mode numbers and aliases, and the unknowns of P1 to P9), the product is, for each one:

- **U0, what fits all observed data.** One predicate `FitsAll` over all the unknowns together: every frozen observation that bears on them, each at the strength its derivation carries. An anchor (an observation that fixes a combination) enters as an equality of the model's value with the observed one. A constraint enters as the inequality or condition the documents derive. A quoted standard uncertainty is not a bound, and agreement within a fixed number of widths is not by itself an exclusion (the correction of 29 November in the pattern sequence). `FitsAll` is one definition, used by every theorem of this section, so that "all observed data" cannot be narrowed theorem by theorem.
- **U1, not yet fixed.** For each unknown x not fixed by the observations on file, a theorem that more than one value fits: in its strong form, every point that fits all observed data has a partner that also fits and differs in x (`∀ θ, FitsAll θ → ∃ θ', FitsAll θ' ∧ θ' x ≠ θ x`); at least the existence of two fitting points that differ in x. For an unknown that is fixed (for example by the three historical rows), the theorem that it is.
- **U2, the observation that would fix it.** The observation named as the documents name it (contract E2, the space documents' sections A, N and L, `III-patterns.md` T506 to T512), its observable written as a function of the unknowns from the documents' own equations (cited by line), and a theorem that two fitting points that agree on that observable agree on x. For the constants, also the theorem that the whole list of named observations, with the observations on file, fixes every constant (full rank), and that no observation in the list can be dropped.
- Where the documents name no observation that would fix a direction, or do not state how the observable depends on the unknown, that is a leaf of kind R, stated exactly, with what is not yet understood about it (rule 10).

## 6a. A relationship not yet derived: the math for any value of k or f(k) (`msg_811`)

The author, 29 November 2026, about 15:00, word for word:
> there's a decent change the parameters can't be fixed with the internal space reconstruction because multiple values are possible. It's also possible that there are also multiple possibilities for the relationships we're trying to derive.
> There's a good chance that the system is undertertermined at this point. My intuition is that when we work on particle reconstruction, and the early universe, we'll uncover relationships that will fix the constants and provide an anchor to derive the unsolved relationships.
> So, it's acceptable to show that the math holds with any value of k or f(k). a scalar or function.
> I could also say that "it's possible that the geometry cannot be completely numerically defined based on the constraints in the scope of this document.
> That said, we still need to name what would allow us to fully determine the goemetry, even if it is outside of the scope of this doc.

What follows for every leaf of kind R (and for an unknown function, such as a profile \(G_s\)):
1. **Make it a free parameter.** The relationship not yet derived enters as a free scalar `k` or a free function `f`: an explicit argument of the theorem, never a definition with a chosen value. The only conditions on it are the ones the documents derive or state (each an H leaf at its label, for example a sign or a domain); no other condition is added. If a proof needs a condition the documents do not give, that condition is itself what is not yet understood, and it is stated as such.
2. **Prove what holds for every value.** `theorem Pilot.ForAll.<id> (k) (conditions on k) : <claim>`: the claim holds whatever the relationship turns out to be. Such a claim does not wait for the relationship, and is closed at the strength of its conditions.
3. **Where the claim depends on the value**, prove it: two values (or two functions), each meeting every condition, with different outcomes. That is the relationship not yet fixed, in the same form as the constants of section 6 (U1). Then name what would fix it (U2).
4. **Name what would fix it even outside this document's scope.** The observation or the relationship is named as precisely as the documents allow, with where it would come from, marked `outside this document's scope` when it does (for example the particle reconstruction or the early universe, the author's two named places). A proposal of the agent's is marked as such (UNTRACED).
5. **Wording, rule 9.** Two different things must not be merged:
   - (a) **Proved**: the observations and premises on file leave a constant, a direction or a relationship free (a U1 or a two-value theorem). Write it as proved, for every observed value, not as "possible".
   - (b) **Not shown either way**: that no derivation within the document's scope could fix it. For (b) the author's sentence is the right one: "it's possible that the geometry cannot be completely numerically defined based on the constraints in the scope of this document."

## 7. Names the machine reads

The machine reading decouples by these names; use them exactly.

| Namespace | What goes in it |
|---|---|
| `Pilot.Leaf` | every leaf, as `def <id> : Prop` (with its parameters, if any), its kind, label and source in its docstring |
| `Pilot.Split` | every split: `theorem <goal>_split : <leaves> → <goal statement>`; its hypotheses are leaves only |
| `Pilot.Proof` | every proof of a leaf of kind M, `theorem <id> : Pilot.Leaf.<id> ...`, without hypotheses |
| `Pilot.Closed` | every closure of a frozen goal, `theorem <goal>_closed : Patterns.Finite.Targets.<goal> <instance> ...` (the frozen definition by name, so Lean enforces the statement); an instance argument is a registered construction |
| `Pilot.Obs`, `Pilot.Candidate` | observables on file and observables that would fix, as functions of the unknowns (`Theta → ℝ` and the like) |
| `Pilot.Fits` | one predicate per system of unknowns, `Pilot.Fits.<System>`: "fits all observed data" for that system |
| `Pilot.Unfixed.<System>`, `Pilot.Fixes.<System>`, `Pilot.Needed.<System>` | the U1 and U2 theorems of section 6, and the theorems that no named observation can be dropped |
| `Pilot.ForAll` | section 6a: a claim proved for every value of a free scalar `k` or function `f`; its hypotheses are registered leaves only (the documents' conditions on `k` or `f`, as H leaves) |

**The generator (the author, `msg_810`: "let's write in in php as much as possible so we can save tokens when we run it").** The uniform theorems of section 6 are not written by an agent: `reports/pilot/scripts/gen_system.py <table.json> <out_dir>` reads one table of a system (its unknowns, the anchors and constraints on file with their rows, the candidate observations that would fix, each with its source and label), computes with exact rational arithmetic, writes `Pilot/P/<System>.lean` (the predicate, and for every unknown the theorem that it is fixed, or not yet fixed, or fixed once the candidates are made; the theorem that each candidate is needed; the directions no listed observation fixes), builds it, runs the machine reading and the guard, and writes `summary_<System>.json` and `TABLE_<System>.md`. An agent's work is the table, read from the documents with every row cited, and the proofs a program cannot write.

Each track keeps a register `reports/pilot/<track>/register.json`:

```json
{"track": "...",
 "leaves": [{"name": "Pilot.Leaf.x", "kind": "M|H|R|O", "status": "proved|open|cited|missing",
             "label": "for H only: DERIVED|OBSERVED|EXPLANATION|HINT|IMPORT|UNTRACED",
             "premise": "for H only: the register entry", "source": "file and lines", "goal": "the frozen goal or gap it serves",
             "estimate": "for an open M leaf: the work, in plain words"}],
 "instances": [{"name": "Pilot....", "for_goal": "...", "source": "the source lines that describe the construction"}]}
```

The hypotheses each namespace may assume are fixed by the guard, not by a track: a `Pilot.Split` theorem assumes registered leaves only; a `Pilot.Closed` theorem assumes leaves of kind H only (a closure conditional on premises at their labels); a `Pilot.Proof` theorem assumes nothing; a `Pilot.Unfixed` theorem assumes `Pilot.Fits.FitsAll` only; a `Pilot.Fixes` theorem assumes `Pilot.Fits.FitsAll` and equalities of observables only. The independent check then reads what the guard cannot: that `FitsAll` holds every frozen observation at its strength, that every H leaf says exactly what its register entry says, that every instance is the construction its source describes, and that no split is empty (a leaf that restates its goal splits nothing).

## 8. The guard

Run from `~/lean/patterns`:

```sh
python -I -B reports/pilot/scripts/guard.py check reports/pilot/FREEZE_finite.json     # G1: nothing frozen changed
lake env lean Pilot/Read<Track>.lean                                                    # writes reports/pilot/<track>/deps.json
python -I -B reports/pilot/scripts/guard.py audit reports/pilot/<track>/deps.json reports/pilot/<track>/register.json
```

G1 frozen files unchanged. G2 no `sorry`, `admit`, axiom declaration, `native_decide`, `implemented_by`, `extern`, `unsafe` or kernel-skipping option in a `Pilot` file, and every `Pilot` theorem rests on `propext`, `Classical.choice` and `Quot.sound` only. G4 every hypothesis of a `Pilot.Split` theorem is a registered leaf. G5 every leaf has one of the four kinds; an H leaf names its premise and label; an M leaf marked proved has its proof. A closure of a frozen goal names the frozen definition (G3, enforced by Lean). A track is done only when `audit` exits 0.

## 9. How to compile

- The library `Pilot` is in `lakefile.toml` (added by the session, 29 November). Agent A's ten modules are built (`.lake/build`), so a pilot module may `import Patterns.Finite.<Module>`.
- Check a module with `lake env lean Pilot/<Path>.lean`. When one of your pilot modules imports another of yours, build the imported one with `lake build Pilot.<Module>`; if Lake reports that another build holds the lock, wait a minute and run it again.
- Never run `lake build` without a module target, never `lake update`, `lake clean` or `lake exe cache`, and never change `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Patterns.lean` or anything under `Patterns/`.
- Data from the evidence is generated by a script you keep under `reports/pilot/<track>/scripts/`, never typed by hand; the script prints the sha256 of every evidence file it reads.
- Write every file with the Write tool, never through a shell heredoc or echo. Do not contact any outside service.

## 10. Tracks

| Track | Agent | Scope | Folder |
|---|---|---|---|
| P | PILOT-P | section 6 for all unknowns; P1 to P9 of the contract, each as unknowns, U0 to U2 and leaves | `Pilot/P/`, `reports/pilot/P/` |
| MF | PILOT-MF | the 15 goals of `Patterns/Finite/Targets.lean`, E1, M1 to M3 where they touch these goals | `Pilot/MF/`, `reports/pilot/MF/` |
| MA | PILOT-MA (after agent B) | agent B's blocked goals | `Pilot/MA/`, `reports/pilot/MA/` |

After the tracks: the session runs the machine reading over all of them, the blocks (with engine parity) and the guard; then one independent check (Iron Man, one round); then the translation, once, into one report for the author.

## 11. Done tests

1. Every open item of the track is either closed (its theorem named, its premises at their labels) or split into leaves of the four kinds, with the split proved.
2. Section 6 is complete for the track's unknowns: `FitsAll`, U1 for every unknown, U2 for every unknown not yet fixed, or the R leaf that says what is not yet understood.
3. `guard.py check` and `guard.py audit` exit 0; every module compiles; logs kept in `reports/pilot/<track>/logs/`.
4. The track's report `reports/pilot/<track>/REPORT.md`: the table of items and leaves (Lean name, kind, status, label, source); the unknowns with U1/U2; a premise table and law list (rule 7); the general-relativity premises touched (rule 8); every place where a formal statement is weaker or stronger than its source (rule 9); what is not yet understood (rule 10); the token cost if known.
