# The libraries

Every Lean library of this repository is declared in `lakefile.toml` and is a default build target, so `lake build` builds all seven.

| Library | Folder | What it holds |
|---|---|---|
| `Patterns` | `Patterns/` | The formalization of the documents of the seven internal spaces. [README](README.md) |
| `Pilot` | `Pilot/` | The decomposition of the open goals of `Patterns`, in Lean. [README](README.md) |
| `CollapseFromObservation` | `collapse/collapse-from-observation/` | The Lean test of the author's hypothesis on why observing something makes a collapse definite, with the whole turn from self-interference (TRIP-1) and the domain of the whole-unit test (DOMAIN-1). [README](collapse/collapse-from-observation/README.md) |
| `Quarks` | `quarks/` | The certified modules of the quark construction sequence, units QS-02A to QS-07. [README](quarks/README.md) |
| `InternalWaveSpeed` | `internal-wave-speed/` | What a common internal wave speed would tell us about size (SPEED-1 to SPEED-3). [README](internal-wave-speed/README.md) |
| `MinimumScale` | `minimum-scale/` | Minimum action, minimum separation and the scale of a vibration (MIN-1), and why every derivation rests on an observation (FUND-1). [README](minimum-scale/README.md) |
| `DeltaSpin` | `delta-spin/` | Whether the outgoing pion can distinguish spin 3/2 from spin 1/2 (DELTA-1). [README](delta-spin/README.md) |
