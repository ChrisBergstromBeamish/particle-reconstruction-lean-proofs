import Quarks.Core.Types
import Quarks.Core.Premises
import Quarks.Core.Evidence
import Quarks.Up.Electric
import Quarks.Up.Colour
import Quarks.Up.Flavour
import Quarks.Up.Spin
import Quarks.Up.Inertia

-- The root of the library `Quarks`: the certified modules of the quark construction sequence (QS-02A to QS-18).
-- The library is declared in the parent `lakefile.toml` by the session (`[[lean_lib]] name = "Quarks"`, `srcDir = "quarks"`).
-- QS-02A (29 November 2026) writes this root with no import: no certified module exists yet, and no physics is written
-- before the guard. A unit adds the import of a module here only after its build, its `#print axioms` audit and
-- `tools/guard_quarks.py audit` pass. Target modules (`Quarks/<F>/Targets/*.lean`) are uncertified goals and are never
-- imported here. Read drivers, fixtures and tests are never imported here.
-- QS-02B (30 November 2026) adds its three Core modules after its audit passed (0 problems, freeze edition 4,
-- freeze_sha256 00b53cb9e35e6615c71e55def36339f4dc3a50198b165a42a7c0914f0f49f2af). They hold definitions only: the
-- separate state types, the premise atoms (statements, assumed by nothing here) and the evidence predicate.
-- QS-03 (30 November 2026) adds Quarks.Up.Electric after its audit passed with the kernel replay (0 problems, freeze
-- edition 4, freeze_sha256 00b53cb9e35e6615c71e55def36339f4dc3a50198b165a42a7c0914f0f49f2af): the up quark's electric
-- wave, 19 closures of the QS-03 claims and 31 lemmas, standard axioms only.
-- QS-04 (30 November 2026) adds Quarks.Up.Colour after its audit passed with the kernel replay (0 problems, freeze
-- edition 4, freeze_sha256 00b53cb9e35e6615c71e55def36339f4dc3a50198b165a42a7c0914f0f49f2af): the colour step of the up
-- construction, the colour wave of the prepared whole on the marked loop, 6 closures of the QS-04 claims and 69 lemmas,
-- standard axioms only.
-- QS-05 (30 November 2026) adds Quarks.Up.Flavour after its audit passed with the kernel replay (0 problems, freeze
-- edition 5, freeze_sha256 178507d6260e44c5cc1b1bd1436f780b9a438b495e5ab98403b615e3dc4f7a61; the session's re-audit
-- after the edition-5 refreeze): the up quark's flavour wave, 8 closures of the QS-05 claims and 74 lemmas, standard
-- axioms only.
-- QS-06 (30 November 2026; Codex produced it, the Claude integrator reviewed and edited it once) adds Quarks.Up.Spin
-- after its audit passed with the kernel replay (0 problems, freeze edition 6, freeze_sha256
-- b3d66baaacef30befb984b0334710ea5d0db86aeb6adb26583c2e0776d902e6d): the spin wave of the prepared whole, one
-- coefficient pair and no separate up spin reading, 7 closures of the QS-06 claims and 30 lemmas, standard axioms only.
-- QS-07 (30 November 2026) adds Quarks.Up.Inertia after its audit passed with the kernel replay (0 problems, freeze
-- edition 7, freeze_sha256 a36ff9c87fc47604c8be45c97dc8bd7a7211dc67455ab988bd21382753ab38a7): the up quark's inertia
-- wave on the centre's own clock and the centre response of its carried stores, one carried total fixed and its
-- allocation stopped at the ownership map, 4 closures of the QS-07 claims and 51 lemmas, standard axioms only.
