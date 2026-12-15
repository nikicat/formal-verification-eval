import Lake
open Lake DSL

-- The Aeneas Lean library: the `Result` monad, machine integers (U32, Usize…),
-- slice models, and the `step` / `scalar_tac` tactics. Pinned to the same
-- Aeneas commit as the `aeneas` binary in scripts/extract.sh: the generated
-- code and this library must come from one version.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" @ "b89ab1eb38812ae8d668fae9974bbb92ca3eb37f" / "backends/lean"

package «playground» where

@[default_target] lean_lib «Playground» {}

/-- Idiomatic Rust (`idioms/`): what Aeneas translates, and its proofs. -/
@[default_target] lean_lib «Idioms» {}

/-- The pre-proof code and the failing proof attempt (see `make demo`). Not a
default target: it is meant to fail. -/
lean_lib «PlaygroundBuggy» {}
