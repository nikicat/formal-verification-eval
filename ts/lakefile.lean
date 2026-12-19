import Lake
open Lake DSL

-- LemmaScript's Lean library, fetched by scripts/vendor.sh. It requires
-- Velvet 2 from its sibling folder, .vendor/velvet, and Mathlib.
require LemmaScript from ".vendor" / "LemmaScript"

package «playground-ts» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

-- `lsc gen --backend=lean src/<file>.ts` writes <file>.types.lean and
-- <file>.def.lean; <file>.spec.lean and <file>.proof.lean are hand-written.
@[default_target]
lean_lib IntervalSet where
  srcDir := "src"
  roots := #[`«intervalSet.types», `«intervalSet.spec», `«intervalSet.def», `«intervalSet.proof»]

-- The planted bug (demo/intervalSet.ts) with the proof of src/ copied:
-- `lake build Demo` is expected to fail.
lean_lib Demo where
  srcDir := "demo"
  roots := #[`«demoIntervalSet.types», `«demoIntervalSet.spec», `«demoIntervalSet.def», `«demoIntervalSet.proof»]
