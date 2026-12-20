import Lake
open Lake DSL

-- A hand-written executable model of `IntervalSet` (src/interval_set.rs),
-- proved here and compiled into `intervalset-model`, which
-- tests/differential.rs runs against the Rust code. Core Lean only: no
-- Aeneas, no Mathlib.
package «model» where

@[default_target] lean_lib «Model» {}

@[default_target] lean_exe «intervalset-model» where
  root := `Main
