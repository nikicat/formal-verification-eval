/-
Property-based testing of the extracted buggy code (`PlaygroundBuggy.Funs`)
with Plausible, Lean's QuickCheck: the specs of `Spec.lean` and friends as
executable checks. Every `#eval` that finds a counterexample is an error,
so this file is not part of any build target; `make plausible-demo` runs it
and counts them. Each property runs with Plausible's own `Nat` generator,
which stays below its size bound (100), and with `W32`, uniform below 2³².
-/
import PlaygroundBuggy.Funs
import Plausible
open Aeneas Aeneas.Std Aeneas.Data.ListN Result playground_buggy Plausible

def u32 (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
def slice (l : List Nat) : Slice U32 :=
  if h : (l.map u32).length ≤ Usize.max then ⟨_, ListN.fromList (l.map u32), h⟩
  else ⟨0, ListN.fromList [], by simp⟩

def isqrtOk (n : Nat) : Bool :=
  match (isqrt (u32 n)).match with
  | .ok r => r.val * r.val ≤ n % 2^32 && n % 2^32 < (r.val + 1) * (r.val + 1)
  | _ => false

def lowerBoundOk (l : List Nat) (x : Nat) : Bool :=
  let a := (l.map (· % 2^32)).mergeSort; let x := x % 2^32
  match (lower_bound (slice a) (u32 x)).match with
  | .ok r => r.val ≤ a.length && (a.take r.val).all (· < x) && (a.drop r.val).all (· ≥ x)
  | _ => false

def barrettOk (q x : Nat) : Bool :=
  let q := q % 2^32; let x := x % 2^32
  q ≤ 1 || match (do let b ← barrett.Barrett.new (u32 q); b.reduce (u32 x)).match with
  | .ok r => r.val == x % q
  | _ => false

def montgomeryOk (k t : Nat) : Bool :=
  let q := 2 * (k % 2^30) + 1
  let t := t % (q * 2^32)
  q ≤ 1 || match (do let m ← montgomery.Montgomery.new (u32 q); m.reduce ⟨BitVec.ofNat 64 t⟩).match with
  | .ok r => r.val < q && (r.val * 2^32) % q == t % q
  | _ => false

def bstOk (ops : List (Bool × Nat)) : Bool := Id.run do
  let mut t : bst.Bst := { root := none }
  let mut model : List Nat := []
  for (ins, k) in ops do
    let k := k % 2^32
    if ins then
      match (t.insert (u32 k)).match with
      | .ok (b, t') => if b != !model.contains k then return false
                       t := t'; model := k :: model
      | _ => return false
    else
      match (t.contains (u32 k)).match with
      | .ok b => if b != model.contains k then return false
      | _ => return false
  return true

/-- Only the invariant: the ranges stay sorted and neither overlap nor touch. -/
def ivOk (ops : List (Nat × Nat)) : Bool := Id.run do
  let ord := core.cmp.OrdU32; let cp := core.marker.CopyU32
  let mut s : interval_set.IntervalSet U32 := { ranges := alloc.vec.Vec.new _ }
  for (a, b) in ops do
    match (interval_set.IntervalSet.insert_range ord cp s (u32 (a % 2^32)) (u32 (b % 2^32))).match with
    | .ok s' => s := s'
    | _ => return false
    let r := s.ranges.val
    for i in [0:r.length] do
      match r[i]?, r[i+1]? with
      | some x, some y => if !(x.hi.val < y.lo.val) then return false
      | _, _ => pure ()
  return true

/-- A `Nat` below 2³², uniform. -/
structure W32 where n : Nat deriving Repr
instance : Shrinkable W32 where shrink w := (Shrinkable.shrink w.n).map (⟨·⟩)
instance : Arbitrary W32 where
  arbitrary := do let ⟨n, _⟩ ← Gen.choose Nat 0 (2^32 - 1) (by omega); return ⟨n⟩

def cfg : Configuration := { numInst := 1000, quiet := false }
#eval Testable.check (cfg := cfg) (∀ n : Nat, isqrtOk n)
#eval Testable.check (cfg := cfg) (∀ n : W32, isqrtOk n.n)
#eval Testable.check (cfg := cfg) (∀ l : List Nat, ∀ x : Nat, lowerBoundOk l x)
#eval Testable.check (cfg := cfg) (∀ l : List W32, ∀ x : W32, lowerBoundOk (l.map (·.n)) x.n)
#eval Testable.check (cfg := cfg) (∀ q x : Nat, barrettOk q x)
#eval Testable.check (cfg := cfg) (∀ q x : W32, barrettOk q.n x.n)
#eval Testable.check (cfg := cfg) (∀ k t : Nat, montgomeryOk k t)
#eval Testable.check (cfg := cfg) (∀ k t : W32, montgomeryOk k.n t.n)
#eval Testable.check (cfg := cfg) (∀ ops : List (Bool × Nat), bstOk ops)
#eval Testable.check (cfg := cfg) (∀ ops : List (Bool × W32), bstOk (ops.map fun (b, w) => (b, w.n)))
#eval Testable.check (cfg := cfg) (∀ ops : List (Nat × Nat), ivOk ops)
#eval Testable.check (cfg := cfg) (∀ ops : List (W32 × W32), ivOk (ops.map fun (a, b) => (a.n, b.n)))

