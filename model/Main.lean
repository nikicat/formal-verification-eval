import Model.IntervalSet

/-!
The compiled model, for `tests/differential.rs`. One test case per line on
stdin: operations separated by `;`, each `i a b` (insert_range), `r a b`
(remove_range) or `c x` (contains), starting from the empty set. One line
per case on stdout: the result of each operation, separated by `;`: the
ranges after an insert or remove, as `lo-hi` pairs separated by spaces, or
`true`/`false` for a contains.
-/

open Model

def showRanges (s : Ranges) : String :=
  " ".intercalate (s.map fun (lo, hi) => s!"{lo}-{hi}")

def runOp (s : Ranges) (op : String) : Except String (Ranges × String) :=
  match (op.splitOn " ").filter (· ≠ "") with
  | ["i", a, b] => match a.toNat?, b.toNat? with
    | some a, some b => let s := insertRange a b s; .ok (s, showRanges s)
    | _, _ => .error s!"bad operation: {op}"
  | ["r", a, b] => match a.toNat?, b.toNat? with
    | some a, some b => let s := removeRange a b s; .ok (s, showRanges s)
    | _, _ => .error s!"bad operation: {op}"
  | ["c", x] => match x.toNat? with
    | some x => .ok (s, toString (mem s x))
    | none => .error s!"bad operation: {op}"
  | _ => .error s!"bad operation: {op}"

def runCase (line : String) : Except String String := do
  let mut s : Ranges := []
  let mut out : Array String := #[]
  for op in (line.splitOn ";").filter (·.any (!·.isWhitespace)) do
    let (s', r) ← runOp s op
    s := s'
    out := out.push r
  return ";".intercalate out.toList

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  match runCase (String.ofList (line.toList.filter (fun c => c ≠ '\n' && c ≠ '\r'))) with
  | .ok r => stdout.putStrLn r; stdout.flush
  | .error e => throw (IO.userError e)
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
