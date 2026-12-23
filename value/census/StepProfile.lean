import ScanSplit

/-! Measure the real king step from a selected pawn leaf with an
    unconditional success callback in both parity windows. -/
open Chess Chess.Generator Chess.Generator.Scan Chess.Kind Chess.Cpp Chess.Ledger
open Chess.Endpoint Chess.Reconstruct Chess.Generator.Cpp

@[noinline] def success (_ : Raw) := true

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  let batch := args.head!.toNat!
  let path := args.tail.map String.toNat!
  let some w := Split.select batch path | throw (IO.userError "bad path")
  if !w.todo.isEmpty then throw (IO.userError "incomplete path")
  out.putStrLn s!"selected {batch} {path}, slots {w.done}, remaining {w.state.rem}"
  for cs in modes do
    for k in squares.filter (fun k => decide
        (k ∉ Pawnset.taken w.done ∧ w.sh.2 + trip officerDistance cs k (4,0) king ≤ 9)) do
      out.putStrLn s!"start {cs} {k}"
      out.flush
      let t ← IO.monoNanosNow
      let ok := Joint.kingStep success success w.sh w.done cs k
      let u ← IO.monoNanosNow
      out.putStrLn s!"done {cs} {k}, ok {ok}, {(u-t)/1000000} ms"
      out.flush
