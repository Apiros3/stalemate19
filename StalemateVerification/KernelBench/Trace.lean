import NodeProof

/-! Print proposed frontiers. bench.py turns them into separate declarations.
    No output from this program is used as an assumption. -/
open Chess Chess.Cpp

def trace (r : Config) (n : Node) (fuel : Nat) : IO Unit := do
  let some (k,xs) := Fused.frontier r fuel n | throw (IO.userError "Search found a solution")
  let mut line := toString k
  for m in xs do
    line := line ++ s!" {index m.src} {index m.dst} {pieceIndex m.promote}"
  IO.println line
  match fuel with
  | 0 => pure ()
  | d+1 => for m in xs do trace r (child r n m) d
termination_by structural fuel

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines (args.headD "input.txt")
  let some xs := ((lines[0]!.splitOn " ").mapM String.toInt?).map List.toArray
    | throw (IO.userError "Expected decimal numbers")
  unless xs.size=411 do throw (IO.userError "Wrong field count")
  let pot : Potential := ⟨xs[24]!,fun k s => xs[25+pieceIndex k*64+index s]!.toNat⟩
  let r := fromInput (xs.extract 1 24) pot
  if xs[0]! == 18 then trace r (root r white 9 9 0) 18
  else
    trace r (root r black 8 9 0) 17
    trace r (root r white 8 8 0) 16
