import CppSetup
open Chess Chess.Cpp

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines (args.headD "comparison.txt")
  let mut total := 0
  for line in lines do
    let some xs := ((line.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "Expected signed decimal numbers")
    unless xs.size=411 do throw (IO.userError "Wrong field count")
    let pot : Potential := ⟨xs[24]!,fun k s => xs[25+pieceIndex k*64+index s]!.toNat⟩
    let r := fromInput (xs.extract 1 24) pot
    let ans := run r xs[0]!.toNat
    unless ans.found == (xs[409]! == 1) && ans.nodes == xs[410]!.toNat do
      throw (IO.userError s!"mismatch {repr ans} vs {xs[409]!} {xs[410]!}")
    total := total + ans.nodes
    IO.println s!"{xs[0]!} plies: {repr ans}"
  IO.println s!"Matched {lines.size} searches and {total} nodes"
