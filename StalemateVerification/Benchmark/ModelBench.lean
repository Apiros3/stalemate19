import IndexedDFS
open Chess Chess.Cpp

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines (args.headD "expensive.txt")
  let out ← IO.getStdout
  for line in lines do
    let some xs := ((line.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "Expected integers")
    unless xs.size == 414 do throw (IO.userError "Bad field count")
    let pot : Potential := ⟨xs[27]!,fun k s => xs[28+pieceIndex k*64+index s]!.toNat⟩
    let r := fromInput (xs.extract 4 27) pot
    let n := xs[0]!.toNat
    if xs[2]! != 0 || xs[412]! == 2 then throw (IO.userError "Uncached trials only")
    for variant in [0,1,2] do
      let t ← IO.monoNanosNow
      let ans := if variant==0 then run r n else if variant==1 then Fused.run r n else Indexed.run r n
      unless ans.found == (xs[412]! == 1) && ans.nodes == xs[413]!.toNat do
        throw (IO.userError "Unexpected answer")
      let u ← IO.monoNanosNow
      out.putStrLn s!"{n} {xs[1]!} {variant} {ans.found} {ans.nodes} {u-t}"
      out.flush
