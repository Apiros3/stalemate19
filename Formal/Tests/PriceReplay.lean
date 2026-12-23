import ScanPotential
open Chess Chess.Cpp Chess.Generator.Scan Propose
def main (args : List String) : IO Unit := do
  for line in ← IO.FS.lines (args.headD "dev.txt") do
    let some xs := ((line.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "Expected integer input")
    unless xs.size == 414 do throw (IO.userError "Expected a proposal record")
    let row := xs.extract 4 27
    let out := Victim.Exec.evaluateRow row
    let sheet := Propose.build row out
    let val := sheet.potential
    let mut diff := 0
    for k in Routes.kinds do
      for s in squares do
        if val.val k s != xs[28+code k s]!.toNat then diff := diff+1
    let ok := (out.1:Int) > getF row 17 || audit (fromInput row val) out.2 sheet.bids
    IO.println s!"{xs[0]!} {xs[1]!} base={val.base}/{xs[27]!} errors={diff} audit={ok}"
    unless ok && val.base == xs[27]! && diff == 0 do
      throw (IO.userError "Failed price comparison")
    (← IO.getStdout).flush
