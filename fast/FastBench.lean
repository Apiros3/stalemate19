import Fast
open BitSearch
def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines (args.headD "expensive.txt")
  let mut total := 0
  let mut prior := 0
  let mut last := 0
  let mut lastkey := 0
  let mut totalNs := 0
  let out ← IO.getStdout
  for line in lines do
    let some xs := ((line.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "Expected integers")
    unless xs.size == 414 do throw (IO.userError s!"Expected 414 fields, got {xs.size}")
    let n := xs[0]!.toNat
    let i := xs[1]!.toNat
    let memo := xs[2]! == 1
    let retry := xs[3]! == 1
    let key := n*1000000+i
    if !retry then prior := 0
    else unless lastkey == key && last == 0 do throw (IO.userError "unexpected retry")
    if memo && !retry then
      unless lastkey == key && last == 2 do throw (IO.userError "expected cutoff")
    let before ← IO.monoNanosNow
    let r := setup geometry xs
    let tick ← IO.monoNanosNow
    let ans := Fast.run r n memo prior
    let after ← IO.monoNanosNow
    unless ans.1 == xs[412]!.toNat && ans.2 == xs[413]!.toNat do
      throw (IO.userError s!"Mismatch {n}/{i}/{memo}/{retry}: {ans} vs {xs[412]!} {xs[413]!}")
    total := total+ans.2
    totalNs := totalNs+(after-tick)
    prior := prior+ans.2
    last := ans.1
    lastkey := key
    out.putStrLn s!"{n} {i} {xs[2]!} {xs[3]!} {ans.1} {ans.2} {tick-before} {after-tick}"
    out.flush
  IO.eprintln s!"Matched {lines.size} calls, {total} nodes, {totalNs} search ns"
