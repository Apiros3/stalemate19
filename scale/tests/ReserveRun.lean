import ReserveFast
open Chess Chess.Cpp Chess.Cpp.Victim Chess.Cpp.Victim.Exec
def signatureOf (x : Nat × Surface) : List Nat := x.1 :: (squares.map fun s => x.2.death s) ++
    (squares.map fun s => (x.2.wall s).toNat)

def main (args : List String) : IO Unit := do
  let mut rows : Array Raw := #[]
  for line in ← IO.FS.lines (args.headD "sample10.txt") do
    let some xs := ((line.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "invalid input")
    if xs.size != 23 then throw (IO.userError s!"{xs.size} columns, need 23")
    rows := rows.push xs
  let mut acc := 0
  let mut original := 0
  let mut quick := 0
  let speed := args.length>1
  for row in rows do
    let before ← IO.monoNanosNow
    let a := signatureOf (Fast.evaluateRow row)
    let now ← IO.monoNanosNow
    quick := quick + (now-before)
    if !speed then
      let b := signatureOf (Exec.evaluateRow row)
      let after ← IO.monoNanosNow
      original := original + (after-now)
      unless a == b do throw (IO.userError "Mismatch")
    acc := acc + a.sum
  IO.println s!"{rows.size} rows, optimized {quick/1000000} ms, original {original/1000000} ms, accumulated {acc}"
