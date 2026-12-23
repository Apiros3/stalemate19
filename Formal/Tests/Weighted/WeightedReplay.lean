import WeightedTests
/-! Smoke check for archive lines. Input is n followed by 23 integer
    fields per line. Only the four numerical post-filters are exercised. -/
open Chess Chess.Cpp Chess.Post

def checkLine (n : Nat) (row : Raw) : Bool :=
  let h := ((row.toList.take 16).filter (· < 0)).length
  let w := (getF row 17).toNat + (18-n)
  let d := (getF row 20).toNat
  let st : GState := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False,
    [],h,w,d,fun _ => -1⟩
  Check.fourTests row st (d+(getF row 21).toNat)

def main : IO UInt32 := do
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let row := (line.trim.splitOn " ").filterMap String.toInt?
    if row.length != 24 then throw (IO.userError s!"invalid row {count}")
    let t ← IO.monoMsNow
    let ok := checkLine row.head!.toNat row.tail!.toArray
    if !ok then throw (IO.userError s!"failed at line {count+1}")
    count := count + 1
    IO.println s!"{count} accepted in {(← IO.monoMsNow)-t}ms"
    (← IO.getStdout).flush
  return 0
