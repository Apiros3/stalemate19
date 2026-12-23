import ProbeCheck
open Chess Chess.Cpp BitSearch.Correct.Physical
def main : IO Unit := do
  let f ← IO.getStdin
  let start ← IO.monoNanosNow
  let mut tested := 0
  let mut variants := 0
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let some fields := ((line.trim.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "invalid integer")
    unless fields.size == 23 do throw (IO.userError "row must have 23 fields")
    unless checkedRowTables fields do throw (IO.userError s!"Mismatch {tested+1} {line}")
    tested := tested+1
    variants := variants+(Chess.Cpp.alternatives fields).length
  IO.println s!"rows {tested} alternatives {variants} time {(← IO.monoNanosNow)-start} ns"
