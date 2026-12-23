import VFastRow

open Chess Chess.Cpp Chess.Cpp.Victim
def main (argv : List String) : IO Unit := do
  let raw ← IO.FS.readFile argv[0]!
  let lines := ((raw.splitOn "\n").filter (·!="")).take ((argv[1]?.bind String.toNat?).getD 32)
  for line in lines, i in [:lines.length] do
    let data := (((line.trim.splitOn " ").filter (·!="")).map fun s=>s.toInt!).toArray
    if data.size != 492 then throw (IO.userError "Wrong column count")
    let x := data.extract 1 24
    let f := Exec.rowSurface x
    let mut failures := 0
    for k in [:64] do
      let pos := decodeSq k
      let w := data[409]!.toNat.testBit k
      let v := data[410+k]!.toNat
      let y := f.death pos
      if f.wall pos != w || y != v then
        IO.println s!"row {i} square {k} wall {f.wall pos}/{w} death {y}/{v}"
        failures := failures+1
    if failures>0 then throw (IO.userError s!"Mismatch at {failures} squares")
    IO.println s!"row {i} OK"
