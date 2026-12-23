import TicketRange
open Chess Chess.Generator Chess.Generator.Scan Ticket
def main (args : List String) : IO Unit := do
  let file::_ := args | throw (IO.userError "Expected a file of rows")
  let mut seen : Std.HashSet (List Int) := {}
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.trim.isEmpty then continue
    let some r := Ticket.parse line | throw (IO.userError "bad row")
    let p := (r.extract 8 16).toList.map Pawnset.compress
    if seen.contains p then continue
    seen := seen.insert p
    let d := (p.zipIdx.map fun (c,k) => Pawnset.pcost (k,1) c).sum
    let mut w := Split.first (false,d)
    let mut path := []
    for c in p do
      let ws := Split.children w
      let j := ws.findIdx fun b => b.done == w.done++[c]
      let some v := ws[j]? | throw (IO.userError s!"Invalid branch {d} {p}")
      path := path ++ [j]
      w := v
    IO.println s!"batch={d} path={path} slots={p}"
