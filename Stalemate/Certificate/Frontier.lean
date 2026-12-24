import Stalemate.Generation.Scan.ScanSplit

/-! Scheduling data only. The count ignores collisions and capture costs.
    Every prefix width is checked again by the certificate. -/
open Chess Chess.Generator Chess.Generator.Scan

private def weights : List Sq → Array (Array Nat)
  | [] => #[#[1]]
  | a::tail =>
    let rows := weights tail
    let prev := rows.back!
    let row := ((List.range 10).map fun rem =>
      ((Pawnset.choices a rem false).map fun c =>
        let d := Pawnset.pcost a c
        if d>rem then 0 else prev[rem-d]?.getD 0).sum).toArray
    rows.push row

private def costs := weights pawns

private def estimate (w : Split.Work) :=
  let s := w.state
  if s.miss>9 ∨ s.d+s.e>9 then 1
  else max 1 (costs[w.todo.length]![s.rem]?.getD 0)

private def numbers (xs : List Nat) := String.intercalate " " (xs.map toString)

private def visit (out : IO.FS.Stream) : Nat → List Nat → Split.Work → Nat → IO Unit
  | 0, _, _, _ => pure ()
  | depth+1,q,w,credit => do
    let children := Split.children w
    let costs := children.map estimate
    out.putStrLn (numbers q ++ " | " ++ numbers (credit :: costs))
    let total := max 1 costs.sum
    let mut j := 0
    for z in children, c in costs do
      let child := (credit * c + total / 2) / total
      if child>1 && !z.todo.isEmpty then visit out depth (q ++ [j]) z child
      j := j+1

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile (args.head!)
  let out ← IO.getStdout
  for line in input.trim.splitOn "\n" do
    let some (credit::b::p) := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "Expected a positive credit, batch number and an optional path")
    let some w := Split.select b p | throw (IO.userError s!"Unknown batch or path {b} {p}")
    visit out 8 (b::p) w credit
