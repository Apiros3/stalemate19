import WeightedTests
open Chess Chess.Cpp Chess.Post Kind

def columns : List (Kind × Tag) :=
  [(queen,some (3,0)),(rook,some (0,0)),(rook,some (7,0)),
   (bishop,some (2,0)),(bishop,some (5,0)),(knight,some (1,0)),
   (knight,some (6,0)),(king,some (4,0))] ++
  files.map (fun a => (pawn,some (a,1))) ++
  [queen,rook,bishop,knight].map (fun k => (k,none))

@[noinline] def exportPrices (cap : Nat) (base : Nat) (f : Surface) (m : Metric) : List Nat :=
  let line := (List.range 64).map decodeSq
  [base] ++ (line.flatMap fun s => [f.death s,(f.wall s).toNat]) ++
    line.flatMap fun s => columns.map fun c => min (cap+1) (m.cost s c.1 c.2)

def data (row : Raw) (cap : Nat) : List Nat :=
  let x := Victim.Exec.evaluateRow row
  exportPrices cap x.1 x.2 (Capture.fastMetric x.2)

def main : IO UInt32 := do
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let raw := (line.trim.splitOn " ").filterMap String.toInt?
    if raw.length != 1434 then throw (IO.userError s!"invalid line {count} {raw.length}")
    let row := (raw.tail!.take 23).toArray
    let cap := raw[24]!.toNat
    let actual := data row cap
    let expected := (raw.drop 25).map Int.toNat
    if actual != expected then
      for (j, (a, b)) in (actual.zip expected).zipIdx.map Prod.swap do
        if a != b then throw (IO.userError s!"line {count+1} index {j} Lean {a} C++ {b}")
      throw (IO.userError "incorrect table length")
    count := count+1
    IO.println s!"{count} match ({cap})"
    (← IO.getStdout).flush
  return 0
