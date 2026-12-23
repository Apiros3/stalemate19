import SpeedCalls
import ScanSplit
open Chess Chess.Generator Chess.Generator.Scan Chess.Kind Chess.Cpp Chess.Ledger

@[noinline] def basic (d : Nat) (slots : List Int) (cs : Option Bool) :=
  squares.filter fun k => decide
    (k∉Pawnset.taken slots ∧ d+trip officerDistance cs k (4,0) king≤9)

def tick (ks : Nat → List Int → Option Bool → List Sq) (w : Split.Work) (tail : List Int) :=
  let slots := w.done ++ tail
  modes.all fun cs => decide ((ks w.sh.2 slots cs).length≤64)

def main (args : List String) : IO Unit := do
  let mode := args.head!.toNat!
  let some w := Split.select args[1]!.toNat! ((args.drop 2).map String.toNat!) | throw (IO.userError "bad path")
  let out ← IO.getStdout
  out.putStrLn s!"mode {mode}, batch {w.sh}, prefix {w.done}"
  out.flush
  let t ← IO.monoNanosNow
  let ok := if mode==4 then true else
    let scan := if mode≥2 then Rapid.calls else scanCalls
    let ks := if mode%2==1 then Rapid.kingSquares else basic
    scan w.sh.1 w.todo w.state (tick ks w)
  unless ok do throw (IO.userError "unexpected traversal result")
  let u ← IO.monoNanosNow
  let count := if mode==4 then (Pawnset.calls w.sh.1 w.todo w.state).length else 0
  out.putStrLn s!"ok {ok}, time {(u-t)/1000} μs, count {count}"
