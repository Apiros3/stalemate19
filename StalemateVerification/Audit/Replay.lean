import CppDepth
import CppSetup
open Chess Chess.Cpp

/-- Replay a supplied line using exactly the same guards as solve. -/
def follows (r : Config) : Node → List Move → Bool
  | n, [] => match inspect r n with
    | .success => true
    | _ => false
  | n, m::ms => match inspect r n with
    | .branch ex sp t =>
      decide (m ∈ children r n ex sp t) && follows r (child r n m) ms
    | _ => false

theorem replay_implies_hit {r : Config} {n : Node} {ms : List Move}
    (yes : follows r n ms=true) : (solve r ms.length n).found=true := by
  induction ms generalizing n with
  | nil =>
    rw [follows] at yes
    rw [solve.eq_1]
    cases a : inspect r n <;> rw [a] at yes <;> first | contradiction | rfl
  | cons m ms ih =>
    rw [follows] at yes
    cases a : inspect r n <;> rw [a] at yes <;> try contradiction
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    exact (branch_found a).mpr ⟨m,yes.1,ih yes.2⟩

#print axioms replay_implies_hit

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected the positive control")
  let some xs := (((← IO.FS.readFile file).trim.splitOn " ").mapM String.toInt?).map List.toArray
    | throw (IO.userError "Expected signed decimal numbers")
  unless xs.size=411 && xs[0]! == 19 do throw (IO.userError "Wrong input")
  let pot : Potential := ⟨xs[24]!,fun k s => xs[25+pieceIndex k*64+index s]!.toNat⟩
  let r := fromInput (xs.extract 1 24) pot
  let line := loyd.map mirrorMove
  unless follows r (root r black 9 10 0) line do throw (IO.userError "Rejected the 19-ply line")
  IO.println s!"The recursive search admitted all {line.length} plies and accepted the terminal board."
