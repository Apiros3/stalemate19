import TicketQuick
open Chess Chess.Generator Chess.Generator.Scan Ticket
def vectorCount (batch : Nat) (p : List Nat) : Option Nat :=
  (Split.select batch p).map fun w => (Pawnset.calls w.sh.1 w.todo w.state).length
def main : IO Unit := do
  for (i,p) in [(9,[0,0,0,0,3]),(9,[0,0,0,0]),(9,[0,0,0]),(8,[0,7,6,14,0,17,21])] do
    IO.println s!"{i} {p} {vectorCount i p}"

theorem large_size : vectorCount 9 [0,0,0]=some 637686 := by native_decide
theorem mid_size : vectorCount 9 [0,0,0,0]=some 55866 := by native_decide
theorem small_size : vectorCount 9 [0,0,0,0,3]=some 671 := by native_decide
theorem nonempty_size : vectorCount 8 [0,7,6,14,0,17,21]=some 6 := by native_decide
#print axioms large_size
