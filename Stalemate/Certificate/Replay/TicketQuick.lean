import Stalemate.Certificate.Replay.TicketRange
import Stalemate.Certificate.Replay.TicketGraph
import Stalemate.Search.Reserve.ReserveFast
import Stalemate.Certificate.Replay.TicketCover
/-! Entry points for independent compilation of bounded proof blocks.
 Each proof describes the actual decoded list. -/
namespace Chess.Generator.Scan.Ticket.Quick
open Chess.Cpp Chess.Cpp.Victim

def run := Grid.quickRow Exec.Fast.evaluateRow

theorem run_eq (m : Mode) (n : Nat) : run m n = ok m n :=
  funext (Grid.quick_eq Exec.Fast.evaluateRow_eq m n)

@[noinline] def check (m : Mode) (n count : Nat) (s : String) : Bool :=
  match lines s with
  | none => false
  | some xs => decide ((n=17 ∨ n=18) ∧ 0<count ∧ xs.length=count) && xs.all (run m n)

theorem check_eq (m : Mode) (n count : Nat) (s : String) :
    check m n count s=leaf m n count s := by
  simp only [check,leaf,run_eq,show row m n=ok m n from funext (row_eq m n)]
  cases lines s <;> rfl

theorem certify {m : Mode} {n count : Nat} {s : String} (h : check m n count s=true) :
    Pass m n (data s) := (leaf_ok ((check_eq m n count s).symm.trans h)).2.2.2

theorem count_ok {m : Mode} {n count : Nat} {s : String} (h : check m n count s=true) :
    (data s).length=count := (leaf_ok ((check_eq m n count s).symm.trans h)).2.2.1

theorem join_count {a b : List Raw} {x y : Nat} (h : a.length=x) (e : b.length=y) :
    (a++b).length=x+y := by rw [List.length_append,h,e]

#print axioms certify
#print axioms count_ok
end Chess.Generator.Scan.Ticket.Quick
