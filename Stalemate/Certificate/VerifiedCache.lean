import Stalemate.Generation.Frames.FrameCoverage
import Stalemate.Certificate.Replay.TicketQuick

/- Reuse the archive on membership hits and verify every missed row. -/
namespace Chess.Generator.Scan.Repair
open Chess.Cpp Ticket

def test (n : Nat) (a : List Raw) : CheckRow :=
  let idx := index a
  fun r => idx r || Quick.run .reference n r

theorem test_eq {n : Nat} {a : List Raw} (h : Pass .reference n a) :
    test n a = verify n := by
  funext r
  unfold test
  rw [Quick.run_eq]
  change (index a r || verify n r) = verify n r
  cases e : index a r with
  | false => rfl
  | true =>
    have v : verify n r = true := List.all_eq_true.mp h r (member e)
    exact v.symm

def fallback (a c : List Raw) : Bool := Joint.checkTogether (test 17 a) (test 18 c)

theorem sufficient {a c : List Raw} (odd : Pass .reference 17 a)
    (even : Pass .reference 18 c) (h : fallback a c=true) : LeastStalemate 19 := by
  rw [fallback,test_eq odd,test_eq even] at h
  exact Joint.minimum h

def accelerated (a c : List Raw) :=
  let f := test 17 a
  let g := test 18 c
  batches.all (fun sh => Rapid.runWork f g (Split.first sh))

theorem accelerated_eq (a c : List Raw) : accelerated a c = fallback a c := by
  simp only [accelerated, Rapid.work_eq, fallback, Joint.checkTogether]
  rfl

theorem finish {a c : List Raw} (odd : Pass .reference 17 a)
    (even : Pass .reference 18 c) (h : accelerated a c=true) : LeastStalemate 19 :=
  sufficient odd even ((accelerated_eq a c).symm.trans h)
#print axioms finish
end Chess.Generator.Scan.Repair
