import TicketCover
/-! Retain only candidates whose surviving white pieces occupy distinct squares. -/
namespace Chess.Generator.Scan.Ticket
open Chess.Cpp Chess.Cpp.Victim
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

def distinctTargets (row : Raw) : Bool :=
  decide (Keys.survivors (row.toList.take 16)).Nodup

def distinctIndex (rows : List Raw) : CheckRow :=
  let look := index rows
  fun row => !distinctTargets row || look row

def distinctCover (a b : List Raw) : Bool :=
  Joint.checkTogether (distinctIndex a) (distinctIndex b)

theorem distinctRetains {n : Nat} {rows : List Raw}
    (size : n=17 ∨ n=18)
    (inc : checkAll n (distinctIndex rows)=true) : Retains n rows := by
  rw [checkAll_eq] at inc
  intro q l cs st sub ms pl len lim ini ready
  have mem := exhaustive size q l cs st sub ms pl len lim ini ready
  have hit := List.all_eq_true.mp inc _ mem
  simp only [distinctIndex,distinctTargets,ready.spec.ids,
      decide_eq_true (Keys.survivors_nodup q l),Bool.not_true,Bool.false_or] at hit
  exact member hit

theorem minimum_if_distinct {a b : List Raw} (o : Pass .reference 17 a)
    (e : Pass .reference 18 b) (h : distinctCover a b=true) : LeastStalemate 19 := by
  rw [distinctCover,Joint.joint_eq,Bool.and_eq_true] at h
  exact minimum_of_files (verified (distinctRetains (.inl rfl) h.1) o)
    (verified (distinctRetains (.inr rfl) h.2) e)

theorem collisionExample :
    distinctTargets #[6,14,-1,-1,5,5,-1,7,8,-1,18,-1,12,13,21,15,0,1,20480,612433920,1,0,0] = false :=
  by decide +kernel
#print axioms collisionExample
#print axioms minimum_if_distinct
end Chess.Generator.Scan.Ticket
