import Stalemate.Generation.Pawns.KingCalls

namespace Chess.Generator.Pawnset
open Kind Ledger PawnPath Keys Reconstruct Endpoint

def reference (mode : Option Bool) (a : Sq) (c : Int) : Bool :=
  decide (0≤c ∧ dest c=refSquare mode a)

def undecided (mode : Option Bool) (a : Sq) (c : Int) : Bool :=
  decide (a≠(4,0)) && !reference mode a c

def awayCount (mode : Option Bool) (a : Sq) (c : Int) :=
  if undecided mode a c then 1 else 0

def kingCharge (mode : Option Bool) (a : Sq) (c : Int) :=
  if a=(4,0) then effort mode a c else 0

set_option maxHeartbeats 6000000 in
private theorem check :
    (modes.all fun mode => officers.all fun a => squares.all fun t => decide
      (t=refSquare mode a ∨
       1 ≤ officerDistance (baseKind a.1) (refSquare mode a) t))=true := by decide +kernel

theorem entry (mode : Option Bool) (a : Sq) (ha : a ∈ officers) (x : Int) :
    awayCount mode a x + kingCharge mode a x ≤ effort mode a x + loss x := by
  by_cases king : a=(4,0)
  · simp [awayCount,kingCharge,undecided,king]
  have row : a.2=0 := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; rfl
  have on : dest x ∈ squares := by
    rw [mem_squares]; unfold dest xy; simp only; constructor <;> omega
  have opt : mode ∈ modes := by rcases mode with _|(_|_) <;> decide
  have le := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check mode opt) a ha) (dest x) on)
  simp only [awayCount,kingCharge,king,if_false,Nat.add_zero,undecided,reference,effort,
    trip,piece,row,if_true,loss,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,ne_eq]
  split <;> split <;> try omega
  all_goals simp_all <;> omega

def activeOfficers (mode : Option Bool) (f : Sq → Int) :=
  officers.filter fun a => undecided mode a (f a)

theorem account_officers (mode : Option Bool) (f : Sq → Int) :
    (activeOfficers mode f).length + effort mode (4,0) (f (4,0)) ≤
    account f (effort mode) officers + account f (fun _ => loss) officers := by
  have equality : account f (kingCharge mode) officers = effort mode (4,0) (f (4,0)) := by
    change ([kingCharge mode (0,0) (f (0,0)), kingCharge mode (1,0) (f (1,0)),
             kingCharge mode (2,0) (f (2,0)), kingCharge mode (3,0) (f (3,0)),
             kingCharge mode (4,0) (f (4,0)), kingCharge mode (5,0) (f (5,0)),
             kingCharge mode (6,0) (f (6,0)), kingCharge mode (7,0) (f (7,0))]).sum = _
    simp [kingCharge]
  rw [←equality]
  suffices gen : ∀ ids : List Sq, ids ⊆ officers →
      (ids.filter fun a => undecided mode a (f a)).length + account f (kingCharge mode) ids ≤
        account f (effort mode) ids + account f (fun _ => loss) ids from gen _ (fun _ h => h)
  intro ids
  induction ids with
  | nil => simp [account]
  | cons a ids ih =>
    intro sub
    have t := entry mode a (sub (by simp)) (f a)
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    simp only [account,List.map_cons,List.sum_cons,List.filter_cons] at tail ⊢
    by_cases active : undecided mode a (f a)=true <;>
      simp only [awayCount,active,Bool.false_eq_true,if_true,if_false,List.length_cons] at t ⊢ <;> omega

def remaining (f : Sq → Int) (mode : Option Bool) :=
  9 - account f pawnPart - effort mode (4,0) (f (4,0))

/-- The early missing + nact - min(nact,w) >= budget cut never removes
    the true partition of officers into stationary and active identities. -/
theorem first_cut (mode : Option Bool) (f : Sq → Int)
    (moves : account f (effort mode) ≤ 9) (lost : account f (fun _ => loss) ≤ 8) :
    let n := (activeOfficers mode f).length
    let w := remaining f mode
    account f (fun _ => loss) pawns + n - min n w < 9 := by
  have active := account_officers mode f
  have part : account f pawnPart pawns ≤ account f (effort mode) pawns := by
    unfold account; generalize pawns = ids
    induction ids with
    | nil => exact Nat.le_refl _
    | cons a ids ih => exact Nat.add_le_add (pawn_le mode a _) ih
  rw [plus] at moves lost
  simp only [remaining,partitions]
  omega

theorem officer_partition {p q : Pos} {l : Labels} {ms : List Move}
    (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ 18) (run : play p ms=some q)
    (turn : q.turn=white) (st : stale q=true) :
    ∃ sh ∈ batches, ∃ cs, Shared cs q l ∧
      (project q l,cs,q.royal white) ∈ kings sh ∧
      let f := field q l
      let n := (activeOfficers cs f).length
      let w := remaining f cs
      account f (fun _ => loss) pawns + n - min n w < 9 := by
  obtain ⟨sh,mem,cs,share,branch⟩ := complete tr first len limit run turn st
  have cap := normalized tr first len turn (by decide)
  have travel := cap.limit .labor
  have losses := cap.limit .losses
  simp only [initial,saving,budget] at travel losses
  have lower := spend_le cap.valid share
  have killed := loss_exact cap.valid
  have num := loss_eq q l
  unfold lossTarget at killed
  refine ⟨sh,mem,cs,share,branch,first_cut _ _ ?_ ?_⟩
  · rw [effort_eq]; omega
  · omega

#print axioms first_cut
#print axioms officer_partition
end Chess.Generator.Pawnset
