import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.PlacementWhite
namespace Chess.Generator.Pawnset
open Kind Ledger PawnPath Keys Reconstruct Endpoint
variable {p q : Pos} {l : Labels} {ms : List Move}
theorem pickBatch {cs : Option Bool} (shared : Shared cs q l) (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ 18) (run : play p ms=some q)
    (turn : q.turn=Chess.white) (st : stale q=true) :
    ∃ sh ∈ batches, sh.2 = account (field q l) pawnPart ∧
      drops sh.1 (signature q l) = drops true (signature q l) ∧
      (project q l,cs,q.royal Chess.white) ∈ kings sh := by
  have h := terminal first run turn st
  have caps := normalized tr first len turn (by decide)
  have g := caps.valid
  have upper := caps.limit .labor
  have gone := caps.limit .losses
  simp only [initial,budget,saving] at upper gone
  have spent := spend_le g shared
  have counts := loss_eq q l
  have kills := loss_exact g
  unfold lossTarget at kills
  have travelCap : account (field q l) (effort cs) ≤ 9 := by rw [effort_eq]; arith
  have lossCap : account (field q l) (fun _ => loss) pawns ≤ 9 := by rw [plus] at counts; arith
  have final := priced tr first g h (by arith)
  have priceCap : drops true (signature q l) ≤ 9 := by unfold finalCost at final; arith
  let part := account (field q l) pawnPart
  have pc : part ≤ 9 := Nat.le_trans (part_le _ cs) travelCap
  have choose : ∃ allowF, (allowF,part) ∈ batches ∧
      drops allowF (signature q l) = drops true (signature q l) ∧
      drops allowF (signature q l) ≤ 9 ∧
      (allowF=true → drops false (signature q l)≠drops allowF (signature q l)) := by
    by_cases eq : drops false (signature q l)=drops true (signature q l)
    · exact ⟨false,List.mem_append_left _ (List.mem_map.mpr ⟨part,List.mem_range.mpr (by arith),rfl⟩),
       eq,by rw [eq]; exact priceCap,by simp⟩
    · have positive : part≠0 := by
        intro zero
        exact eq ((zero_part g zero false).trans (zero_part g zero true).symm)
      exact ⟨true,List.mem_append_right _ (List.mem_map.mpr
        ⟨part-1,List.mem_range.mpr (by arith),by simp [Nat.sub_add_cancel (by arith : 1 ≤ part)]⟩),
        rfl,priceCap,fun _ => eq⟩
  obtain ⟨allowF,shardMem,eq,priceOk,ne⟩ := choose
  have unique : (sitting (field q l) pawns).Nodup := by
    have nd := sitting_once q l
    rw [sitting,order,List.filter_append,List.map_append] at nd
    exact (List.pairwise_append.mp nd).1
  have input : project q l ∈ calls allowF pawns {rem:=part} := by
    exact carries g (fun _ h => h) (partitions _).symm pc (by simp)
      (by simp [payments]; arith) (by simp [lossCap]) (by simp [payments]; intro eq; have := ne eq; arith)
      unique (by simp)
  have option : cs ∈ modes := by rcases cs with _|(_|_) <;> decide
  exact ⟨_,shardMem,rfl,eq,List.mem_flatMap.mpr ⟨_,input,List.mem_flatMap.mpr
    ⟨_,option,List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨h.bounds white,decide_eq_true ⟨no_overlap g h,king_budget g h travelCap⟩⟩,rfl⟩⟩⟩⟩

end Chess.Generator.Pawnset

namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

variable {p q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {s r : State} {ms : List Move} {sub : List Sq}

theorem Pieces.cost {k : Sq} (run : Pieces cs k allDrops s r) : r.d=s.d := by
  induction run with
  | stop => rfl
  | lost _ _ _ _ _ ih => exact ih
  | place _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- The actual branch through enumeration, ending at the call of plans.
The outer budget is nine for both lengths. The later subtraction is
specified by 'corrected' below. -/
structure ThroughPlans (q : Pos) (l : Labels) (cs : Option Bool) (s : State) (sub : List Sq) : Prop where
  share : Shared cs q l
  actual : Real q l cs (drops true (signature q l))
  fields : s.output = field q l
  ready : Ready q l cs s
  white : s.w + Keys.spend (signature q l) cs = 9
  gifts : s.d = account (field q l) dd pawns
  input : ∃ sh ∈ batches, sh.2 = account (field q l) pawnPart ∧
      drops sh.1 (signature q l) = drops true (signature q l) ∧
      (Pawnset.project q l,cs,q.royal Chess.white) ∈ Pawnset.kings sh
  descent : ∃ n : Node q, Prepared q l cs n ∧
      n.active = Pawnset.activeOfficers cs (field q l) ∧
      n.lost = account (field q l) missingPay pawns ∧
      (preState q l cs n).w =
        9 - account (field q l) pawnPart - trip officerDistance cs (q.royal Chess.white) (4,0) king ∧
      ∃ a, KingEntry q l cs (preState q l cs n) (drops true (signature q l)) a ∧
      Pieces cs (q.royal Chess.white) (drops true (signature q l)) a s
  reached : EndposCall s (q.royal Chess.white) sub
  enemies : ValidCaps q (block s sub)
  pins : ∀ t, requested s sub t → ∃ a, AbsolutePin q t a

theorem throughPlansTagged (pl : Chess.Cpp.Plans cs p birth ms q l)
    (first : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ 18) (run : play p ms=some q)
    (turn : q.turn=Chess.white) (st : stale q=true) : ∃ s sub, ThroughPlans q l cs s sub := by
  have tr := pl.trace
  have share := initialShare pl first
  have actual : Real q l cs (drops true (signature q l)) :=
    ⟨widen (normalized tr first len turn (by decide)) (by arith) (by arith),
      terminal first run turn st,share,coarse tr first (normalized tr first len turn (by decide)).valid limit⟩
  have batch := Pawnset.pickBatch share tr first len limit run turn st
  obtain ⟨n,b⟩ := stage (seed_faithful actual.ok actual.mate share officerDistance_admissible) actual
  obtain ⟨a,f,entry⟩ := makeEntry b actual
  obtain ⟨s,path,last⟩ := f.descent actual
  obtain ⟨sub,passed,support⟩ := last.endpos actual (last.drops_le actual.ok.valid)
  obtain ⟨lost,ddEq,_⟩ := chargesAtRoot b actual
  exact ⟨s,sub,share,actual,last.exactFields,last,last.white actual,path.cost.trans (f.gifts.trans ddEq),
    batch,⟨n,b,activeBits actual b,lost,remainingTime actual b,a,entry,path⟩,passed,support.enemies,support.pins⟩

theorem throughPlans (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ 18) (run : play p ms=some q)
    (turn : q.turn=Chess.white) (st : stale q=true) : ∃ cs s sub, ThroughPlans q l cs s sub := by
  obtain ⟨cs,pl⟩ := Chess.Cpp.plans_of_trace tr
  exact ⟨cs,throughPlansTagged pl first len limit run turn st⟩

/-- The signed budget decrement is exactly one for a 17-ply
run and zero for an 18-ply run. The result leaves enough to pay any
subsequent used-cost bounded by the actual White move excess. -/
theorem ThroughPlans.corrected (a : ThroughPlans q l cs s sub)
    (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (turn : q.turn=Chess.white) {N : Nat} (length : ms.length ≤ N)
    (cut : N=17 ∨ N=18) :
    Keys.spend (signature q l) cs ≤ ms.length/2 ∧
    (s.w:Int) - (18-(N:Int)) + Keys.spend (signature q l) cs = (N/2:Nat) ∧
    (s.w:Int) - (18-(N:Int)) ≥ (ms.length/2:Nat) - (Keys.spend (signature q l) cs:Int) := by
  have bounds := normalized tr first len turn (by decide)
  have live := Keys.spend_le bounds.valid a.share
  have labor := bounds.limit .labor
  simp only [initial,budget,saving] at labor
  have money := a.white
  arith

#print axioms throughPlansTagged
#print axioms throughPlans
#print axioms ThroughPlans.corrected
end
end Chess.Generator.Cpp
