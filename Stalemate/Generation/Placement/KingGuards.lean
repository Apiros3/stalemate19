import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.PlacementPromo
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

def preState (q : Pos) (l : Labels) (cs : Option Bool) (n : Node q) : State :=
  {rootState q l cs n (startsAll q l cs) (startsCaps q) with
    occ := before q l cs
    occDec := inferInstance
    w := n.spare + extraMove q l}
def firstRank (p : Mask) [DecidablePred p] := count (fun u => p u ∧ u.2=0)
def lowOwn (q : Pos) := count (fun u => own q u ∧ u.2<6)

structure KingCuts (q : Pos) (l : Labels) (cs : Option Bool) (s : State) (total : Nat) : Prop where
  home : firstRank (startsReq q l cs) ≤ min 7 (s.w : Int)
  clear : ∀ t, ¬(rest q l cs t ∧ isPawn q t)
  own : lowOwn q ≤ s.w
  base : (s.h:Int) + s.d + cap s.caps - s.w ≤ 9
  coarse : (total:Int) + cap s.caps + surcharge s.caps ≤ 9 + 2*s.w
  losses : s.h + s.a - s.m < 9
  r : s.r ≤ s.m+1
  saved : s.h + s.a + s.d + cap s.caps - s.w - s.save ≤ 9

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {s : State} {i t u : Sq} {z : Kind}

theorem Real.first (v : Real q l cs allDrops) :
    firstRank (startsReq q l cs) ≤ 7 := by
  by_cases any : ∃ t ∈ squares, ∃ z, restingMan q l cs t z
  · obtain ⟨t,_,z,atT⟩ := any
    have sub : firstRank (startsReq q l cs) ≤ count (fun u => u.2=0 ∧ u≠t) := by
      apply count_mono; rintro u _ ⟨r,row⟩
      exact ⟨row,fun same => r.2.1 (same.symm ▸ (show rest q l cs t from .inr ⟨z,atT⟩))⟩
    have row := (v.startAt atT).2.1
    have eq : count (fun u => u.2=0 ∧ u≠t) = count (fun u => u.2=0) -
        flag (t.2=0) + flag (t.2=0 ∧ t≠t) :=
      replace_sum (f:=fun u : Sq => flag (u.2=0)) (g:=fun u : Sq => flag (u.2=0 ∧ u≠t))
        squares_once atT.1.1 (by intro u ne; simp [ne])
    have eight : count (fun u => u.2=0) = 8 := by
      have eq : count (fun u => u.2=0) = total (fun u => if u.2=0 then 1 else 0) := by
        rfl
      rw [eq]; decide +kernel
    simp [eight,row,flag] at eq
    rw [eq] at sub; exact sub
  · have zero : total (fun _ => 0)=0 := by decide +kernel
    have small : firstRank (startsReq q l cs) ≤ total (fun _ => 0) := by
      unfold firstRank count; apply mono_total; intro t _
      have no : ¬startsReq q l cs t := by
        rintro ⟨_,_,u,x,a,_⟩; exact any ⟨u,a.1.1,x,a⟩
      simp [flag,no]
    arith

theorem Real.low (v : Real q l cs allDrops) (a : startsReq q l cs t) : t.2<7 := by
  obtain ⟨_,_,u,x,atU,_,step⟩ := a
  have row := (v.startAt atU).2.1
  rcases step with ⟨hit,rfl|near⟩
  · simp only [attacks,Bool.and_eq_true,Bool.or_eq_true,one,two,decide_eq_true_eq] at hit
    arith
  · unfold Near at near; arith

def reachable (n : Node q) (l : Labels) (t : Sq) :=
  unseen n.view t ∨ lowPromotion q l t

instance decReachable : DecidablePred (reachable n l) := fun _ => by unfold reachable; infer_instance


theorem available (b : Prepared q l cs n) (v : Real q l cs allDrops) (_ht : t ∈ squares)
    (there : Friendly q t) (free : ¬before q l cs t) (lo : t.2<7) : reachable n l t := by
  by_cases filled : n.view.occ t
  · exact .inr ⟨((stageOcc b v t).mp filled).resolve_left free,lo⟩
  · exact .inl ⟨there,filled⟩

theorem availableCount (b : Prepared q l cs n) (v : Real q l cs allDrops) :
    count (reachable n l) ≤ count (unseen n.view) + extraMove q l ∧
    count (unseen n.view) ≤ min (n.active.length:Int) (n.spare:Int) := by
  have a : count (reachable n l) ≤ count (unseen n.view) + count (lowPromotion q l) :=
    count_union (fun _ _ e => e)
  have c := v.lowCount
  have ac := b.faith.unseen_bound v.ok.valid
  have sp := b.faith.spare_bound v.ok v.share officerDistance_admissible
  arith

theorem early (b : Prepared q l cs n) (v : Real q l cs allDrops) :
    firstRank (startsReq q l cs) ≤ min 7 ((n.spare:Int) + extraMove q l) ∧
    lowOwn q ≤ (n.spare:Int) + extraMove q l := by
  have first : firstRank (startsReq q l cs) ≤ count (reachable n l) := by
    apply count_mono
    rintro t _ ⟨req,row⟩
    have no : ¬isPawn q t := fun p => by have := v.mate.pawns t p.1 p.2; arith
    obtain ⟨ht,there,free⟩ := v.req (.inl ⟨req,no⟩)
    exact available b v ht there free (by arith)
  have second : lowOwn q ≤ count (reachable n l) := by
    apply count_mono
    rintro t _ ⟨req,lo⟩
    obtain ⟨ht,there,free⟩ := v.req (.inr req)
    exact available b v ht there free (by arith)
  have bounds := availableCount b v
  have seven := v.first
  arith

theorem startCredit (b : Prepared q l cs n) (v : Real q l cs allDrops) :
    let a := preState q l cs n
    count (relieved q a) ≤ count (reachable n l) ∧
    count (relieved q a) ≤ a.save := by
  intro a
  have subset (t : Sq) (ht : t ∈ squares) (x : relieved q a t) : reachable n l t := by
    have lo := x.1.2
    exact available b v ht x.2 (v.caps x.1.1).2.2.1 (by arith)
  have capLim : count (relieved q a) ≤ cap a.caps := count_mono (fun _ _ h => h.1)
  have both : count (relieved q a) + a.r ≤ a.sh + count (reachable n l) := by
    unfold State.r State.sh count; rw [add_total,add_total]; apply mono_total
    intro t ht
    by_cases x : relieved q a t
    · simp [flag,x,subset _ ht x,x.1.1]; arith
    · by_cases req : a.req t
      · by_cases blocked : a.caps t
        · simp [flag,x,req,blocked]; split <;> decide
        · have low : t.2<7 := by
            rcases (show startsAll q l cs t from req) with g|g
            · exact v.low g.1
            · exact (blocked g.1).elim
          obtain ⟨_,there,free⟩ := v.req req
          simp [flag,x,req,blocked,available b v ht there free low]
      · simp [flag,x,req]; split <;> decide
  have bounds := availableCount b v
  have time : (a.w:Int) = n.spare + (extraMove q l:Int) := Int.natCast_add ..
  exact ⟨count_mono subset,by unfold State.save; arith⟩

theorem initialReserve (v : Real q l cs allDrops) :
    let a := preState q l cs n
    cap a.caps ≤ count (relieved q a) + count (blockers (q:=q) 5) ∧
    surcharge a.caps ≤ count (relieved q a) + surcharge (Enemy q) := by
  intro a
  constructor
  · apply count_union; rintro t _ ⟨atT,hi⟩
    obtain ⟨_,lo,_,own|foe⟩ := v.caps atT
    · exact .inl ⟨⟨atT,hi⟩,own⟩
    · exact .inr ⟨foe,by simp [middle,zone,lo,show t.2≤5 by arith]⟩
  · apply count_union; rintro t _ ⟨atT,c⟩
    rcases (v.caps atT).2.2.2 with own|foe
    · have range := c.1; exact .inl ⟨⟨atT,by arith⟩,own⟩
    · exact .inr ⟨foe,c⟩

theorem earlyCuts (b : Prepared q l cs n) (v : Real q l cs allDrops) (f : Matches l cs s n)
    (required : (preState q l cs n).r ≤ (preState q l cs n).m + 1) :
    KingCuts q l cs (preState q l cs n) allDrops := by
  let a := preState q l cs n
  have time : (a.w:Int) = n.spare + (extraMove q l:Int) := Int.natCast_add ..
  have dom : s.m ≤ a.m := by
    change s.m ≤ min (n.active.length:Int) (a.w:Int)
    simp only [State.m,State.a,f.act,f.money]; arith
  have lim := availableCount b v
  obtain ⟨h,o⟩ := early b v
  obtain ⟨r,x⟩ := startCredit b v
  obtain ⟨y,z⟩ := initialReserve (n:=n) v
  have exactPrice := v.price
  obtain ⟨losses,base,_,_⟩ := f.funds v
  have mov : a.a = s.a := by simp [a,preState,rootState,State.a,f.act]
  have lost : a.h = s.h := f.miss.symm
  have gift : a.d = s.d := f.gifts.symm
  change KingCuts q l cs a allDrops
  rw [f.money] at base
  change cap a.caps ≤ count (relieved q a) + _ at y
  change surcharge a.caps ≤ count (relieved q a) + _ at z
  change count (relieved q a) ≤ _ at r
  change count (relieved q a) ≤ a.save at x
  exact ⟨by arith,v.startFree.1,by arith,by unfold State.a at *; rw [f.act] at base; arith,
    by arith,by arith,required,by arith⟩

#print axioms earlyCuts
end
end Chess.Generator.Cpp
