import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.EndOfficers

namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

def State.losses (s : State) : Int := s.h + s.a
def top (s : State) (t : Sq) := pawnOn s t ∧ ¬s.occ (ahead t)
def pot (s : State) (k t : Sq) := pawnOn s t ∧ Endpoint.Screen s.occ k t
def choice (s : State) (k t : Sq) := top s t ∧ pot s k t ∧ t.1≠k.1
section
variable (s : State) (k t : Sq)
instance dTop : Decidable (top s t) := by unfold top; infer_instance
instance dPot : Decidable (pot s k t) := by unfold pot; infer_instance
instance dChoice : Decidable (choice s k t) := by unfold choice; infer_instance
end


def alternatives (s : State) (k : Sq) :=
  Endpos.subsets (squares.filter fun t => decide (choice s k t))
def block (s : State) (sub : List Sq) (u : Sq) :=
  ∃ t, top s t ∧ t ∉ sub ∧ u=ahead t
def mustBlock (s : State) (k u : Sq) :=
  ∃ t, top s t ∧ ¬choice s k t ∧ u=ahead t
def threats (s : State) (p : Mask) (t : Sq) :=
  pawnOn s t ∧ ∃ u, p u ∧ u.2=t.2+1 ∧ one t.1 u.1 = true
def requested (s : State) (sub : List Sq) (t : Sq) :=
  ask s t ∨ t ∈ sub ∨ threats s (block s sub) t

section
variable (s : State) (k t : Sq) (sub : List Sq)
instance dBlock : DecidablePred (block s sub) := fun u =>
  decidable_of_iff (∃ t ∈ (endsFor s), top s t ∧ t ∉ sub ∧ u=ahead t)
    (onList _ _ (fun _ h => pawn_end h.1.1))
instance dMust : DecidablePred (mustBlock s k) := fun u =>
  decidable_of_iff (∃ t ∈ (endsFor s), top s t ∧ ¬choice s k t ∧ u=ahead t)
    (onList _ _ (fun _ h => pawn_end h.1.1))
def dThreats (p : Mask) [DecidablePred p] (hp : ∀ u, p u → u ∈ (frontsFor s)) :
    Decidable (threats s p t) :=
  decidable_of_iff (pawnOn s t ∧ ∃ u ∈ (frontsFor s), p u ∧ u.2=t.2+1 ∧ one t.1 u.1=true)
    (and_congr Iff.rfl (onList _ _ (fun u h => hp u h.1)))
instance dThreatsBlock : Decidable (threats s (block s sub) t) :=
  dThreats s t _ (by rintro _ ⟨u,h,_,rfl⟩; exact List.mem_map.mpr ⟨u,pawn_end h.1,rfl⟩)
instance dThreatsMust : Decidable (threats s (mustBlock s k) t) :=
  dThreats s t _ (by rintro _ ⟨u,h,_,rfl⟩; exact List.mem_map.mpr ⟨u,pawn_end h.1,rfl⟩)
instance dReq : DecidablePred (requested s sub) :=
  fun _ => by unfold requested; infer_instance

end


structure EndposCall (s : State) (k : Sq) (sub : List Sq) : Prop where
  lost : s.losses < 9
  bound : s.losses + cap s.caps + s.d - s.w ≤ 9
  officers : EndOfficers s k
  attack : ∀ t, threats s (mustBlock s k) t → pot s k t
  time : cap (mustBlock s k) + s.d + max 0 (s.losses-s.w) ≤ 9
  mid : cap (mustBlock s k) + s.d + surcharge (mustBlock s k) ≤ 9
  pick : sub ∈ alternatives s k
  danger : ∀ t, threats s (block s sub) t → pot s k t

def ValidCaps (q : Pos) (p : Mask) :=
  ∀ t, p t → t ∈ squares ∧ 2 ≤ t.2 ∧ Enemy q t

structure Supported (q : Pos) (s : State) (sub : List Sq) : Prop where
  enemies : ValidCaps q (block s sub)
  pins : ∀ t, requested s sub t → ∃ a, AbsolutePin q t a

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {s : State} {k i t : Sq} {z : Kind}

theorem ValidCaps.price {p : Mask} [DecidablePred p] (a : ValidCaps q p) :
    cap p ≤ count (blockers (q:=q) 5) ∧ surcharge p ≤ surcharge (Enemy q) := by
  constructor
  · apply count_mono; rintro u _ ⟨atU,hi⟩
    obtain ⟨_,lo,occ⟩ := a u atU
    exact ⟨occ,by simp [middle,zone,lo,show u.2≤5 by arith]⟩
  · apply count_mono; rintro u _ ⟨atU,c⟩; exact ⟨(a u atU).2.2,c⟩

theorem Ready.defend (r : Ready q l cs s) (v : Real q l cs allDrops)
    {p : Mask} (b : ValidCaps q p) (hit : threats s p t) :
    pot s (q.royal white) t ∧ ∃ a, AbsolutePin q t a := by
  obtain ⟨piece,u,member,rank,file⟩ := hit
  obtain ⟨inside,_,enemy⟩ := b _ member
  obtain ⟨ht,here⟩ := r.pawnAt v piece
  obtain ⟨a,pin,_⟩ := v.mate.capture_pin ht inside here rank file enemy
  obtain ⟨_,f⟩ := r.witness
  exact ⟨⟨piece,v.mate.screen f.partialOcc ht pin⟩,a,pin⟩

theorem Ready.subset (r : Ready q l cs s) (v : Real q l cs allDrops) :
    ∃ sub ∈ alternatives s (q.royal white), Supported q s sub ∧
      ValidCaps q (mustBlock s (q.royal white)) := by
  let k := q.royal white
  let opts := squares.filter fun t => decide (choice s k t)
  let take := fun t => decide (q.board (ahead t)=none)
  let sub := opts.filter take
  obtain ⟨_,f⟩ := r.witness
  have blocks : ValidCaps q (block s sub) := by
    rintro _ ⟨a,⟨p,no⟩,skip,rfl⟩
    obtain ⟨ha,piece⟩ := r.pawnAt v p
    have range := v.mate.pawns a ha piece
    have on : ahead a ∈ squares :=
      (mem_squares _).mpr ⟨((mem_squares _).mp ha).1,by simp [ahead]; arith⟩
    refine ⟨on,by simp [ahead]; arith,?_⟩
    cases b : q.board (ahead a) with
    | none =>
      obtain ⟨x,pin,diff⟩ := v.mate.push_pin ha piece b
      have screen := v.mate.screen f.partialOcc ha pin
      have opt : choice s k a := ⟨⟨p,no⟩,⟨p,screen⟩,diff⟩
      exact (skip (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨ha,decide_eq_true opt⟩,decide_eq_true b⟩)).elim
    | some m =>
      obtain ⟨c,z⟩ := m
      cases c
      · exact ⟨z,b⟩
      · exact (no (r.all _ on ⟨z,b⟩)).elim
  refine ⟨sub,Endpos.among take opts,⟨blocks,?_⟩,?_⟩
  · rintro a (off|chose|hit)
    · exact (r.officers v).2 _ off
    · obtain ⟨mem,empty⟩ := List.mem_filter.mp chose
      obtain ⟨ha,chosen⟩ := List.mem_filter.mp mem
      have opt : choice s k a := of_decide_eq_true chosen
      obtain ⟨x,pin,_⟩ := v.mate.push_pin ha (r.pawnAt v opt.1.1).2 (of_decide_eq_true empty)
      exact ⟨x,pin⟩
    · exact (r.defend v blocks hit).2
  · rintro u ⟨a,openA,notOpt,rfl⟩
    refine blocks _ ⟨a,openA,?_,rfl⟩
    intro inside
    exact notOpt (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp inside).1).2)

theorem Ready.budget (r : Ready q l cs s) (v : Real q l cs allDrops) :
    s.losses < 9 ∧ s.losses + cap s.caps + s.d - s.w ≤ 9 ∧
    ∀ p, ∀ [DecidablePred p], ValidCaps q p →
      cap p + s.d + max 0 (s.losses-s.w) ≤ 9 ∧
      (allDrops : Int) + cap p + surcharge p ≤ 9 := by
  obtain ⟨_,f⟩ := r.witness
  obtain ⟨lo,comb,cheap,_⟩ := f.funds v
  have saved := f.reserve.1
  have zero : count (relieved q s) ≤ 0 := by
    have z : total (fun _ => 0)=0 := by decide +kernel
    rw [←z]; apply mono_total
    intro t ht
    have a : ¬relieved q s t := by
      intro x; exact (f.possible t x.1.1).2.1 (r.all _ ht x.2)
    simp [flag,a]
  have finish : s.m=0 := by
    rcases r.done with e|e <;> simp [State.m,State.a,e] <;> arith
  unfold State.losses
  refine ⟨by arith,by arith,?_⟩
  intro p dp b
  obtain ⟨first,second⟩ := b.price
  have totalPrice := v.price
  arith

theorem Ready.endpos (r : Ready q l cs s) (v : Real q l cs allDrops)
    (d : s.d ≤ allDrops) :
    ∃ sub, EndposCall s (q.royal white) sub ∧ Supported q s sub := by
  obtain ⟨sub,sel,supp,valid⟩ := r.subset v
  obtain ⟨lo,comb,funds⟩ := r.budget v
  obtain ⟨base,extra⟩ := funds _ valid
  exact ⟨sub,⟨lo,comb,(r.officers v).1,fun _ h => (r.defend v valid h).1,
    base,by arith,sel,fun _ h => (r.defend v supp.enemies h).1⟩,supp⟩

#print axioms Ready.endpos
end
end Chess.Generator.Cpp
