import Stalemate.Generation.Placement.PlacementRoot
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

def pk (q : Pos) (t : Sq) := isPawn q t ∨ t=q.royal white
def startsReq (q : Pos) (l : Labels) (cs : Option Bool) (u : Sq) :=
  u ∈ squares ∧ ¬rest q l cs u ∧
    ∃ t z, restingMan q l cs t z ∧ ¬MayIgnore (rest q l cs) (q.royal white) t z ∧ Nearby z t u
def startsMaybe (q : Pos) (l : Labels) (cs : Option Bool) (t : Sq) :=
  ∃ z, restingMan q l cs t z ∧ MayIgnore (rest q l cs) (q.royal white) t z
def startsCaps (q : Pos) (u : Sq) :=
  ¬pk q u ∧ ∃ t, isPawn q t ∧ u=ahead t ∧
    ¬(Endpoint.Screen (pk q) (q.royal white) t ∧ t.1≠(q.royal white).1)
def own (q : Pos) (u : Sq) :=
  startsCaps q u ∧ ∃ t, isPawn q t ∧ ¬Endpoint.Screen (pk q) (q.royal white) t ∧
    u.2=t.2+1 ∧ one t.1 u.1=true
def startsAll (q : Pos) (l : Labels) (cs : Option Bool) (u : Sq) :=
  (startsReq q l cs u ∧ ¬isPawn q u) ∨ own q u

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {i t u : Sq} {z : Kind}

instance decPk : DecidablePred (pk q) := fun _ => by unfold pk; infer_instance
instance decStartsReq : DecidablePred (startsReq q l cs) := fun u =>
  decidable_of_iff (u ∈ squares ∧ ¬rest q l cs u ∧
    ∃ t ∈ squares, ∃ z, restingMan q l cs t z ∧ ¬MayIgnore (rest q l cs) (q.royal white) t z ∧ Nearby z t u)
    (and_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,z,h⟩ => ⟨t,h.1.1.1,z,h⟩⟩))
instance decStartsMaybe : DecidablePred (startsMaybe q l cs) :=
  fun _ => by unfold startsMaybe; infer_instance
instance decStartsCaps : DecidablePred (startsCaps q) := fun u =>
  decidable_of_iff (¬pk q u ∧ ∃ t ∈ squares, isPawn q t ∧ u=ahead t ∧
    ¬(Endpoint.Screen (pk q) (q.royal white) t ∧ t.1≠(q.royal white).1))
    (and_congr Iff.rfl ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨t,h.1.1,h⟩⟩)
instance decOwn : DecidablePred (own q) := fun u =>
  decidable_of_iff (startsCaps q u ∧ ∃ t ∈ squares, isPawn q t ∧ ¬Endpoint.Screen (pk q) (q.royal white) t ∧
    u.2=t.2+1 ∧ one t.1 u.1=true)
    (and_congr Iff.rfl ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨t,h.1.1,h⟩⟩)
instance decStartsAll : DecidablePred (startsAll q l cs) :=
  fun _ => by unfold startsAll; infer_instance


theorem Real.pkPartial (v : Real q l cs allDrops) : Endpoint.Partial q (pk q) := by
  rintro u (p|rfl)
  · exact ⟨_,p.2⟩
  · exact ⟨_,v.mate.royals _⟩

theorem Real.restPartial (v : Real q l cs allDrops) : Endpoint.Partial q (rest q l cs) := by
  rintro u (rfl|⟨_,_,_,_,here⟩)
  · exact ⟨_,v.mate.royals _⟩
  · exact ⟨_,here⟩

theorem Real.startAt (v : Real q l cs allDrops) (a : restingMan q l cs t z) :
    t=refSquare cs (l t).origin ∧ t.2=0 ∧ z≠pawn := by
  obtain ⟨⟨_,x,hx,why⟩,base,nk,here⟩ := a
  have np := (officer_journey (v.ok.valid.path _ _ here) base).2.2.1
  have same : t=refSquare cs (l t).origin := by
    rcases why with king|⟨_,e⟩|⟨row,_⟩
    · rw [king,v.mate.royals] at here
      exact (nk (Prod.mk.inj (Option.some.inj here.symm)).2).elim
    · exact e
    · omega
  refine ⟨same,?_,np⟩
  apply (congrArg Prod.snd same).trans
  cases cs with
  | none => exact base
  | some sh =>
    simp only [refSquare]; split
    · rfl
    · split
      · rfl
      · exact base

theorem Real.startFree (v : Real q l cs allDrops) :
    (∀ t, ¬(rest q l cs t ∧ isPawn q t)) ∧
    ¬startsMaybe q l cs (q.royal white) := by
  constructor
  · rintro t ⟨(rfl|⟨z,a⟩),p⟩
    · have here := p.2; rw [v.mate.royals] at here; contradiction
    · have here := a.2.2.2
      rw [p.2] at here
      exact (v.startAt a).2.2 (Prod.mk.inj (Option.some.inj here.symm)).2
  · rintro ⟨_,⟨_,_,nk,here⟩,_⟩
    rw [v.mate.royals] at here
    exact nk (Prod.mk.inj (Option.some.inj here.symm)).2

theorem Real.caps (v : Real q l cs allDrops) (c : startsCaps q u) :
    u ∈ squares ∧ 2≤u.2 ∧ ¬before q l cs u ∧ (Friendly q u ∨ Enemy q u) := by
  obtain ⟨free,t,⟨ht,here⟩,rfl,no⟩ := c
  have rank := v.mate.pawns t ht here
  have low : 2 ≤ (ahead t).2 := by simp [ahead]; omega
  refine ⟨(mem_squares _).mpr ⟨((mem_squares _).mp ht).1,by simp [ahead]; omega⟩,low,?_,?_⟩
  · rintro ((king|⟨_,a⟩)|p)
    · exact free (.inr king)
    · have row := (v.startAt a).2.1; omega
    · exact free (.inl p)
  · by_cases friend : Friendly q (ahead t)
    · exact .inl friend
    right; apply v.mate.blocker ht here friend
    rintro ⟨a,pin,diff⟩
    exact no ⟨v.mate.screen v.pkPartial ht pin,diff⟩

theorem Real.req (v : Real q l cs allDrops) (r : startsAll q l cs u) :
    u ∈ squares ∧ Friendly q u ∧ ¬before q l cs u := by
  rcases r with ⟨⟨hu,free,t,z,old,no,reach⟩,np⟩|⟨c,t,⟨ht,here⟩,no,rank,file⟩
  · have forced := v.mate.neighbor v.restPartial old.1.1 hu old.2.2.2
      (v.startAt old).2.2 old.2.2.1 no reach
    exact ⟨hu,forced,not_or.mpr ⟨free,np⟩⟩
  · obtain ⟨hu,_,free,occupied⟩ := v.caps c
    refine ⟨hu,occupied.resolve_right ?_,free⟩
    intro enemy
    obtain ⟨a,pin,_⟩ := v.mate.capture_pin ht hu here rank file enemy
    exact no (v.mate.screen v.pkPartial ht pin)

def rootState (q : Pos) (l : Labels) (cs : Option Bool) (n : Node q) (req caps : Mask) [DecidablePred req] [DecidablePred caps] : State :=
  ⟨n.view.occ,req,startsMaybe q l cs,caps,n.active,n.lost,n.spare,n.offers,
    (fun i => if i ∈ n.active then -1 else field q l i),
    inferInstance,inferInstance,inferInstance,inferInstance⟩

theorem startMatches (v : Real q l cs allDrops) (b : Prepared q l cs n)
    (req caps : Mask) [DecidablePred req] [DecidablePred caps]
    (includeReq : ∀ u, startsAll q l cs u → ¬n.view.occ u → req u)
    (validReq : ∀ u, req u → u ∈ squares ∧ Friendly q u ∧ ¬n.view.occ u)
    (validCap : ∀ u, caps u → startsCaps q u ∧ ¬n.view.occ u) :
    Matches l cs (rootState q l cs n req caps) n := by
  refine ⟨b.faith,rfl,rfl,rfl,rfl,rfl,stageOfficers b,validReq,?_,v.startFree.2,
    fun i out => if_neg out,?_⟩
  · intro u h; obtain ⟨a,free⟩ := validCap u h
    obtain ⟨_,lo,_,occ⟩ := v.caps a
    exact ⟨lo,free,occ⟩
  · intro t ht z here row nk occ
    have old : restingMan q l cs t z :=
      ⟨(b.changed t occ).resolve_right (fun a => by have := a.2; omega),row,nk,here⟩
    by_cases pin : MayIgnore (rest q l cs) (q.royal white) t z
    · exact .inl ⟨z,old,pin⟩
    right; intro u hu step
    by_cases present : n.view.occ u
    · exact .inl present
    have free : ¬before q l cs u := fun a => present ((stageOcc b v u).mpr (.inl a))
    exact .inr (includeReq u (.inl ⟨⟨hu,(not_or.mp free).1,t,z,old,pin,step⟩,(not_or.mp free).2⟩) present)

#print axioms startMatches
end
end Chess.Generator.Cpp
