import Stalemate.Constructive.Lists
import Stalemate.Generation.Branch.BranchState

/-! The destination alternatives and the
forced-square policy. Branches with no faithful continuation are irrelevant
to this one-sided coverage theorem. -/
namespace Chess.Branch
open Ledger Endpoint Kind PawnPath
noncomputable section

variable {q : Pos} {l : Labels} {roof W B : Nat} {cs : Option Bool}
  {d : Table} {n : Node q} {s i : Sq} {z : Kind}

def bitOrder : List Sq := files.flatMap fun y => files.map fun x => (x,y)
def pick (m : Placement q) := bitOrder.find? (fun t => decide (m.Required t))

theorem pick_some {m : Placement q} (eq : pick m = some s) : m.Required s :=
  of_decide_eq_true (List.find?_some (p:=fun t => decide (m.Required t)) (l:=bitOrder) eq)

theorem pick_none {m : Placement q} (eq : pick m = none) (t : Sq) : ¬m.Required t := by
  intro req
  have inside := (mem_squares _).mp req.2.1
  have mem : t ∈ bitOrder := List.mem_flatMap.mpr
    ⟨t.2,List.mem_range.mpr inside.2,List.mem_map.mpr ⟨t.1,List.mem_range.mpr inside.1,rfl⟩⟩
  exact List.find?_eq_none.mp eq t mem (decide_eq_true req)

/-- The ordinary officer, promotion, and unpromoted pawn branches.
The promotion tag is represented by suppressing that man in add.shown. -/
def OptionOK (cs : Option Bool) (d : Table) (i s : Sq) (z : Kind) : Prop :=
  (i.2=0 ∧ z=baseKind i.1 ∧ s≠refSquare cs i ∧
    trip d cs s i z = d z (refSquare cs i) s ∧ sacrifices s i z = 0) ∨
  (i.2=1 ∧ z≠pawn ∧ trip d cs s i z = 5 + (if s.2<7 then 1 else 0) ∧
    sacrifices s i z = 0) ∨
  (i.2=1 ∧ z=pawn ∧ 2 ≤ s.2 ∧ s.2 ≤ 6 ∧ dx i.1 s.1 ≤ s.2-1 ∧
    trip d cs s i z = minMoves i.1 s.1 s.2 ∧
    sacrifices s i z = dx i.1 s.1 - (if s.2=6 then 1 else 0))

theorem Faithful.legal_choice (f : Faithful n l cs d W) (g : Valid roof q.board l)
    (hs : s ∈ squares) (here : q.board s=some (white,z)) (free : ¬n.view.occ s) :
    OptionOK cs d (l s).origin s z := by
  have hi := (f.waiting s hs ⟨z,here⟩).mpr free
  have noKing := (f.ids _ hi).2.2
  have away : ¬resting cs s (l s).origin z := fun h => free (f.rest _ hs _ here h)
  have path := g.path _ _ here
  rcases (white_base path).2 with base|row
  · obtain ⟨_,same,np,_⟩ := officer_journey path base
    have zero : refCost cs (l s).origin=0 := by cases cs <;> simp [refCost,noKing]
    exact .inl ⟨base,same,fun eq => away (.inl ⟨base,eq⟩),by simp [trip,base,zero],
      by simp [sacrifices,np]⟩
  right
  by_cases pawnHere : z=pawn
  · subst z
    obtain ⟨_,_,lo,hi',dev,_⟩ := journey_pawn_travel path
    have advance : 2 ≤ s.2 := by
      by_cases a : s.2=1
      · have eq : s=(l s).origin := by apply Prod.ext <;> unfold dx at dev <;> omega
        exact (away (.inr ⟨row,rfl,eq⟩)).elim
      omega
    have cap : s.2 - 5 = (if s.2=6 then 1 else 0) := by split <;> omega
    exact .inr ⟨row,rfl,advance,hi',dev,by simp [trip,row],by simp [sacrifices,minOffers,cap]⟩
  · exact .inl ⟨row,pawnHere,by simp [trip,row,pawnHere],by simp [sacrifices,pawnHere]⟩

def Finished (n : Node q) : Prop := n.active=[] ∨ n.spare=0

def Complete (n : Node q) (l : Labels) : Prop :=
  (∀ s ∈ squares, Friendly q s → n.view.occ s) ∧
  (∀ i ∈ n.active, ¬Pending q l i) ∧
  (∀ s, ¬n.view.Required s) ∧ (∀ s, n.view.Front s → Enemy q s)

theorem positive {p : Sq → Prop} [DecidablePred p] (hs : s ∈ squares) (hp : p s) : 1 ≤ count p := by
  have zero : total (fun _ => 0) = 0 := by decide +kernel
  have over := excess (f:=fun _ => 0) (g:=fun t => flag (p t))
    (by intro _ _; dsimp only [flag]; split <;> decide) hs 1 (by simp [flag,hp])
  rw [zero] at over
  exact over

theorem Faithful.complete (f : Faithful n l cs d W) (h : Terminal q)
    (b : Bounds roof q.board l W B) (sh : Shared cs q l) (ad : Admissible d)
    (finish : Finished n) : Complete n l := by
  have all : ∀ s ∈ squares, Friendly q s → n.view.occ s := by
    intro s hs own
    apply Decidable.byContradiction; intro free
    have ge := positive (p:=unseen n.view) hs ⟨own,free⟩
    rcases finish with done|zero
    · have lim := f.unseen_bound b.valid
      rw [done] at lim
      change count (unseen n.view) ≤ 0 at lim
      omega
    · have lim := f.spare_bound b sh ad
      omega
  refine ⟨all,?_,?_,?_⟩
  · rintro i hi ⟨t,ht,own,rfl⟩
    exact (f.waiting t ht own).mp hi (all t ht own)
  · intro t req
    have atT := n.view.compulsory h req
    exact atT.1 (all _ req.2.1 atT.2)
  · intro t front
    obtain ⟨ht,occ⟩ := n.view.occupied h front
    exact occ.resolve_left (fun own => front.1 (all t ht own))

def Targets (n : Node q) (i s : Sq) :=
  pick n.view = some s ∨ (pick n.view = none ∧ n.active.head? = some i)

/-- A legal search choice following a specified terminal. No earlier
undecided square is used in the branching condition. -/
inductive Child (cs : Option Bool) (d : Table) (n : Node q) : Node q → Prop
  | absent (i : Sq) (openNode : ¬Finished n)
      (no : pick n.view = none) (first : n.active.head? = some i) :
      Child cs d n (n.drop i)
  | place {s : Sq} {z : Kind} (i : Sq) (openNode : ¬Finished n)
      (active : i ∈ n.active) (choice : Targets n i s)
      (hs : s ∈ squares) (free : ¬n.view.occ s)
      (here : q.board s=some (white,z)) (legal : OptionOK cs d i s z)
      (cost : trip d cs s i z ≤ n.spare) :
      Child cs d n (n.put cs d i hs here)

theorem Faithful.next (f : Faithful n l cs d W) (h : Terminal q)
    (b : Bounds roof q.board l W B) (sh : Shared cs q l) (ad : Admissible d)
    (expand : ¬Finished n) :
    ∃ u, Child cs d n u ∧ Faithful u l cs d W ∧ u.active.length < n.active.length := by
  have put : ∀ t ∈ squares, Friendly q t → ¬n.view.occ t → Targets n (l t).origin t →
      ∃ u, Child cs d n u ∧ Faithful u l cs d W ∧ u.active.length < n.active.length := by
    rintro t ht ⟨k,here⟩ free choice
    have live := (f.waiting _ ht ⟨k,here⟩).mpr free
    have len := List.length_pos_of_mem live
    obtain ⟨afford,ok⟩ := f.put b sh ad ht here free
    refine ⟨_,.place _ expand live choice ht free here
      (f.legal_choice b.valid ht here free) afford,ok,?_⟩
    simp only [Node.put,List.finite_length_erase_of_mem live]
    omega
  cases e : pick n.view with
  | some t =>
    have req := pick_some e
    obtain ⟨free,own⟩ := n.view.compulsory h req
    exact put t req.2.1 own free (.inl e)
  | none =>
    cases a : n.active with
    | nil => exact (expand (.inl a)).elim
    | cons i tail =>
      rw [←a]
      have live : i ∈ n.active := by simp [a]
      have first : n.active.head?=some i := by simp [a]
      letI : Decidable (Pending q l i) := by unfold Pending; infer_instance
      by_cases existsHere : Pending q l i
      · obtain ⟨t,ht,own,rfl⟩ := existsHere
        exact put t ht own ((f.waiting _ ht own).mp live) (.inr ⟨e,first⟩)
      · refine ⟨_,.absent i expand e first,f.drop live existsHere,?_⟩
        have len := List.length_pos_of_mem live
        simp only [Node.drop,List.finite_length_erase_of_mem live]
        omega

#print axioms Faithful.complete
#print axioms Faithful.next
end
end Chess.Branch
