import Stalemate.Constructive.Lists
import Stalemate.Generation.Branch.FreeBound
import Stalemate.Bounds.Ledger.Charges

/-! A partial endpoint assignment. The head of the active list corresponds
to the least active bit when the initial identities are in bit order.
Missing identities can be active. A true survivor's origin is active
exactly when its destination is still empty in the partial assignment. -/
namespace Chess.Branch
open Ledger Endpoint Kind PawnPath
noncomputable section

structure Node (q : Pos) where
  view : Placement q
  active : List Sq
  lost : Nat
  spare : Nat
  offers : Nat

variable {q : Pos} {l : Labels} {roof W B : Nat} {cs : Option Bool}
  {d : Table} {n : Node q} {s i : Sq} {z : Kind}

structure Faithful (n : Node q) (l : Labels) (cs : Option Bool) (d : Table) (W : Nat) : Prop where
  nodup : n.active.Nodup
  ids : ∀ i ∈ n.active, i.1 < 8 ∧ i.2 < 2 ∧ i ≠ (4,0)
  waiting : ∀ t ∈ squares, Friendly q t → ((l t).origin ∈ n.active ↔ ¬n.view.occ t)
  rest : Compatible n.view l cs
  books : count n.view.occ + n.lost + n.active.length = 16
  price : total (costAt n.view l cs d) + n.spare = W
  gifts : total (offerAt n.view l) = n.offers

def Pending (q : Pos) (l : Labels) (i : Sq) : Prop :=
  ∃ t ∈ squares, Friendly q t ∧ (l t).origin = i

def Node.drop (n : Node q) (i : Sq) : Node q :=
  ⟨n.view,n.active.erase i,n.lost+1,n.spare,n.offers⟩

def add (m : Placement q) (i : Sq) (hs : s ∈ squares)
    (here : q.board s = some (white,z)) : Placement q where
  occ t := m.occ t ∨ t=s
  shown t k := m.shown t k ∨ (t=s ∧ k=z ∧ (i.2=0 ∨ z=pawn))
  partialOcc := by
    intro t occupied
    rcases occupied with old|rfl
    · exact m.partialOcc _ old
    · exact ⟨z,here⟩
  located := by
    intro t k shown
    rcases shown with old|⟨rfl,rfl,_⟩
    · obtain ⟨bound,occ,piece⟩ := m.located _ _ old
      exact ⟨bound,.inl occ,piece⟩
    · exact ⟨hs,.inr rfl,here⟩

  occDec := fun _ => by infer_instance
  shownDec := fun _ _ => by infer_instance


def Node.put (n : Node q) (cs : Option Bool) (d : Table) (i : Sq)
    (hs : s ∈ squares) (here : q.board s = some (white,z)) : Node q :=
  ⟨add n.view i hs here,n.active.erase i,n.lost,
   n.spare-trip d cs s i z,n.offers+sacrifices s i z⟩

theorem Faithful.unseen_bound (f : Faithful n l cs d W) (g : Valid roof q.board l) :
    count (unseen n.view) ≤ (n.active.length : Int) :=
  free_bound g (fun _ ht h => (f.waiting _ ht h.1).mpr h.2)

theorem Faithful.spare_bound (f : Faithful n l cs d W) (b : Bounds roof q.board l W B)
    (sh : Shared cs q l) (ad : Admissible d) :
    count (unseen n.view) ≤ (n.spare : Int) := by
  have bound := b.limit .labor
  simp only [initial,budget,saving] at bound
  have spent := spent_bound b.valid sh ad f.rest
  have price := f.price
  omega

theorem Faithful.drop (f : Faithful n l cs d W) (hi : i ∈ n.active)
    (absent : ¬Pending q l i) : Faithful (n.drop i) l cs d W := by
  refine ⟨f.nodup.erase _,fun t ht => f.ids _ (List.erase_subset ht),?_,f.rest,?_,f.price,f.gifts⟩
  · intro t ht own
    have ne : (l t).origin ≠ i := fun e => absent ⟨t,ht,own,e⟩
    simp only [Node.drop,List.finite_mem_erase_of_ne ne,f.waiting _ ht own]
  · simp only [Node.drop,List.finite_length_erase_of_mem hi]
    have pos := List.length_pos_of_mem hi
    have eq := f.books
    omega

theorem tally_add (m : Placement q) (hs : s ∈ squares)
    (here : q.board s = some (white,z)) (free : ¬m.occ s)
    (l : Labels) (cs : Option Bool) (d : Table) :
    let v := add m (l s).origin hs here
    count v.occ = count m.occ + 1 ∧
    total (costAt v l cs d) = total (costAt m l cs d) + trip d cs s (l s).origin z ∧
    total (offerAt v l) = total (offerAt m l) + sacrifices s (l s).origin z := by
  intro v
  have one : count v.occ = count m.occ - flag (m.occ s) + flag (v.occ s) :=
    replace_sum (f:=fun t => flag (m.occ t)) (g:=fun t => flag (v.occ t)) squares_once hs (by intro t ne; simp [v,add,ne])
  have two : total (costAt v l cs d) = total (costAt m l cs d) -
      costAt m l cs d s + costAt v l cs d s :=
    replace_sum squares_once hs (by intro t ne; simp [costAt,v,add,ne])
  have three : total (offerAt v l) = total (offerAt m l) -
      offerAt m l s + offerAt v l s :=
    replace_sum squares_once hs (by intro t ne; simp [offerAt,v,add,ne])
  rw [one,two,three]
  simp [costAt,offerAt,flag,v,add,free,here]

theorem Faithful.put (f : Faithful n l cs d W) (b : Bounds roof q.board l W B)
    (sh : Shared cs q l) (ad : Admissible d) (hs : s ∈ squares)
    (here : q.board s = some (white,z)) (free : ¬n.view.occ s) :
    trip d cs s (l s).origin z ≤ n.spare ∧
    Faithful (n.put cs d (l s).origin hs here) l cs d W := by
  let v := add n.view (l s).origin hs here
  have hi := (f.waiting _ hs ⟨z,here⟩).mpr free
  have comp : Compatible v l cs :=
    fun t ht k occ rest => .inl (f.rest t ht k occ rest)
  obtain ⟨one,two,three⟩ := tally_add n.view hs here free l cs d
  have spent := spent_bound b.valid sh ad comp
  have bound := b.limit .labor
  simp only [initial,budget,saving] at bound
  have pos := nonneg_count (unseen v)
  have price := f.price
  have afford : trip d cs s (l s).origin z ≤ n.spare := by
    dsimp [v] at spent pos
    omega
  refine ⟨afford,f.nodup.erase _,fun t ht => f.ids _ (List.erase_subset ht),?_,comp,?_,?_,?_⟩
  · intro t ht own
    obtain ⟨k,atT⟩ := own
    have tie : (l t).origin = (l s).origin ↔ t=s :=
      ⟨fun eq => b.valid.distinct _ _ _ _ atT here eq, by rintro rfl; rfl⟩
    simp only [Node.put,add,f.nodup.finite_mem_erase_iff,f.waiting t ht ⟨k,atT⟩,ne_eq,tie,not_or]
    exact and_comm
  · have eq := f.books
    have len := List.length_pos_of_mem hi
    simp only [Node.put,List.finite_length_erase_of_mem hi]
    omega
  · simp only [Node.put]; omega
  · have eq := f.gifts
    simp only [Node.put]; omega

#print axioms Faithful.put
end
end Chess.Branch
