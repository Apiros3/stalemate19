import Stalemate.Search.Reference.SearchSafe
import Stalemate.Search.Reference.SearchSlack

namespace Chess.Cpp
open Ledger Kind

abbrev OfferKey := Sq × Nat

def Crosses (f j g : Nat) : Prop :=
  (f < j ∧ j ≤ g) ∨ (g ≤ j ∧ j < f)

/-- A surviving white pawn must enter each file strictly past its
    starting file through its final file, in the appropriate direction. -/
def OfferDue (r : Config) (x : OfferKey) : Prop :=
  x.1 ∈ origins ∧ x.1.2=1 ∧
  ∃ t, r.tg x.1=some ⟨t,pawn⟩ ∧ Crosses x.1.1 x.2 t.1

/-- Exactly the interval used by the victim offer loop, including
    the additional square directly behind a pawn landing on rank six. -/
def OfferAt (r : Config) (x : OfferKey) (k : Kind) (s : Sq) : Prop :=
  k≠king ∧ s ∈ squares ∧ ∃ t y, r.tg x.1 = some ⟨t,pawn⟩ ∧
    1+deltaCoord x.1.1 x.2 ≤ y ∧ y+deltaCoord x.2 t.1 ≤ t.2 ∧
    (s=(x.2,y) ∨ (y=5 ∧ s=(x.2,4)))

structure OfferEvent where
  key : OfferKey
  kind : Kind
  square : Sq
  deriving DecidableEq

def OfferEvent.credit (r : Config) (e : OfferEvent) := r.pot.val e.kind e.square

def offerNow (r : Config) (p : Pos) (l : Labels) (k : Kind) (m : Move) : List OfferEvent :=
  if p.turn && keep r.tg l m.src then
    match p.board (victim p k m) with
    | some (false,z) => [⟨((l m.src).origin,m.dst.1),z,victim p k m⟩]
    | _ => []
  else []

def offerEvents (r : Config) : Pos → Labels → List Move → List OfferEvent
  | _,_,[] => []
  | p,l,m::ms =>
    let k := asKind p m.src
    offerNow r p l k m ++ offerEvents r (after p k m) (record 5 p l k m) ms

variable {r : Config} {p q : Pos} {l out : Labels} {k : Kind} {m : Move}
  {ms : List Move} {pending : Option Bool} {a s t : Sq} {j : Nat}

theorem offerEvents_sum (r : Config) (p : Pos) (l : Labels) (ms : List Move) :
    (((offerEvents r p l ms).map (OfferEvent.credit r)).sum : Int) = offersValue r p l ms := by
  induction ms generalizing p l with
  | nil => rfl
  | cons m ms ih =>
    rw [offersValue,offerEvents]
    generalize asKind p m.src=k
    cases h : p.board (victim p k m) with
    | none => simp [offerNow,h,saved,unit,ih]
    | some u =>
      obtain ⟨side,z⟩ := u
      cases side <;> by_cases use : (p.turn && keep r.tg l m.src)=true <;>
        simp only [saved,offerNow,h,use,if_true,if_false] <;>
        simp [unit,wealth,OfferEvent.credit,black,ih]

theorem offer_cons (r : Config) (l : Labels) (ms : List Move)
    (ok : allowed p k m=true) :
    offerEvents r p l (m::ms) =
      offerNow r p l k m ++ offerEvents r (after p k m) (record 5 p l k m) ms := by
  rw [offerEvents,asKind,(moveData ok).2.2.1]
  rfl

private theorem capture_shape (ok : allowed p pawn m=true)
    (side : p.turn=white) (cross : m.src.1≠m.dst.1) :
    ∃ z, p.board (victim p pawn m)=some (black,z) ∧ z≠king ∧
      victim p pawn m ∈ squares ∧ (victim p pawn m=m.dst ∨
        (m.dst.2=5 ∧ victim p pawn m=(m.dst.1,4))) := by
  have dst := (moveData ok).2.1
  have valid := ok
  simp only [allowed,Bool.and_eq_true] at valid
  have ps := valid.1.2
  simp only [pseudo,if_true,pawnOK,if_neg cross,side,nextRank,white,if_true,
    Bool.and_eq_true,decide_eq_true_eq] at ps
  by_cases ep : takeEP p pawn m=true
  · have h := ep_facts ok ep
    have rank : m.src.2=4 := by
      have e := of_decide_eq_true ep
      simpa [side,white] using e.2.2.2.2
    have hit := h.2.2.1
    rw [side] at hit
    refine ⟨pawn,by rw [victim,if_pos ep];exact hit,by decide,?_,.inr ⟨?_,?_⟩⟩
    · rw [victim,if_pos ep];exact h.2.2.2.1
    · omega
    · rw [victim,if_pos ep,rank]
  · have someHit : (p.board m.dst).isSome = true := by
      simpa [ep] using ps.2
    have land := valid.1.1.1.2
    cases h : p.board m.dst with
    | none => simp [h] at someHit
    | some u =>
      obtain ⟨c,z⟩ := u
      simp [canLand,h,side,white] at land
      rw [land.1] at h
      rw [victim,if_neg ep]
      exact ⟨z,h,land.2,dst,.inl rfl⟩

theorem capture_offer (ok : allowed p pawn m=true)
    (g : Valid 5 p.board l) (side : p.turn=white)
    (id : (l m.src).origin=a) (target : r.tg a=some ⟨t,pawn⟩)
    (cross : m.src.1≠m.dst.1)
    (upper : m.dst.2+deltaCoord m.dst.1 t.1 ≤ t.2) :
    ∃ e ∈ offerNow r p l pawn m, e.key=(a,m.dst.1) ∧ OfferAt r (a,m.dst.1) e.kind e.square := by
  have own := (moveData ok).2.2.1
  rw [side] at own
  have h := journey_pawn_travel (g.path _ _ own)
  rw [id] at h
  have paid : keep r.tg l m.src=true := by simp [keep,id,h.2.1,target]
  obtain ⟨z,hit,nk,hs,whereAt⟩ := capture_shape ok side cross
  have lower : 1+deltaCoord a.1 m.dst.1 ≤ m.dst.2 := by
    have path := h.2.2.2.2.1
    simp only [allowed,Bool.and_eq_true] at ok
    have ps := ok.1.2
    simp only [pseudo,if_true,pawnOK,if_neg cross,side,nextRank,white,if_true,
      one,Bool.and_eq_true,decide_eq_true_eq] at ps
    unfold deltaCoord
    unfold PawnPath.dx at path
    omega
  refine ⟨⟨(a,m.dst.1),z,victim p pawn m⟩,?_,rfl,nk,hs,t,m.dst.2,target,lower,upper,whereAt⟩
  simp [offerNow,paid,side,white,hit,id,black]

#print axioms capture_offer
end Chess.Cpp
