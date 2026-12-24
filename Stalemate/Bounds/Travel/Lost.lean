import Stalemate.Generation.Keys.KeyFacts
import Stalemate.Bounds.Travel.BlackMoves

/- A white man removed from the board can never contribute a field to
   the final key. This includes both the en passant square and the rook
   moved for free in a prior castle. -/
namespace Chess.Routes
open Kind Ledger Reconstruct
variable {p q : Pos} {ms : List Move} {k : Kind} {m : Move} {l out : Labels}

theorem pull_back (tr : Trace 5 p l ms q out) {s : Sq} {k : Kind}
    (atEnd : q.board s=some (white,k)) :
    ∃ x z, p.board x=some (white,z) ∧ (l x).origin=(out s).origin := by
  induction tr with
  | nil => exact ⟨s,k,atEnd,rfl⟩
  | @cons p _ l _ m _ z ok rest ih =>
    obtain ⟨x,u,here,id⟩ := ih atEnd
    rcases occupied_record (roof:=5) (l:=l) ok here with
      ⟨occ,_,_,e⟩ | ⟨_,turn,e⟩ | ⟨cs,_,turn,e⟩
    · exact ⟨x,u,occ,by rw [←id,e]⟩
    · have src := ok
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at src
      have side := (Prod.mk.inj turn).1
      exact ⟨m.src,z,by rw [side]; exact src.1.1.1.1.2,by rw [←id,e]; rfl⟩
    · have side := (Prod.mk.inj turn).1
      exact ⟨corner p.turn (short m),rook,by rw [side]; exact (castle_info ok cs).2.2.2.1,
        by rw [←id,e]; rfl⟩

theorem captured_missing (ok : allowed p k m=true) (blackTurn : p.turn=black)
    (g : Valid 5 p.board l)
    (tail : Trace 5 (after p k m) (record 5 p l k m) ms q out)
    {z : Kind} (hit : p.board m.dst=some (white,z)) :
    Keys.get (signature q out) (l m.dst).origin < 0 := by
  apply Decidable.byContradiction
  intro h
  obtain ⟨s,_,u,here,orig,_⟩ := Keys.survivor (in_origins g hit) (by omega : 0 ≤
    Keys.get (signature q out) (l m.dst).origin)
  obtain ⟨x,v,afterHit,eq⟩ := pull_back tail here
  rcases occupied_record (roof:=5) (l:=l) ok afterHit with
    ⟨occ,_,_,e⟩|⟨_,turn,_⟩|⟨_,_,turn,_⟩
  · rw [e,orig] at eq
    have same := g.distinct _ _ _ _ occ hit eq
    subst x
    have actual : (after p k m).board m.dst = some (p.turn,bornKind p k m) := by
      by_cases castle : isCastle k m=true
      · have dst := (castle_info ok castle).2.2.1
        have d : m.dst ≠ transit p.turn (short m) := by
          rw [dst]; cases short m <;> simp [transit]
        have a : m.dst ≠ corner p.turn (short m) := by
          rw [dst]; cases short m <;> simp [corner]
        simp [after,castle,shift,d,a,bornKind]
      · have no : takeEP p k m ≠ true := by
          intro ep; have bad := (ep_facts ok ep).2.1; rw [hit] at bad; contradiction
        simp [after,castle,no,shift,bornKind]
    rw [actual,blackTurn] at afterHit; simp [black,white] at afterHit
  · rw [blackTurn] at turn; simp [black,white] at turn
  · rw [blackTurn] at turn; simp [black,white] at turn

theorem unpaid {s : Sq} {z : Kind} {tag : Label} (h : Journey 5 s (white,z) tag)
    (zero : tag.paid=0) :
    s=tag.origin ∨ (∃ sh, s=transit white sh ∧ tag.origin=corner white sh) := by
  generalize eq : (white,z) = u at h
  cases h with
  | initial => exact .inl rfl
  | moved => simp [Label.add] at zero
  | @joint c sh label before =>
    have side : c=white := (Prod.mk.inj eq).1.symm
    subst c
    have rank : label.origin.2=0 := by
      rcases (white_base before).2 with h|h
      · exact h
      · have cost := journey_promotion before h (by decide)
        simp only [Label.add,Nat.add_zero] at zero; omega
    have route := (officer_journey before rank).2.2.2
    have p0 : label.paid=0 := zero
    rw [p0] at route
    rcases route.zero with startAt | ⟨_,sh',_,diff⟩
    · exact .inr ⟨sh,rfl,startAt.symm⟩
    · cases sh <;> cases sh' <;> contradiction

/-- Test all possible landing squares of a capture of a White man
    that did not pay for any moves. The final key fixes the missing men. -/
def safeFee (key : List Int) (f : Sq → Nat) (a d : Nat) : Bool :=
  (squares.all fun t => decide (f t ≤ a+d)) &&
  (origins.all fun s => decide (0 ≤ Keys.get key s ∨ f s ≤ a)) &&
  ([false,true].all fun sh =>
    decide (0 ≤ Keys.get key (corner white sh) ∨ f (transit white sh) ≤ a))

theorem fee_bound {f : Sq → Nat} {a d : Nat}
    (fee : safeFee (signature q out) f a d = true)
    (ok : allowed p k m=true) (blackTurn : p.turn=black) (g : Valid 5 p.board l)
    (tail : Trace 5 (after p k m) (record 5 p l k m) ms q out) {z : Kind}
    (hit : p.board (victim p k m)=some (white,z))
    (zero : (l (victim p k m)).paid=0) : f m.dst ≤ a := by
  by_cases ep : takeEP p k m=true
  · have r := (ep_facts ok ep).2.2.2.2.2.2
    have high : 2 ≤ (victim p k m).2 := by simp [victim,ep]; omega
    have exp := away_paid (g.path _ _ hit) high
    omega
  have eq : victim p k m=m.dst := if_neg ep
  rw [eq] at zero hit
  have missing := captured_missing ok blackTurn g tail hit
  simp only [safeFee,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at fee
  rcases unpaid (g.path _ _ hit) zero with home|⟨sh,t,o⟩
  · have cost := fee.1.2 _ (in_origins g hit)
    rw [home]; omega
  · have cost := fee.2 sh (by cases sh <;> simp)
    rw [o] at missing; rw [t]; omega

#print axioms fee_bound
end Chess.Routes
