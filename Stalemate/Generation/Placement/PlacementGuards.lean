import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.Coarse
import Stalemate.Generation.Branch.BranchRule

namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

abbrev Mask := Sq → Prop

/- C++ board masks are represented by their membership predicates.
   act is the ordered list of set bits (original identities).
   The king, mode and drops+nearby remain constant across recursion. -/
structure State where
  occ : Mask
  req : Mask
  maybe : Mask
  caps : Mask
  act : List Sq
  h : Nat
  w : Nat
  d : Nat
  dst : Sq → Int

  occDec : DecidablePred occ
  reqDec : DecidablePred req
  maybeDec : DecidablePred maybe
  capsDec : DecidablePred caps

attribute [instance] State.occDec State.reqDec State.maybeDec State.capsDec



def State.a (s : State) : Int := s.act.length
def State.r (s : State) := count s.req
def State.m (s : State) : Int := min s.a s.w
def cap (p : Mask) [DecidablePred p] := count (fun t => p t ∧ t.2 < 6)
def surcharge (p : Mask) [DecidablePred p] := count (fun t => p t ∧ costly t)
def State.sh (s : State) := count (fun t => s.req t ∧ s.caps t)
def State.save (s : State) := min (cap s.caps) (s.sh + s.w - s.r)

structure Passes (s : State) (allDrops : Nat) : Prop where
  req : s.r ≤ s.m
  lost : s.h + s.a - s.m < 9
  shared : s.h + s.a + s.d + cap s.caps - s.w - s.save ≤ 9
  expensive : (allDrops : Int) + cap s.caps + surcharge s.caps ≤ 9 + 2*s.save

structure Real (q : Pos) (l : Labels) (cs : Option Bool) (allDrops : Nat) : Prop where
  ok : Bounds 5 q.board l 9 9
  mate : Terminal q
  share : Shared cs q l
  price : (allDrops : Int) + count (blockers (q:=q) 5) + surcharge (Enemy q) ≤ 9

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {s : State}

structure Matches (l : Labels) (cs : Option Bool) (s : State) (n : Node q) : Prop where
  faithful : Faithful n l cs officerDistance 9
  occ : s.occ = n.view.occ
  act : s.act = n.active
  miss : s.h = n.lost
  money : s.w = n.spare
  gifts : s.d = n.offers
  officers : ∀ i ∈ s.act, i.2=0
  required : ∀ t, s.req t → t ∈ squares ∧ Friendly q t ∧ ¬s.occ t
  possible : ∀ t, s.caps t → 2 ≤ t.2 ∧ ¬s.occ t ∧ (Friendly q t ∨ Enemy q t)
  clean : ¬s.maybe (q.royal white)
  assigned : ∀ i, i ∉ s.act → s.dst i = field q l i
  watched : ∀ t ∈ squares, ∀ z, q.board t=some (white,z) → (l t).origin.2=0 →
    z≠king → s.occ t → s.maybe t ∨ (∀ u ∈ squares, Nearby z t u → s.occ u ∨ s.req u)

theorem count_mono {P Q : Mask} [DecidablePred P] [DecidablePred Q] (inc : ∀ t ∈ squares, P t → Q t) : count P ≤ count Q := by
  apply mono_total; intro t ht
  by_cases a : P t
  · simp [flag,a,inc t ht a]
  · simp only [flag,if_neg a]; split <;> decide

theorem count_union {P Q R : Mask} [DecidablePred P] [DecidablePred Q] [DecidablePred R] (inc : ∀ t ∈ squares, P t → Q t ∨ R t) :
    count P ≤ count Q + count R := by
  unfold count; rw [add_total]; apply mono_total; intro t ht
  by_cases a : P t
  · rcases inc t ht a with h|h <;> simp [flag,a,h] <;> split <;> decide
  · simp only [flag,if_neg a]; split <;> split <;> decide

def relieved (q : Pos) (s : State) (t : Sq) := (s.caps t ∧ t.2 < 6) ∧ Friendly q t

instance decRelieved (t : Sq) : Decidable (relieved q s t) := by unfold relieved; infer_instance


theorem Matches.funds (f : Matches l cs s n) (v : Real q l cs allDrops) :
    s.h + s.a - s.m < 9 ∧
    s.h + s.a + s.d + count (blockers (q:=q) 5) - s.w ≤ 9 ∧
    (s.d : Int) + count (blockers (q:=q) 5) ≤ 9 ∧
    count (unseen n.view) ≤ s.m := by
  have lost := v.ok.limit .losses
  have arr := v.ok.limit .arrivals
  have both := v.ok.limit .combined
  rw [combined_sum,loss_sum] at both
  rw [loss_sum] at lost
  simp only [initial,budget,saving,Int.zero_add] at lost arr both
  have ac := f.faithful.unseen_bound v.ok.valid
  have spend := spent_bound v.ok.valid v.share officerDistance_admissible f.faithful.rest
  have offer := offered_bound (m:=n.view) v.ok.valid (by decide)
    (fun _ _ _ _ _ => Nat.min_le_left _ _)
  rw [f.faithful.gifts] at offer
  have books := f.faithful.books
  have price := f.faithful.price
  have live := tally_live n.view
  have sp := f.faithful.spare_bound v.ok v.share officerDistance_admissible
  simp only [State.m,State.a,f.act,f.miss,f.gifts,f.money]
  arith

theorem Matches.credit (f : Matches l cs s n) (v : Real q l cs allDrops) :
    count (relieved q s) ≤ s.save := by
  have capLim : count (relieved q s) ≤ cap s.caps := count_mono (fun _ _ h => h.1)
  have inter : count (relieved q s) + s.r ≤ s.sh + count (unseen n.view) := by
    unfold State.r State.sh count; rw [add_total,add_total]
    apply mono_total; intro t _
    by_cases a : s.req t
    · obtain ⟨_,own,free⟩ := f.required t a
      rw [f.occ] at free
      simp [flag,a,unseen,own,free,relieved]
      by_cases c : s.caps t <;> simp [c]
      split <;> decide
    · by_cases b : relieved q s t
      · have free := (f.possible t b.1.1).2.1
        rw [f.occ] at free
        simp [flag,b,a,unseen,free,b.2]
      · simp [flag,a,b]; split <;> decide
  have spare := (f.funds v).2.2.2
  unfold State.m at spare; unfold State.save; arith

theorem Matches.reserve (f : Matches l cs s n) :
    cap s.caps ≤ count (relieved q s) + count (blockers (q:=q) 5) ∧
    surcharge s.caps ≤ count (relieved q s) + surcharge (Enemy q) := by
  constructor
  · apply count_union
    rintro t _ ⟨a,b⟩
    obtain ⟨low,_,own|foe⟩ := f.possible t a
    · exact .inl ⟨⟨a,b⟩,own⟩
    · exact .inr ⟨foe,by simp [middle,zone,low,show t.2≤5 by arith]⟩
  · apply count_union
    rintro t _ ⟨a,b⟩
    rcases (f.possible t a).2.2 with own|foe
    · have range := b.1
      exact .inl ⟨⟨a,by arith⟩,own⟩
    · exact .inr ⟨foe,b⟩

theorem Matches.passes (f : Matches l cs s n) (v : Real q l cs allDrops) :
    Passes s allDrops := by
  obtain ⟨lost,shared,_,free⟩ := f.funds v
  have r : s.r ≤ count (unseen n.view) := by
    apply count_mono; intro t _ a
    obtain ⟨_,own,notIn⟩ := f.required t a
    exact ⟨own,by rw [←f.occ]; exact notIn⟩
  have price := v.price
  have credit := f.credit v
  obtain ⟨lower,upper⟩ := f.reserve
  exact ⟨by arith,lost,by arith,by arith⟩

#print axioms Matches.passes
end
end Chess.Generator.Cpp
