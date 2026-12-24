import Stalemate.Generation.Matching.PayShape
/-! A map from Black locations to White origins is maintained by ordinary
moves, with the rook side of a castle cleared. We show inductively that
the map is injective on claims and that living White origins are absent. -/
namespace Chess.Post.Match.Proof
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section
variable {p q : Pos} {l r out : Labels} {s t i : Sq} {k z : Kind}
  {m : Move} {ms : List Move} {row : Raw} {cs rem : Option Bool} {n : Nat}
  {st : GState} {sub : List Sq} {b : Sq → Option Sq}

def next (b : Sq → Option Sq) (l : Labels) (p : Pos) (k : Kind) (m : Move) (x : Sq) :=
  if p.turn=black then
    if x=m.dst then mark l p k m
    else if isCastle k m=true ∧ x=transit p.turn (short m) then none
    else b x
  else b x

theorem unchanged (ok : allowed p k m=true) (here : p.board s=some (black,z)) :
    next b l p k m s=b s := by
  by_cases side : p.turn=black
  · have dst : s≠m.dst := by
      intro eq; subst s
      simp only [allowed,Bool.and_eq_true] at ok
      have land := ok.1.1.1.2
      simp [canLand,here,side] at land
    have transit_ : isCastle k m=true → s≠transit p.turn (short m) := by
      intro cs eq
      rw [eq,(castle_info ok cs).2.2.2.2] at here
      contradiction
    rw [side] at transit_
    simp [next,side,dst]; intro h e; exact (transit_ h e).elim
  · simp [next,side]

theorem joint_clear (ok : allowed p k m=true) (side : p.turn=black)
    (castle : isCastle k m=true) :
    next b l p k m (transit black (short m))=none := by
  have diff : transit black (short m)≠m.dst := by
    rw [(castle_info ok castle).2.2.1]
    cases short m <;> simp [transit]
  simp [next,side,diff,castle]

structure Book (row : Raw) (p : Pos) (l : Labels) (b : Sq → Option Sq) : Prop where
  valid : ∀ x ∈ squares, ∀ z, p.board x=some (black,z) →
    route row x z (ticket (l x).origin z) (b x)
  unique : ∀ x ∈ squares, ∀ z, p.board x=some (black,z) →
    ∀ y ∈ squares, ∀ t, p.board y=some (black,t) →
    ∀ i, b x=some i → b y=some i → x=y
  lost : ∀ x ∈ squares, ∀ z, p.board x=some (black,z) →
    ∀ i, b x=some i → ∀ y t, p.board y=some (white,t) → (l y).origin≠i

theorem initial (row : Raw) (n : Nat) : Book row (startAt n) birth (fun _ => none) := by
  refine ⟨?_,by simp,by simp⟩
  intro x on z here
  exact .inl (initial_shape on here).1

theorem claim_cases (ok : allowed p k m=true)
    (here : (after p k m).board s=some (black,z))
    (receipt : next b l p k m s=some i) :
    (p.board s=some (black,z) ∧ b s=some i) ∨
    (s=m.dst ∧ p.turn=black ∧ (Groups.arrival p l k m).hit=some i) := by
  rcases occupied_record (roof:=5) (l:=l) ok here with
    ⟨old,_,_,_⟩|⟨dst,kind,_⟩|⟨castle,loc,kind,_⟩
  · rw [unchanged ok old] at receipt
    exact .inl ⟨old,receipt⟩
  · have side := (Prod.mk.inj kind).1.symm
    simp only [next,side,if_true,dst] at receipt
    exact .inr ⟨dst,side,hit receipt⟩
  · have side := (Prod.mk.inj kind).1.symm
    rw [loc,side,joint_clear ok side castle] at receipt
    contradiction

theorem Book.step (book : Book row p l b) (past : Guard.Past p l)
    (pr : Printed n st sub cs q out row)
    (g : Ledger.Valid 5 p.board l) (ok : allowed p k m=true)
    (tail : Trace 5 (after p k m) (record 5 p l k m) ms q out) :
    Book row (after p k m) (record 5 p l k m) (next b l p k m) := by
  constructor
  · intro x hx z here
    rcases occupied_record (roof:=5) (l:=l) ok here with
      ⟨old,_,_,eq⟩|⟨dst,kind,eq⟩|⟨castle,loc,kind,eq⟩
    · rw [eq,unchanged ok old]
      exact book.valid _ hx _ old
    · have side := (Prod.mk.inj kind).1.symm
      rw [eq,dst,(Prod.mk.inj kind).2]
      simp only [next,side,if_true]
      simpa only [bornKind,tag,side,Label.add] using new_route pr g ok side tail
    · have side := (Prod.mk.inj kind).1.symm
      rw [eq,loc,(Prod.mk.inj kind).2,side,joint_clear ok side castle]
      simp only [Label.add,Guard.original past ok castle side]
      exact .inl (rook_zero _)
  · intro x hx z occ y hy t other a ex ey
    rcases claim_cases ok occ ex with ⟨old,e⟩|⟨dst,side,ev⟩ <;>
      rcases claim_cases ok other ey with ⟨prev,d⟩|⟨target,blackMove,event⟩
    · exact book.unique _ hx _ old _ hy _ prev _ e d
    · obtain ⟨_,victim,id⟩ := Groups.was_hit ok blackMove event
      exact (book.lost _ hx _ old _ e _ _ victim id).elim
    · obtain ⟨_,victim,id⟩ := Groups.was_hit ok side ev
      exact (book.lost _ hy _ prev _ d _ _ victim id).elim
    · exact dst.trans target.symm
  · intro x hx z occ a ex y t own id
    rcases claim_cases ok occ ex with ⟨old,e⟩|⟨_,side,ev⟩
    · obtain ⟨_,_,prev,claimed⟩ := Groups.bring_back ok own id
      exact book.lost _ hx _ old _ e _ _ prev claimed
    · exact Groups.gone ok side g ev own id

theorem Book.valid_for (book : Book row q l b) (people : Persons q l r) :
    eligible row q r b := by
  rintro x ⟨on,z,occ⟩
  simpa [Cover.colourAt,occ,man,ticket,people.origin] using book.valid _ on _ occ

theorem Book.disjoint (book : Book row q l b) :
    ∀ x, alive q x → ∀ y, alive q y → x≠y → ∀ i, b x=some i → b y≠some i := by
  rintro x ⟨hx,z,occ⟩ y ⟨hy,t,other⟩ ne i ex ey
  exact ne (book.unique _ hx _ occ _ hy _ other _ ex ey)

#print axioms Book.step
end
end Chess.Post.Match.Proof

