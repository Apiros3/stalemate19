import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Filters.PostPipeline
/-! A positive charge for a Black endpoint is taken from its last ordinary
move. For a pawn the flags follow from its previous file and rank. -/
namespace Chess.Post.Match.Proof
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section
variable {p q : Pos} {l r out : Labels} {s t i : Sq} {k z : Kind}
  {m : Move} {ms : List Move} {row : Raw} {cs rem : Option Bool} {n : Nat}
  {st : GState} {sub : List Sq} {b : Sq → Option Sq}

def tag (l : Labels) (p : Pos) (k : Kind) (m : Move) :=
  ticket (l m.src).origin (bornKind p k m)

def mark (l : Labels) (p : Pos) (k : Kind) (m : Move) :=
  if moves m.dst (bornKind p k m) (tag l p k m)=0 then none
  else (Groups.arrival p l k m).hit

theorem hit (h : mark l p k m=some i) : (Groups.arrival p l k m).hit=some i := by
  unfold mark at h
  split at h <;> first | contradiction | assumption

theorem pawn_file {u : Man} {a : Label} (path : Journey 5 s u a)
    (eq : u=(black,pawn)) : deltaCoord s.1 a.origin.1 + s.2 ≤ 6 := by
  induction path with
  | @initial s u home =>
    have rank := Tables.pawn_origin (.initial home) eq
    change s.2=6 at rank
    simp [birth,deltaCoord,rank]
  | @moved p k m a _ ok ih =>
    simp only [Prod.mk.injEq] at eq
    split at eq
    · next yes =>
      simp only [allowed,Bool.and_eq_true,if_pos yes,decide_eq_true_eq] at ok
      exact (ok.1.1.2.1 eq.2).elim
    · have bound := ih (Prod.ext eq.1 eq.2)
      have push := Tables.pushes (eq.2 ▸ ok) eq.1
      simp only [deltaCoord,Label.add] at push bound ⊢
      arith
  | joint => simp at eq

theorem pawn_direction (ok : allowed p pawn m=true) :
    (p.board (victim p pawn m)=none ∧ m.src.1=m.dst.1) ∨
    (p.board (victim p pawn m)≠none ∧ m.src.1≠m.dst.1) := by
  by_cases ep : takeEP p pawn m=true
  · exact .inr ⟨by rw [victim,if_pos ep,(ep_facts ok ep).2.2.1]; simp,
      (of_decide_eq_true ep).2.2.2.1⟩
  rw [victim,if_neg ep]
  simp only [allowed,Bool.and_eq_true] at ok
  have ps : pawnOK p m=true := ok.1.2
  by_cases same : m.src.1=m.dst.1
  · simp only [pawnOK,if_pos same,Bool.and_eq_true,decide_eq_true_eq] at ps
    exact .inl ⟨ps.1,same⟩
  · right
    refine ⟨fun bad => ?_,same⟩
    simp [pawnOK,same,bad,ep] at ps

theorem pawn_flags (v : Ledger.Valid 5 p.board l) (ok : allowed p k m=true)
    (side : p.turn=black) :
    (p.board (victim p k m)=none → canQuiet m.dst (bornKind p k m) (tag l p k m)) ∧
    (p.board (victim p k m)≠none → canTake m.dst (bornKind p k m) (tag l p k m)) := by
  by_cases b : bornKind p k m=pawn
  · have isPawn : k=pawn := by
      apply Decidable.byContradiction; intro h
      simp [bornKind,promotes,h] at b
    subst k
    have owner := (moveData ok).2.2.1
    rw [side] at owner
    have previous := pawn_file (v.path _ _ owner) rfl
    have move := Tables.pushes ok side
    have dir := pawn_direction ok
    simp only [canQuiet,canTake,tag,b,fileDiff,ticket,ne_eq,not_true_eq_false,
      and_false,if_false,Option.getD_some,mirrorSq,deltaCoord] at previous move ⊢
    constructor <;> intro h <;> right
    · have same := ((dir.resolve_right (fun bad => bad.1 h)).2)
      arith
    · have diff := ((dir.resolve_left (fun bad => h bad.1)).2)
      arith
  exact ⟨fun _ => .inl b,fun _ => .inl b⟩

theorem new_route (pr : Printed n st sub cs q out row) (v : Ledger.Valid 5 p.board l)
    (ok : allowed p k m=true) (side : p.turn=black)
    (rest : Trace 5 (after p k m) (record 5 p l k m) ms q out) :
    route row m.dst (bornKind p k m) (tag l p k m) (mark l p k m) := by
  unfold mark
  split
  · next h => exact .inl h
  · next h =>
    have flags := pawn_flags v ok side
    cases event : (Groups.arrival p l k m).hit with
    | none =>
      exact .inr (flags.1 (by simpa [Groups.arrival] using event))
    | some i =>
      obtain ⟨z,taken,id⟩ := Groups.was_hit ok side event
      have missing := Groups.taken_missing ok side v event rest
        (Agrees.ends (tg:=actual q out) (fun _ _ => rfl))
      have mem := in_origins v taken
      rw [id] at mem
      exact ⟨Nat.pos_of_ne_zero h,flags.2 (by rw [taken]; simp),mem,
        (Tables.missing pr mem).mpr missing⟩

theorem rook_zero (sh : Bool) :
    moves (transit black sh) rook (ticket (corner black sh) rook)=0 := by
  cases sh <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem initial_shape (on : s∈squares) (occ : start.board s=some (black,k)) :
    moves s k (ticket s k)=0 ∧ (Victim.Opener s → k=knight ∨ k=pawn) := by
  have all : (squares.all fun x =>
    match start.board x with
    | some (false,z) => decide (moves x z (ticket x z)=0 ∧
        ((x.2=6 ∨ x=(1,7) ∨ x=(6,7)) → z=knight ∨ z=pawn))
    | _ => true)=true := by decide +kernel
  have good := List.all_eq_true.mp all s on
  rw [occ] at good
  unfold Victim.Opener
  exact of_decide_eq_true good

theorem prior (first : Victim.First p l) (ok : allowed p k m=true)
    (side : p.turn=black) : start.board m.src=some (black,k) ∧ (l m.src).origin=m.src := by
  have own := (moveData ok).2.2.1
  rw [side] at own
  rcases first with ⟨rfl,rfl⟩|⟨a,z,legal,rfl,rfl⟩
  · exact ⟨own,rfl⟩
  rcases occupied_record (l:=birth) (roof:=5) legal own with
     ⟨old,_,_,eq⟩|⟨_,bad,_⟩|⟨_,_,bad,_⟩
  · exact ⟨old,by rw [eq]; rfl⟩
  · exact absurd (Prod.mk.inj bad).1 (by decide)
  · exact absurd (Prod.mk.inj bad).1 (by decide)

theorem first_opens (first : Victim.First p l) (ok : allowed p k m=true) :
    moves m.dst (bornKind p k m) (tag l p k m)=0 ∨
      opening m.dst (bornKind p k m) (tag l p k m)=true := by
  obtain ⟨op,side,empty⟩ := Victim.first_action first ok
  obtain ⟨startHere,origin⟩ := prior first ok side
  rw [origin] at op
  have shape := initial_shape (moveData ok).1 startHere
  simp only [tag,origin,opening,decide_eq_true_eq]
  rcases shape.2 op with rfl|rfl
  · have leg := Tables.reverse_step ok (by decide) (by simp [isCastle])
    have here := Tables.ride_step leg ((mirror_mem _).mpr (moveData ok).1)
    have file : (mirrorSq m.src).2≠1 := by
      rcases op with h|h|h
      · have home : start.board m.src≠some (black,knight) := by
          generalize e : m.src=t at h ⊢
          obtain ⟨x,y⟩ := t
          simp only at h
          subst y
          simp [start,black]
        contradiction
      · rw [h]; decide
      · rw [h]; decide
    have zero := shape.1
    simp [ticket,file,moves,bornKind,promotes] at zero ⊢
    arith
  · have push := Tables.pushes ok side
    have rank := Tables.pawn_origin (Journey.initial startHere) rfl
    change m.src.2=6 at rank
    have same := (pawn_direction ok).resolve_right (fun h => h.1 empty) |>.2
    have dst : m.dst.2≠0 := by arith
    have kind : bornKind p pawn m=pawn := by simp [bornKind,promotes,side,black,back,dst]
    simp [kind,ticket,moves,Tables.pawnD,fileDiff,mirrorSq,deltaCoord,same]
    split <;> (try split) <;> arith

#print axioms new_route
#print axioms first_opens
end
end Chess.Post.Match.Proof

