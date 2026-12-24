import Stalemate.Search.Reference.SearchCorrect
import Stalemate.Search.Reference.SearchWalls
namespace Chess.Cpp
open Ledger Kind Groups

variable {p q : Pos} {l out : Labels} {s a : Sq} {k z : Kind} {m : Move}
  {ms : List Move} {pending : Option Bool} {tg : Targets} {f : Surface}

theorem Plans.paid_missing (h : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (atEnd : q.board s=some (white,z)) (missing : tg (out s).origin=none)
    (notKing : (out s).origin≠(4,0)) :
    ∃ x t, p.board x=some (white,t) ∧ (l x).origin=(out s).origin ∧
      (out s).paid ≤ (l x).paid + sumConsumes tg p l ms := by
  induction h with
  | nil => exact ⟨s,z,atEnd,rfl,Nat.le_refl _⟩
  | @cons p q l out m ms k rem ok tail ih =>
    obtain ⟨x,t,now,id,paid⟩ := ih (valid_step g ok) (pristine_step clean ok) atEnd missing notKing
    rw [sumConsumes_cons _ _ _ ok]
    rcases occupied_record (roof:=5) (l:=l) ok now with
      ⟨old,_,_,eq⟩|⟨_,kind,eq⟩|⟨cs,_,kind,eq⟩
    · rw [eq] at id paid
      exact ⟨x,t,old,id,by omega⟩
    · have side := (Prod.mk.inj kind).1.symm
      rw [eq] at id paid
      simp only [Label.add] at id paid
      have cs : isCastle k m≠true := by
        intro h
        apply notKing
        rw [←id,(castle_unmoved clean ok side h).1]; rfl
      have one : consumes tg p l k m=1 := by simp [consumes,side,white,id,missing,cs]
      have src := (moveData ok).2.2.1
      rw [side] at src
      exact ⟨m.src,k,src,id,by omega⟩
    · have side := (Prod.mk.inj kind).1.symm
      rw [eq] at id paid
      simp only [Label.add] at id paid
      have src := (castle_info ok cs).2.2.2.1
      rw [side] at src id paid
      exact ⟨_,rook,src,id,by omega⟩

def omitOne (tg : Targets) (i : Sq) : Targets := fun a => if a=i then none else tg a

theorem EndsAt.omit (h : EndsAt tg q out) (i : Sq) : EndsAt (omitOne tg i) q out := by
  intro x hx b req
  unfold omitOne at req
  split at req
  · contradiction
  · exact h x hx _ req

theorem home_pawn_paid (g : Valid 5 q.board out) (here : q.board s=some (white,pawn))
    (rank : s.2=1) : (out s).paid=0 := by
  obtain ⟨_,_,_,c,path⟩ := journey_pawn (g.path _ _ here) (by omega) (by decide)
  have lim : ∀ {x y n a b d : Nat}, PawnPath.Path (fun _ y => PawnPath.offered y)
      (out s).origin.1 x y n a b d → n+1 ≤ y := by
    intro x y n a b d h; induction h <;> omega
  have := lim path
  omega

def Static (f : Surface) (p : Pos) (l : Labels) :=
  ∀ s ∈ squares, f.wall s=true → ∃ z, p.board s=some (white,z) ∧ (l s).origin=s ∧
    ((l s).paid=0 ∨ (s.2=0 ∧ (l s).paid≤1)) ∧ ∀ sh, s ≠ corner white sh

theorem Static.fixed (h : Static f p l) : Fixed f p := by
  intro s mem wall
  obtain ⟨z,occ,_⟩ := h s mem wall
  exact ⟨z,occ⟩

theorem Static.previous (h : Static f (after p k m) (record 5 p l k m))
    (g : Valid 5 p.board l) (clean : Pristine p l) (ok : allowed p k m=true) :
    Static f p l := by
  intro x hx wall
  obtain ⟨u,here,id,paid,notRook⟩ := h x hx wall
  rcases occupied_record (roof:=5) (l:=l) ok here with
    ⟨old,_,_,eq⟩|⟨dst,kind,eq⟩|⟨cs,_,kind,eq⟩
  · rw [eq] at id paid
    exact ⟨_,old,id,paid,notRook⟩
  · rw [eq] at id paid
    simp only [Label.add] at id paid
    have src := (moveData ok).2.2.1
    rw [←(Prod.mk.inj kind).1] at src
    have route := (officer_journey (g.path _ _ src) (by rw [id]; omega)).2.2.2
    rw [show (l m.src).paid=0 by omega,id] at route
    rcases route.zero with stay|⟨_,sh,cornerEq,_⟩
    · exact ((moveData ok).2.2.2 (stay.trans dst)).elim
    · exact (notRook sh cornerEq).elim
  · have side := (Prod.mk.inj kind).1.symm
    rw [eq,side,(castle_unmoved clean ok side cs).2] at id
    exact (notRook (short m) id.symm).elim

theorem static_history (h : Static f q out) (tr : Trace 5 p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l) : Static f p l ∧ Walls f p ms := by
  induction tr with
  | nil => exact ⟨h,.nil h.fixed⟩
  | cons ok tail ih =>
    obtain ⟨atNext,walls⟩ := ih h (valid_step g ok) (pristine_step clean ok)
    have prev := atNext.previous g clean ok
    exact ⟨prev,.cons prev.fixed ok walls⟩

/-- The exact two classes in potential.h. For an officer staying home, the
    spare-before-detours field must leave fewer than two moves after the
    other named identities' travel. A pawn needs no such condition. -/
def WallRule (f : Surface) (tg : Targets) (p : Pos) (castle : Option Bool) (w : Nat) :=
  ∀ s ∈ squares, f.wall s=true → s ∈ origins ∧
    ((s.2=1 ∧ tg s=some ⟨s,pawn⟩) ∨
     (s.2=0 ∧ s ≠ (4,0) ∧ (∀ sh, s ≠ corner white sh) ∧
       (∃ k, tg s=some ⟨s,k⟩) ∧ w < need (omitOne tg s) p birth castle + 2))

theorem walls_of_rule {w : Nat} {c : Side}
    (pl : Plans pending {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (turn : q.turn=white) (wc : ms.length/2 ≤ w)
    (rule : WallRule f tg {start with turn:=c} pending w) :
    Walls f {start with turn:=c} ms := by
  have g : Valid 5 ({start with turn:=c} : Pos).board birth := initial_valid _
  have clean : Pristine {start with turn:=c} birth := pristine_start
  have final := (history pl.trace g turn).1
  refine (static_history ?_ pl.trace g clean).2
  intro x hx wall
  obtain ⟨a,caseP|caseO⟩ := rule x hx wall
  · obtain ⟨_,occ,id⟩ := findWhite_info (ends _ a _ caseP.2)
    exact ⟨_,occ,id,.inl (home_pawn_paid final occ caseP.1),by
      intro sh e; have := caseP.1; rw [e] at this; contradiction⟩
  · obtain ⟨rank,nk,nr,⟨u,req⟩,cheap⟩ := caseO
    obtain ⟨_,occ,id⟩ := findWhite_info (ends _ a _ req)
    have moveBudget := pl.need_spare g clean (ends.omit x) turn
    have missing : omitOne tg x (out x).origin=none := by simp [omitOne,id]
    obtain ⟨s,_,_,_,paid⟩ := pl.paid_missing g clean occ missing (by rw [id]; exact nk)
    dsimp only [birth] at paid moveBudget cheap
    exact ⟨_,occ,id,.inr ⟨rank,by omega⟩,nr⟩

#print axioms walls_of_rule
end Chess.Cpp
