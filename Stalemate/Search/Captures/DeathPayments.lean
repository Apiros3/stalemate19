import Stalemate.Search.Captures.DeathFrozen
import Stalemate.Search.Reference.SearchVictims
namespace Chess.Cpp.Deaths
open Ledger Kind Groups

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending rem mode : Option Bool} {k z : Kind} {s a : Sq} {m : Move}
  {extra : Sq → Bool} {tg : Targets}
private theorem empty_at_castle (ok : allowed p k m=true) (side : p.turn=white)
    (cs : isCastle k m=true) (hit : lane (some (short m)) s=true) :
    p.board s=none := by
  have src := (castle_info ok cs).2.1
  have ne : k ≠ pawn := by rw [(castle_info ok cs).1]; decide
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,if_neg ne,cs,if_true,castleOK,Bool.and_eq_true] at ps
  have clearPath := ps.1.1.2
  rw [src,side] at clearPath
  apply (clear_iff ..).mp clearPath s
  · apply (mem_squares _).mpr
    cases e : short m <;> simp [e,lane] at hit <;> arith
  · cases e : short m <;>
      simp [e,lane,white,corner,back,between,mid] at hit ⊢ <;> arith

theorem end_track (h : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (aligned : Aligned d pending) (share : Shared (played d pending) p l)
    (track : Tracks d pending p l) (geom : Geometry d) (chosen : Selected d q out) :
    Valid 5 q.board out ∧ Shared d.mode q out ∧ Tracks d none q out ∧
    ∀ a, lane pending a=true → ¬Frozen d.mode q out a := by
  induction h with
  | nil => exact ⟨g,share,track,fun a ha => by contradiction⟩
  | @cons p q l out m ms k rem ok tail ih =>
    have shields := selection (.cons ok tail) g clean aligned share chosen
    have you := shared_step g clean share ok
    rw [played_next aligned ok tail.permitted] at you
    obtain ⟨valid,shared,paths,clear⟩ := ih (valid_step g ok) (pristine_step clean ok)
      (aligned.next ok tail.permitted) you (track.step geom g clean ok aligned shields) chosen
    refine ⟨valid,shared,paths,?_⟩
    intro a hit held
    have now := frozen_history (.cons ok tail) g clean aligned share held
    unfold earlier at hit now
    split at hit
    · next cs =>
      obtain ⟨_,occ,_,_⟩ := now
      have pos : played d (if p.turn=white ∧ isCastle k m=true then some (short m) else rem)=none :=
        by simp [played,cs]
      rw [pos,refSquare,empty_at_castle ok cs.1 cs.2 hit] at occ
      contradiction
    · exact clear _ hit held

theorem paid_max (_g : Valid 5 p.board l) (cap : mass 5 .labor p.board l ≤ 9)
    (hs : s ∈ squares) (occ : p.board s=some (white,z)) : (l s).paid ≤ 9 := by
  let v := fun x => value 5 .labor x (p.board x) (l x)
  have nn (x : Sq) : 0 ≤ v x := by
    unfold v
    cases p.board x with
    | none => exact Int.le_refl _
    | some u =>
      obtain ⟨c,j⟩ := u
      cases c <;> simp [value]
  have sub : ∀ x ∈ [s], x ∈ squares := by simp [hs]
  have lim := subset_cost (u:=v) (by simp) sub (fun x _ => Int.le_refl _) nn
  change ([s].map v).sum ≤ mass 5 .labor p.board l at lim
  simp [v,value,occ,white] at lim
  arith

def Departed (extra : Sq → Bool) (mode : Option Bool) (p : Pos) (l : Labels) :=
  ∀ a, extra a=true → ¬Frozen mode p l a

def chargeOnce (d : Table) (extra : Sq → Bool) (a : Sq) (s : Sq) (z : Kind) : Nat :=
  if a.2=1 then
    if z=pawn then PawnPath.minMoves a.1 s.1 s.2 else 5 + (if s.2<7 then 1 else 0)
  else refCost d.mode a +
    (if refSquare d.mode a=s then (if lane d.mode a || extra a then 2 else 0)
     else d.path a s)

theorem no_one_walk {n : Nat} (w : Walk z a a n) : n ≠ 1 := by
  intro one
  subst n
  cases w with
  | last old step =>
    cases old
    have attack := step.2.2.2
    simp [attacks] at attack

theorem local_charge (g : Valid 5 p.board l) (sh : Shared d.mode p l)
    (track : Tracks d none p l) (forced : ∀ a, lane d.mode a=true → ¬Frozen d.mode p l a)
    (returning : Departed extra d.mode p l) (cap : mass 5 .labor p.board l ≤ 9)
    (hs : s ∈ squares) (occ : p.board s=some (white,z)) :
    chargeOnce d extra (l s).origin s z ≤ (l s).paid := by
  have paid := paid_max g cap hs occ
  unfold chargeOnce
  rcases (birth_row (in_origins g occ)).2 with home|pawns
  · rw [if_neg (by arith)]
    by_cases same : refSquare d.mode (l s).origin=s
    · rw [if_pos same]
      obtain ⟨n,w,price⟩ := sh _ _ occ home
      rw [same] at w
      have ne := no_one_walk w
      split
      · next tag =>
        have nonzero : n≠0 := by
          intro zero
          have held : Frozen d.mode p l (l s).origin := by
            unfold Frozen
            rw [same]
            exact ⟨_,occ,rfl,by arith⟩
          rcases (Bool.or_eq_true ..).mp tag with hit|moved
          · exact forced _ hit held
          · exact returning _ moved held
        arith
      · arith
    · rw [if_neg same]
      exact (track _ _ occ rfl).2 home paid
  · rw [if_pos pawns]
    by_cases pawnNow : z=pawn
    · subst z
      rw [if_pos rfl]
      exact (journey_pawn_travel (g.path _ _ occ)).2.2.2.2.2
    · rw [if_neg pawnNow]
      exact journey_promotion (g.path _ _ occ) pawns pawnNow

#print axioms local_charge
end Chess.Cpp.Deaths
