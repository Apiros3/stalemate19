import Stalemate.Search.Captures.DeathCorridor
namespace Chess.Cpp.Deaths
open Ledger Kind Groups

def played (d : Table) (pending : Option Bool) :=
  if pending.isSome then none else d.mode

def Frozen (mode : Option Bool) (p : Pos) (l : Labels) (a : Sq) :=
  ∃ z, p.board (refSquare mode a)=some (white,z) ∧
    (l (refSquare mode a)).origin=a ∧
    (l (refSquare mode a)).paid=refCost mode a

/-- Every obstacle is an unmoved home man, or the post-castle king
    specifically blocking its own castling rook. No such king is used
    before that pair has castled. -/
def Selected (d : Table) (q : Pos) (out : Labels) :=
  ∀ a ∈ origins, ∀ u ∈ squares, d.obstacle a u=true →
    ∃ b, b≠a ∧ Frozen d.mode q out b ∧ u=refSquare d.mode b ∧
      (involved d.mode b=true → involved d.mode a=true)

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending rem mode : Option Bool} {k z : Kind} {s a : Sq} {m : Move}

theorem played_next (matchup : Aligned d (earlier p k m rem)) (ok : allowed p k m=true)
    (perm : possibleCastle (after p k m) rem=true) :
    advanceCastle (played d (earlier p k m rem)) p k m = played d rem := by
  by_cases yes : p.turn=white ∧ isCastle k m=true
  · have mode := matchup.castle yes.1 yes.2
    rw [castle_last ok yes.1 yes.2 perm]
    simp [played,advanceCastle,yes,mode]
  · simp [advanceCastle,earlier,yes]

theorem sum_reference (sh : Shared mode p l)
    (occ : p.board s=some (white,z)) :
    refCost mode (l s).origin ≤ (l s).paid := by
  by_cases row : (l s).origin.2=0
  · obtain ⟨n,_,pay⟩ := sh _ _ occ row
    arith
  · have ne : (l s).origin≠(4,0) := by intro e;rw [e] at row;contradiction
    cases mode <;> simp [refCost,ne]

theorem Frozen.back (held : Frozen (advanceCastle mode p k m)
      (after p k m) (record 5 p l k m) a)
    (clean : Pristine p l) (ok : allowed p k m=true)
    (prior : Shared mode p l) : Frozen mode p l a := by
  by_cases castle : p.turn=white ∧ isCastle k m=true ∧
      (a=(4,0) ∨ a=corner white (short m))
  · obtain ⟨side,cs,id⟩ := castle
    have right := castle_right ok cs
    rw [side] at right
    rw [prior.none_of_right clean _ right]
    obtain ⟨⟨kingAt,kingTag⟩,rookAt,rookTag⟩ := clean _ right
    rcases id with rfl|rfl
    · exact ⟨king,kingAt,by rw [refSquare,kingTag];rfl,by rw [refSquare,kingTag];rfl⟩
    · exact ⟨rook,rookAt,by rw [refSquare,rookTag];rfl,by rw [refSquare,rookTag];rfl⟩
  have same : refSquare (advanceCastle mode p k m) a=refSquare mode a ∧
      refCost (advanceCastle mode p k m) a=refCost mode a := by
    unfold advanceCastle
    split
    · next yes =>
      have right := castle_right ok yes.2
      rw [yes.1] at right
      have ne : ¬(a=(4,0) ∨ a=corner white (short m)) :=
        fun h => castle ⟨yes.1,yes.2,h⟩
      simp at ne
      rw [prior.none_of_right clean _ right]
      simp [refSquare,refCost,ne.1,ne.2]
    · exact ⟨rfl,rfl⟩
  unfold Frozen at held
  rw [same.1,same.2] at held
  obtain ⟨z,occ,id,paid⟩ := held
  rcases occupied_record (roof:=5) (l:=l) ok occ with
    ⟨old,_,_,tag⟩|⟨_,unit,tag⟩|⟨cs,_,unit,tag⟩
  · rw [tag] at id paid
    exact ⟨_,old,id,paid⟩
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    rw [tag] at id paid
    have own := (moveData ok).2.2.1
    rw [side] at own
    have le := sum_reference prior own
    change (l m.src).origin=a at id
    rw [id] at le
    simp only [Label.add] at paid
    arith
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    rw [tag,side,(castle_unmoved clean ok side cs).2] at id
    exact (castle ⟨side,cs,.inr id.symm⟩).elim

theorem frozen_history (h : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (aligned : Aligned d pending) (share : Shared (played d pending) p l)
    (held : Frozen d.mode q out a) : Frozen (played d pending) p l a := by
  induction h with
  | nil => exact held
  | cons ok tail ih =>
    have you := shared_step g clean share ok
    have same := played_next aligned ok tail.permitted
    rw [same] at you
    have later := ih (valid_step g ok) (pristine_step clean ok)
      (aligned.next ok tail.permitted) you held
    rw [←same] at later
    exact later.back clean ok share

theorem selection (h : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l) (aligned : Aligned d pending)
    (share : Shared (played d pending) p l) (chosen : Selected d q out) :
    Blocked d pending p l := by
  intro s z occ no u hu used
  obtain ⟨b,ne,held,dest,paired⟩ := chosen _ (in_origins g occ) _ hu used
  obtain ⟨y,there,id,_⟩ := frozen_history h g clean aligned share held
  have same : refSquare (played d pending) b=u := by
    rw [dest]
    rcases aligned with rfl|eq
    · rfl
    · rw [eq] at no ⊢
      cases e : d.mode with
      | none => simp [played,e]
      | some sh =>
        have np : involved d.mode b≠true := by
          intro yes
          have hit := paired yes
          rw [hit] at no
          contradiction
        rw [e] at np
        simp [involved] at np
        simp [played,e,refSquare,np.1,np.2]
  rw [same] at there id
  exact ⟨y,there,by rw [id];exact ne⟩

theorem screens (h : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l) (aligned : Aligned d pending)
    (share : Shared (played d pending) p l) (chosen : Selected d q out) :
    Screens d pending p l ms := by
  induction h with
  | nil => exact .nil
  | cons ok tail ih =>
    have you := shared_step g clean share ok
    rw [played_next aligned ok tail.permitted] at you
    exact .cons ok tail.permitted (selection (.cons ok tail) g clean aligned share chosen)
      (ih (valid_step g ok) (pristine_step clean ok)
       (aligned.next ok tail.permitted) you chosen)

theorem initial_screens {c : Side} (h : Plans d.mode {start with turn:=c} birth ms q out)
    (chosen : Selected d q out) : Screens d d.mode {start with turn:=c} birth ms := by
  apply screens h (initial_valid _) pristine_start (.inr rfl) _ chosen
  have zero : played d d.mode=none := by unfold played; cases d.mode <;> rfl
  rw [zero];exact shared_start

#print axioms initial_screens
end Chess.Cpp.Deaths
