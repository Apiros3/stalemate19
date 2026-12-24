import Stalemate.Search.Captures.PeelRules
namespace Chess.Cpp.Deaths
open Kind Ledger Groups

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending rem : Option Bool} {k z : Kind} {s a : Sq} {m : Move} {r : Residual}

theorem peel_move (legal : LegalMask d r q out)
    (endGood : Valid 5 q.board out) (cap : mass 5 .labor q.board out ≤ 9)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (side : p.turn=white) (normal : isCastle k m≠true)
    (aligned : Aligned d rem) (share : Shared (played d rem) p l)
    (tracks : Tracks d rem p l) (perm : possibleCastle (after p k m) rem=true)
    (present : Present r q out (after p k m) (record 5 p l k m))
    (tag : out m.dst=(l m.src).add 1 (fee 5 p k m))
    (held : Held r q m.dst (bornKind p k m)) :
    PeelOrdinary d r q out := by
  have own := (moveData ok).2.2.1
  rw [side] at own
  have no := not_involved g clean ok side perm
  have unprom := legal.unpromoted _ _ held
  have budget := legal.budget _ _ held
  have lim := paid_max endGood cap held.1 held.2.2
  simp only [tag,Label.add] at unprom budget lim
  have unpromoted : (l m.src).origin.2=1 → k=pawn :=
    fun row => stays_pawn ok (unprom row)
  obtain ⟨bound,home⟩ := previous_bounds g share tracks own aligned no unpromoted (by arith)
  have same : bornKind p k m=k := by
    rcases (birth_row (in_origins g own)).2 with row|row
    · have np := (officer_journey (g.path _ _ own) row).2.2.1
      simp [bornKind,promotes,np]
    · exact (unprom row).trans (unpromoted row).symm
  obtain ⟨step,cl⟩ := allowed_geometry ok side normal
  have empty (u : Sq) (whereAt : u=m.src ∨ (u ∈ squares ∧ between m.src m.dst u=true)) :
      NoMan r q u := by
    intro y there
    have live := (present _ _ there).1
    rw [vacated ok normal u whereAt cl] at live
    contradiction
  refine ⟨_,_,held,?_,m.src,(moveData ok).1,empty _ (.inl rfl),
    fun u hu hit => empty u (.inr ⟨hu,hit⟩),?_⟩
  · simp only [Active,tag,Label.add]
    arith
  · simp only [tag,Label.add,same]
    split
    · exact home (by arith)
    · exact ⟨step,by arith⟩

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

theorem peel_castle (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (side : p.turn=white) (cs : isCastle k m=true)
    (mode : d.mode=some (short m))
    (present : Present r q out (after p k m) (record 5 p l k m))
    (due : r.castle=true) :
    PeelCastle d r q out := by
  refine ⟨due,?_⟩
  intro s z held
  obtain ⟨next,tag0⟩ := present s z held
  rw [←tag0]
  unfold Active
  rw [←tag0,mode]
  rcases occupied_record (roof:=5) (l:=l) ok next with
    ⟨old,ne,ne',tag⟩|⟨dst,_,tag⟩|⟨_,place,_,tag⟩
  · rw [tag]
    right
    have no := pending_lift (rem:=none) g clean ok old ne ne' rfl
    rw [earlier,if_pos (And.intro side cs)] at no
    refine ⟨no,?_⟩
    rintro ⟨sh,e,hit⟩
    have same := Option.some.inj e
    subst sh
    rcases hit with src|cornerAt|laneAt
    · apply ne
      rw [(castle_info ok cs).2.1,side]
      exact src
    · exact ne' cs (by rw [side];exact cornerAt)
    · rw [empty_at_castle ok side cs laneAt] at old
      contradiction
  · left
    rw [tag,(castle_unmoved clean ok side cs).1,dst,(castle_info ok cs).2.2.1,side]
    simp [involved,refSquare,refCost,Label.add,birth,back,white]
  · left
    rw [tag,place,side,(castle_unmoved clean ok side cs).2]
    cases short m <;>
      simp [involved,refSquare,refCost,Label.add,birth,corner,back,white]

theorem rewind (legal : LegalMask d r q out)
    (endGood : Valid 5 q.board out) (cap : mass 5 .labor q.board out ≤ 9)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (aligned : Aligned d (earlier p k m rem))
    (share : Shared (played d (earlier p k m rem)) p l)
    (tracks : Tracks d (earlier p k m rem) p l) (perm : possibleCastle (after p k m) rem=true)
    (present : Present r q out (after p k m) (record 5 p l k m))
    (stuck : ¬PeelOrdinary d r q out) (wait : ¬PeelCastle d r q out) :
    Present r q out p l := by
  intro s z held
  obtain ⟨next,id⟩ := present _ _ held
  rcases occupied_record (roof:=5) (l:=l) ok next with
    ⟨old,_,_,tag⟩|⟨dst,unit,tag⟩|⟨cs,_,unit,tag⟩
  · exact ⟨old,tag.symm.trans id⟩
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    have typ : z=bornKind p k m := (Prod.mk.inj unit).2
    have eq := id.symm.trans tag
    by_cases cs : isCastle k m=true
    · have mode := aligned.castle side cs
      apply False.elim
      apply wait (peel_castle g clean ok side cs mode present _)
      apply legal.pair s z held
      rw [eq,mode,(castle_unmoved clean ok side cs).1]
      simp [involved,Label.add,birth]
    · have un : earlier p k m rem=rem := by simp [earlier,cs]
      rw [un] at aligned share tracks
      subst s
      rw [typ] at held
      exact (stuck (peel_move legal endGood cap g clean ok side cs aligned share
        tracks perm present eq held)).elim
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    have mode := aligned.castle side cs
    apply False.elim
    apply wait (peel_castle g clean ok side cs mode present _)
    apply legal.pair s z held
    rw [←id,tag,mode,side,(castle_unmoved clean ok side cs).2]
    simp [involved,Label.add,birth]

#print axioms rewind
end Chess.Cpp.Deaths
