import Stalemate.Search.Reference.SearchCost
import Stalemate.Search.Reference.SearchGuard
namespace Chess.Cpp
open Kind Ledger
variable {tg : Targets} {p q : Pos} {l out : Labels} {k : Kind} {m : Move}
  {ms : List Move} {rem : Option Bool} {s a : Sq} {goal : Target}

theorem EndsAt.target (ends : EndsAt tg q out) (ha : a ∈ origins) (req : tg a=some goal) :
    goal.square ∈ squares := (findWhite_info (ends a ha _ req)).1

theorem Alive.back (live : Alive tg (after p k m) (record 5 p l k m))
    (g : Valid 5 p.board l) (ok : allowed p k m=true) : Alive tg p l := by
  intro a ha goal req
  obtain ⟨s,z,atS,typed⟩ := live a ha _ req
  obtain ⟨hs,occ,orig⟩ := findWhite_info atS
  rcases occupied_record (roof:=5) (l:=l) ok occ with
    ⟨old,_,_,tag⟩|⟨_,unit,tag⟩|⟨cs,_,unit,tag⟩
  · rw [tag] at orig
    exact ⟨s,z,(findWhite_iff g).mpr ⟨hs,old,orig⟩,typed⟩
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    have new : z=bornKind p k m := (Prod.mk.inj unit).2
    rw [new] at typed
    rw [tag] at orig
    have own := (moveData ok).2.2.1
    rw [side] at own
    exact ⟨m.src,k,(findWhite_iff g).mpr ⟨(moveData ok).1,own,orig⟩,pre_kind ok typed⟩
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    have new : z=rook := (Prod.mk.inj unit).2
    rw [new] at typed
    rw [tag] at orig
    have own := (castle_info ok cs).2.2.2.1
    rw [side] at own orig
    have hs' : corner white (short m) ∈ squares := by cases short m <;> decide
    exact ⟨_,rook,(findWhite_iff g).mpr ⟨hs',own,orig⟩,typed⟩

theorem Plans.alive (h : Plans rem p l ms q out) (g : Valid 5 p.board l)
    (ends : EndsAt tg q out) : Alive tg p l := by
  induction h with
  | nil => exact ends.alive
  | cons ok _ ih => exact (ih (valid_step g ok) ends).back g ok

theorem mover_after (g : Valid 5 p.board l) (ok : allowed p k m=true)
    (side : p.turn=white) (normal : isCastle k m≠true) :
    findWhite (after p k m) (record 5 p l k m) (l m.src).origin =
    some (m.dst,bornKind p k m) := by
  apply (findWhite_iff (valid_step g ok)).mpr
  refine ⟨(moveData ok).2.1,?_,?_⟩
  · by_cases ep : takeEP p k m=true
    · have ne := Ne.symm (ep_facts ok ep).2.2.2.2.2.1
      simp [after,normal,ep,ne,shift,side,bornKind]
    · simp [after,normal,ep,shift,side,bornKind]
  · simp [record,normal,write,Label.add]

theorem Alive.typed (live : Alive tg (after p k m) (record 5 p l k m))
    (g : Valid 5 p.board l) (ok : allowed p k m=true)
    (side : p.turn=white) (normal : isCastle k m≠true)
    (req : tg (l m.src).origin=some goal) :
    bornKind p k m=pawn ∨ bornKind p k m=goal.kind := by
  have own := (moveData ok).2.2.1
  rw [side] at own
  obtain ⟨_,z,atS,typed⟩ := live _ (in_origins g own) _ req
  rw [mover_after g ok side normal] at atS
  rw [(Prod.mk.inj (Option.some.inj atS)).2]
  exact typed

theorem not_involved (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (side : p.turn=white)
    (perm : possibleCastle (after p k m) rem=true) :
    involved rem (l m.src).origin=false := by
  cases rem with
  | none => rfl
  | some sh =>
    simp only [possibleCastle,after,Bool.and_eq_true,decide_eq_true_eq] at perm
    obtain ⟨⟨ak,lk⟩,ar,lr⟩ := clean sh perm.1
    have own := (moveData ok).2.2.1
    rw [side] at own
    simp only [involved,decide_eq_false_iff_not]
    rintro (hk|hr)
    · have same := g.distinct _ _ _ _ own ak (by rw [lk];exact hk)
      rw [same,ak] at own
      exact perm.2.1 ⟨side,(Prod.mk.inj (Option.some.inj own)).2.symm⟩
    · exact perm.2.2.1 (g.distinct _ _ _ _ own ar (by rw [lr];exact hr))

theorem Alive.victim_ok (live : Alive tg (after p k m) (record 5 p l k m))
    (g : Valid 5 p.board l) (ok : allowed p k m=true)
    (side : p.turn=black) :
    ((p.board (victim p k m)).isNone || (tg (l (victim p k m)).origin).isNone)=true := by
  rcases enemy_only ok with no|⟨unit,hit⟩
  · simp [no]
  have w : (!p.turn)=white := by rw [side];rfl
  rw [w] at hit
  cases req : tg (l (victim p k m)).origin with
  | none => simp
  | some goal =>
    obtain ⟨s,z,atS,_⟩ := live _ (in_origins g hit) _ req
    obtain ⟨_,occ,orig⟩ := findWhite_info atS
    rcases occupied_record (roof:=5) (l:=l) ok occ with
      ⟨old,_,_,tag⟩|⟨_,unit',_⟩|⟨_,_,unit',_⟩
    · rw [tag] at orig
      have same := g.distinct _ _ _ _ old hit orig
      rw [same] at occ
      by_cases ep : takeEP p k m=true
      · have np : isCastle k m≠true := by rw [(ep_facts ok ep).1]; simp [isCastle]
        simp [victim,after,ep,np] at occ
      · simp [victim,after,ep,shift,side,black,white] at occ
        split at occ <;> simp [shift] at occ
        split at occ <;> simp [*] at occ
    · have := (Prod.mk.inj unit').1
      simp [side,black,white] at this
    · have := (Prod.mk.inj unit').1
      simp [side,black,white] at this

#print axioms Plans.alive
#print axioms Alive.victim_ok
end Chess.Cpp
