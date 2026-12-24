import Stalemate.Search.Reference.SearchLive
namespace Chess.Cpp
open Kind Ledger
variable {tg : Targets} {p : Pos} {l : Labels} {k : Kind} {m : Move}
  {rem : Option Bool} {s a : Sq} {goal : Target}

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

private theorem stationary (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (perm : possibleCastle (after p k m) rem=true)
    {z : Kind} (old : p.board s=some (white,z)) (ne : s≠m.src)
    (ne' : isCastle k m=true → s≠corner p.turn (short m)) :
    priceAt (earlier p k m rem) (l s).origin s z goal =
      priceAt rem (l s).origin s z goal := by
  unfold earlier
  split
  · next yes =>
    obtain ⟨side,cs⟩ := yes
    have gone := castle_last ok side cs perm
    have clear : lane (some (short m)) s ≠ true := by
      intro hit
      rw [empty_at_castle ok side cs hit] at old
      contradiction
    have no : involved (some (short m)) (l s).origin = false := by
      simp only [involved,decide_eq_false_iff_not]
      obtain ⟨kingTag,rookTag⟩ := castle_unmoved clean ok side cs
      rintro (hk|hr)
      · exact ne (g.distinct _ _ _ _ old (moveData ok).2.2.1 (by rw [kingTag]; exact hk))
      · exact ne' cs (g.distinct _ _ _ _ old (castle_info ok cs).2.2.2.1
          (by rw [side,rookTag];exact hr))
    rw [gone]
    have empty : involved none (l s).origin = false := rfl
    have emptyLane : lane none s=false := rfl
    have cl : lane (some (short m)) s=false := Bool.eq_false_iff.mpr clear
    simp [priceAt,location,surcharge,no,empty,cl,emptyLane]
  · rfl

private theorem king_price (cs : isCastle k m=true) (ok : allowed p k m=true)
    (side : p.turn=white) (clean : Pristine p l)
    (perm : possibleCastle (after p k m) rem=true) :
    priceAt (earlier p k m rem) (l m.src).origin m.src k goal =
      priceAt rem (l m.src).origin m.dst (bornKind p k m) goal := by
  have gone := castle_last ok side cs perm
  have dst := (castle_info ok cs).2.2.1
  rw [side] at dst
  rw [gone,earlier,if_pos ⟨side,cs⟩,(castle_unmoved clean ok side cs).1]
  have no : bornKind p k m=k := by simp [bornKind,promotes,(castle_info ok cs).1]
  rw [no,dst]
  simp [priceAt,location,surcharge,involved,birth,refSquare,white,back,lane]

private theorem rook_price (cs : isCastle k m=true) (ok : allowed p k m=true)
    (side : p.turn=white) (clean : Pristine p l)
    (perm : possibleCastle (after p k m) rem=true) :
    let r := corner p.turn (short m)
    priceAt (earlier p k m rem) (l r).origin r rook goal =
      priceAt rem (l r).origin (transit p.turn (short m)) rook goal := by
  have gone := castle_last ok side cs perm
  simp only [gone,earlier,if_pos (And.intro side cs)]
  rw [side,(castle_unmoved clean ok side cs).2]
  cases short m <;>
    simp [priceAt,location,surcharge,involved,birth,refSquare,white,back,lane,corner]

theorem stable (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (perm : possibleCastle (after p k m) rem=true)
    (live : Alive tg (after p k m) (record 5 p l k m))
    (ha : a ∈ origins) (unmoved : p.turn=white → isCastle k m≠true → a≠(l m.src).origin) :
    contribution tg p l (earlier p k m rem) a =
      contribution tg (after p k m) (record 5 p l k m) rem a := by
  cases req : tg a with
  | none => simp [contribution,req]
  | some goal =>
    obtain ⟨s,z,atS,_⟩ := live a ha _ req
    obtain ⟨hs,occ,orig⟩ := findWhite_info atS
    simp only [contribution,req,atS]
    rcases occupied_record (roof:=5) (l:=l) ok occ with
      ⟨old,ne,ne',tag⟩|⟨dst,unit,tag⟩|⟨cs,sq,unit,tag⟩
    · rw [tag] at orig
      subst a
      rw [findWhite_exact g hs old]
      exact stationary g clean ok perm old ne ne'
    · have side : p.turn=white := (Prod.mk.inj unit).1.symm
      have new : z=bornKind p k m := (Prod.mk.inj unit).2
      rw [tag] at orig
      change (l m.src).origin=a at orig
      have cs : isCastle k m=true := by
        apply Decidable.byContradiction
        intro fail
        exact unmoved side fail orig.symm
      have own := (moveData ok).2.2.1
      rw [side] at own
      rw [←orig,findWhite_exact g (moveData ok).1 own,dst,new]
      exact king_price cs ok side clean perm
    · have side : p.turn=white := (Prod.mk.inj unit).1.symm
      have new : z=rook := (Prod.mk.inj unit).2
      rw [tag] at orig
      change (l (corner p.turn (short m))).origin=a at orig
      have own := (castle_info ok cs).2.2.2.1
      have pos : p.board (corner p.turn (short m))=some (white,rook) := by
        rw [own,side]
      have inside : corner p.turn (short m) ∈ squares := by
        cases p.turn <;> cases short m <;> decide
      rw [←orig,findWhite_exact g inside pos,sq,new]
      exact rook_price cs ok side clean perm

#print axioms stable
end Chess.Cpp
