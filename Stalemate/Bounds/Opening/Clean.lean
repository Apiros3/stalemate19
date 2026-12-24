import Stalemate.Bounds.Opening.GuardStep
namespace Chess
open Kind

def Clean (p : Pos) : Prop :=
  (∀ x, x=0 ∨ x=7 → p.board (x,0) = some (white,rook)) ∧
  (∀ x, x<8 → p.board (x,0) = none ∨ p.board (x,0) = some (white,baseKind x))

/-- A rook leaving a corner cannot reduce the number of ready pawns.
    If it comes down the file, the square it passed was already empty. -/
theorem corner_free {p : Pos} {m : Move} (ok : allowed p rook m = true)
    (wk : p.turn=white) (bs : m.src.2=0) :
    (liveFiles p.board white).length ≤ (liveFiles (after p rook m).board white).length := by
  apply kept_count
  intro x h live
  obtain ⟨occ,empty⟩ := of_decide_eq_true live
  change p.board (x,1) = _ at occ
  change p.board (x,2) = _ at empty
  simp only [allowed,Bool.and_eq_true] at ok
  have land := ok.1.1.1.2
  have ps := ok.1.2
  have nH : (x,1) ≠ m.dst := by
    intro a; simp [canLand,← a,occ,wk] at land
  have nF : (x,2) ≠ m.dst := by
    intro a
    simp [pseudo,isCastle,attacks,orth,bs,← a] at ps
    have mem : (x,1) ∈ squares := (mem_squares _).mpr ⟨List.mem_range.mp h,by simp⟩
    have line : between m.src (x,2) (x,1) = true := by
      simp only [between,decide_eq_true_eq,mid]
      left; exact ⟨ps.2.1,ps.2.1.symm,Or.inl ⟨by omega,by decide⟩⟩
    have blk := (clear_iff ..).mp ps.2.2 _ mem line
    rw [occ] at blk
    contradiction
  have no1 : (x,1) ≠ m.src := fun j => by have : 1=m.src.2 := congrArg Prod.snd j; omega
  apply decide_eq_true
  simp only [home,front,white,if_true]
  rw [ordinary_update p rook m x 1 (by decide), ordinary_update p rook m x 2 (by decide)]
  simp [shift,nH,nF,no1,occ,empty]

theorem clean_move {p : Pos} {m : Move} {k : Kind} (old : Clean p)
    (ok : allowed p k m = true) (dst : m.dst.2 ≠ 0)
    (rookStays : p.turn = white → k = rook → m.src.2 ≠ 0)
    (noCastle : p.turn = white → isCastle k m ≠ true) : Clean (after p k m) := by
  have upd (x : Nat) : (after p k m).board (x,0) =
      if (x,0)=m.src then none else p.board (x,0) := by
    have nd : (x,0) ≠ m.dst := fun h => dst (congrArg Prod.snd h.symm)
    simp only [after]
    split
    · rename_i cs
      have tc : p.turn = black := by
        cases t : p.turn
        · rfl
        · exact (noCastle t cs).elim
      simp [shift,corner,transit,tc,black,back,nd]
    · split
      · rename_i ep
        have ne : 0 ≠ m.src.2 := by
          have r := (of_decide_eq_true ep).2.2.2.2
          split at r <;> omega
        simp [shift,nd,ne]
      · simp [shift,nd]
  constructor
  · intro x hx
    rw [upd]
    split
    · rename_i e
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      have hs := ok.1.1.1.1.2
      rw [←e,old.1 _ hx] at hs
      simp only [Option.some.injEq,Prod.mk.injEq] at hs
      exact (rookStays hs.1.symm hs.2.symm (congrArg Prod.snd e.symm)).elim
    · exact old.1 x hx
  · intro x hx
    rw [upd]
    split
    · exact .inl rfl
    · exact old.2 x hx

theorem clean_king {p : Pos} {m : Move} (old : Clean p)
    (ok : allowed p king m = true) (wk : p.turn=white) (dst : m.dst.2 = 1) :
    Clean (after p king m) := by
  apply clean_move old ok (by omega) (by simp)
  intro _ castle
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,reduceCtorEq,if_false,castle,if_true,castleOK,
    Bool.and_eq_true,decide_eq_true_eq] at ps
  have goal := ps.1.1.1.1.1.2
  rw [goal,wk] at dst
  contradiction

theorem clean_step {p : Pos} {m : Move} {k : Kind} (old : Clean p)
    (ok : allowed p k m = true)
    (drop : (liveFiles (after p k m).board white).length < (liveFiles p.board white).length) :
    Clean (after p k m) := by
  have noDst : m.dst.2 ≠ 0 := by
    intro dest
    apply Nat.not_le.mpr drop
    apply kept_count
    intro x _ live
    obtain ⟨occ,empty⟩ := of_decide_eq_true live
    change p.board (x,1) = _ at occ
    change p.board (x,2) = _ at empty
    have st : (x,1) ≠ m.src := by
      intro h
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      have atSrc := ok.1.1.1.1.2
      rw [←h,occ] at atSrc
      simp only [Option.some.injEq,Prod.mk.injEq] at atSrc
      have ps := ok.1.2
      simp [pseudo,←atSrc.1,←atSrc.2,pawnOK,nextRank,white,front,←h,dest] at ps
    have nd1 : (x,1) ≠ m.dst := fun h => by have : 1=m.dst.2 := congrArg Prod.snd h; omega
    have nd2 : (x,2) ≠ m.dst := fun h => by have : 2=m.dst.2 := congrArg Prod.snd h; omega
    apply decide_eq_true
    simp only [home,front,white,if_true]
    rw [ordinary_update p k m x 1 (by decide), ordinary_update p k m x 2 (by decide)]
    simp [shift,st,nd1,nd2,occ,empty]
  apply clean_move old ok noDst
  · intro wk hk src
    subst k
    exact Nat.not_le.mpr drop (corner_free ok wk src)
  · intro wk castle
    have hk := of_decide_eq_true ((Bool.and_eq_true ..).mp castle).1
    subst k
    simp only [allowed,Bool.and_eq_true] at ok
    have ps := ok.1.2
    simp only [pseudo,reduceCtorEq,if_false,castle,if_true,castleOK,
      Bool.and_eq_true,decide_eq_true_eq] at ps
    have goal := ps.1.1.1.1.1.2
    apply noDst; rw [goal,wk]; rfl
end Chess
