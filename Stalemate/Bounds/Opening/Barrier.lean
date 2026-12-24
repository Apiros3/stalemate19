import Stalemate.Bounds.Opening.Clean
import Stalemate.Bounds.Opening.NinePlies
namespace Chess
open Kind

def Screen (p : Pos) (x : Nat) : Prop :=
  ∃ r, 4 ≤ r ∧ r ≤ 6 ∧ p.board (x,r) = some (black,pawn)

def HighPawns (p : Pos) : Prop :=
  ∀ a ∈ squares, p.board a = some (black,pawn) → 4 ≤ a.2

/-- For a rook move to deny the advance of a home pawn, that pawn must
    still be present. We need to keep a pawn screen only on such files. -/
structure Barrier (p : Pos) : Prop where
  high : HighPawns p
  screens : ∀ x, x=0 ∨ x=7 → p.board (x,1) = some (white,pawn) → Screen p x
  rooks : ∀ a ∈ squares, p.board a = some (black,rook) → a=(0,7) ∨ a=(7,7)
  queenOnly : ∃ u, ∀ a ∈ squares, p.board a = some (black,queen) → a=u

theorem to_barrier {p : Pos} (g : Guard p) (h : HighPawns p) : Barrier p :=
  ⟨h,fun x f _ => g.screens x f,g.rooks,g.queenOnly⟩

structure Restricted (p : Pos) (k : Kind) (m : Move) : Prop where
  blackLow : p.turn=black → m.dst.2 ≤ 2
  whiteLow : p.turn=white → m.dst.2 ≤ 3 ∨ (k=rook ∧ m.src.2=0)
  noPawn : p.turn=white → m.dst.2=1 → k ≠ pawn
  blocked : p.turn=black → (m.dst.1=0 ∨ m.dst.1=7) → Screen p m.dst.1

private theorem black_no_pawn {p : Pos} {k : Kind} {m : Move}
    (ok : allowed p k m = true) (high : HighPawns p)
    (low : p.turn=black → m.dst.2 ≤ 2) (turn : p.turn=black) : k ≠ pawn := by
  intro h
  subst k
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  rw [turn] at src
  have rank := high m.src ((mem_squares ..).mpr ok.1.1.1.1.1.1) src
  have dst := low turn
  have ps := ok.1.2
  simp only [pseudo,pawnOK,turn,nextRank,front,black,home,if_true,
    Bool.false_eq_true,if_false] at ps
  split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> omega

theorem high_next {p : Pos} {k : Kind} {m : Move}
    (ok : allowed p k m = true) (high : HighPawns p) (low : p.turn=black → m.dst.2 ≤ 2) :
    HighPawns (after p k m) := by
  intro a mem occ
  rcases new_piece occ with old|⟨turn,eq,kind⟩|⟨_,_,bad⟩
  · exact high _ mem old
  · have k' := black_no_pawn ok high low turn.symm
    simp [promotes,k',Ne.symm k'] at kind
  · contradiction

private theorem screen_next {p : Pos} {k : Kind} {m : Move} {x r : Nat}
    (ok : allowed p k m = true) (high : HighPawns p)
    (low : Restricted p k m)
    (h₁ : 4 ≤ r) (h₂ : r ≤ 6) (man : p.board (x,r) = some (black,pawn))
    (friend : p.board (x,1) = some (white,pawn)) :
    (after p k m).board (x,r) = some (black,pawn) := by
  have noB := black_no_pawn ok high low.blackLow
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  have ps := ok.1.2
  have srcNe : (x,r) ≠ m.src := by
    intro eq
    rw [←eq,man] at src
    simp only [Option.some.injEq,Prod.mk.injEq] at src
    exact noB src.1.symm src.2.symm
  have dstNe : (x,r) ≠ m.dst := by
    intro eq
    have dst : r=m.dst.2 := congrArg Prod.snd eq
    cases turn : p.turn with
    | false => have := low.blackLow turn; omega
    | true =>
      rcases low.whiteLow turn with h | ⟨hk,bs⟩
      · omega
      subst k
      simp [pseudo,isCastle,attacks,orth,bs,←eq,show r≠0 by omega,show 0≠r by omega] at ps
      have lt := ok.1.1.1.1.1.2.1
      rw [←eq] at lt
      have mem : (x,1) ∈ squares := (mem_squares _).mpr ⟨lt,by simp⟩
      have line : between m.src (x,r) (x,1) = true := by
        simp only [between,decide_eq_true_eq,mid]
        left; exact ⟨ps.2.1,ps.2.1.symm,Or.inl ⟨by omega,by omega⟩⟩
      have blk := (clear_iff ..).mp ps.2.2 _ mem line
      rw [friend] at blk
      contradiction
  have castleNe : r ≠ back p.turn := by unfold back; split <;> omega
  have epNe : takeEP p k m = true → r ≠ m.src.2 := by
    intro ep
    obtain ⟨hk,_,_,diff,er⟩ := of_decide_eq_true ep
    cases turn : p.turn with
    | false => exact (noB turn hk).elim
    | true =>
      have lowD : m.dst.2 ≤ 3 := by
        rcases low.whiteLow turn with g|g
        · exact g
        · simp [hk] at g
      simp [hk,pseudo,pawnOK,turn,nextRank,diff] at ps
      omega
  simp only [after]
  split
  · simp [shift,corner,transit,castleNe,dstNe,srcNe,man]
  · split
    · rename_i ep
      simp [epNe ep,shift,dstNe,srcNe,man]
    · simp [shift,dstNe,srcNe,man]

private theorem sealed_rook {p : Pos} {k : Kind} {m : Move} (guarded : Barrier p)
    (ok : allowed p k m = true) (low : Restricted p k m) (blackMove : p.turn = black) : k ≠ rook := by
  intro h
  subst k
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  rw [blackMove] at src
  have castle := guarded.rooks m.src ((mem_squares _).mpr ok.1.1.1.1.1.1) src
  have file : m.src.1=0 ∨ m.src.1=7 := by rcases castle with h|h <;> simp [h]
  have rank : m.src.2=7 := by rcases castle with h|h <;> simp [h]

  have ps := ok.1.2
  simp [pseudo,isCastle,attacks,orth] at ps
  have dst := low.blackLow blackMove
  have same : m.src.1=m.dst.1 := by rcases ps.2.1 with eq|eq <;> omega
  have blocked := low.blocked blackMove (by rw [←same]; exact file)
  rw [←same] at blocked
  obtain ⟨r,h₁,h₂,pawnHere⟩ := blocked
  have hit : between m.src m.dst (m.src.1,r) = true := by
    simp only [between,mid,decide_eq_true_eq]
    left; refine ⟨?_,True.intro,.inr ⟨by omega,by omega⟩⟩
    have u := ps.2.1
    rcases u with eq|eq
    · exact eq
    · omega
  have sq : (m.src.1,r) ∈ squares := (mem_squares _).mpr ⟨by simp; omega, by simp; omega⟩
  have f := (clear_iff ..).mp ps.2.2 _ sq hit
  rw [f] at pawnHere
  contradiction

private theorem queen_removed {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true) :
    (after p k m).board m.src ≠ some (black,queen) := by
  intro occ
  simp only [allowed, Bool.and_eq_true,decide_eq_true_eq] at ok
  have ne : m.src ≠ m.dst := by
    intro eq
    have land := ok.1.1.1.2
    simp [canLand,←eq,ok.1.1.1.1.2] at land
  simp only [after] at occ
  split at occ
  · simp [shift,ne] at occ
  · split at occ
    · simp [shift,ne] at occ
    · simp [shift,ne] at occ

theorem barrier_step {p : Pos} {k : Kind} {m : Move} (guarded : Barrier p)
    (ok : allowed p k m = true) (low : Restricted p k m) : Barrier (after p k m) := by
  have noBlackCastle : p.turn=black → isCastle k m ≠ true := by
    intro turn castle
    have hk := of_decide_eq_true ((Bool.and_eq_true ..).mp castle).1
    have h := ok
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
    have ps := h.1.2
    have np : k ≠ pawn := by simp [hk]
    simp only [pseudo,if_neg np,castle,if_true,castleOK,Bool.and_eq_true,decide_eq_true_eq] at ps
    have dest := ps.1.1.1.1.1.2
    have lowR := low.blackLow turn
    simp [dest,turn,back,black] at lowR
  have noProm : p.turn=black → promotes p.turn k m.dst ≠ true := by
    intro turn
    simp [promotes,black_no_pawn ok guarded.high low.blackLow turn]
  have origin : ∀ a z, (after p k m).board a = some (black,z) →
      p.board a = some (black,z) ∨ (p.turn = black ∧ a=m.dst ∧ z=k) := by
    intro a z occ
    by_cases c : isCastle k m = true
    · have wt : p.turn ≠ black := fun h => noBlackCastle h c

      simp only [after,c,if_true,shift] at occ
      split at occ
      · simp [wt] at occ
      · split at occ
        · contradiction
        · split at occ
          · simp [wt] at occ
          · split at occ
            · contradiction
            · exact .inl occ
    · simp only [after,if_neg c] at occ
      let b := shift p.board m.src m.dst (p.turn, if promotes p.turn k m.dst then m.promote else k)
      have ordinary : b a = some (black,z) := by
        split at occ
        · change (if a=(m.dst.1,m.src.2) then none else b a) = _ at occ
          split at occ
          · contradiction
          · exact occ
        · exact occ
      unfold b shift at ordinary
      split at ordinary
      · rename_i dest
        simp only [Option.some.injEq,Prod.mk.injEq] at ordinary
        exact .inr ⟨ordinary.1,dest,ordinary.2.symm.trans (if_neg (noProm ordinary.1))⟩
      · split at ordinary
        · contradiction
        · exact .inl ordinary
  constructor
  · exact high_next ok guarded.high low.blackLow
  · intro x edge friend
    have old : p.board (x,1) = some (white,pawn) := by
      rcases new_piece friend with h|⟨turn,eq,hk⟩|⟨_,_,bad⟩
      · exact h
      · have rank : m.dst.2=1 := congrArg Prod.snd eq.symm
        have np := low.noPawn turn.symm rank
        simp [promotes,np,Ne.symm np] at hk
      · contradiction
    obtain ⟨r,h₁,h₂,man⟩ := guarded.screens _ edge old
    exact ⟨r,h₁,h₂,screen_next ok guarded.high low h₁ h₂ man old⟩
  · intro a ha occ
    rcases origin a rook occ with old|⟨turn,_,eq⟩
    · exact guarded.rooks _ ha old
    · exact (sealed_rook guarded ok low turn eq.symm).elim
  · obtain ⟨u,un⟩ := guarded.queenOnly
    by_cases q : p.turn=black ∧ k=queen
    · refine ⟨m.dst,?_⟩
      intro a ha occ
      rcases origin a queen occ with old|⟨_,eq,_⟩
      · have h := ok
        simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at h
        have src := h.1.1.1.1.2
        rw [q.1,q.2] at src
        have tie := (un a ha old).trans (un _ ((mem_squares _).mpr h.1.1.1.1.1.1) src).symm
        subst a
        exact (queen_removed ok occ).elim
      · exact eq
    · refine ⟨u,?_⟩
      intro a ha occ
      rcases origin a queen occ with old|⟨turn,_,eq⟩
      · exact un a ha old
      · exact (q ⟨turn,eq.symm⟩).elim
end Chess
