import Stalemate.Bounds.Opening.Tight
import Stalemate.Bounds.Opening.Guard
namespace Chess
open Kind

def Low (p : Pos) (m : Move) : Prop :=
  m.dst.2 ≤ 3 ∧ (p.turn=black → m.dst.2=1 ∨ m.dst.2=2)

private theorem keep_screen {p : Pos} {k : Kind} {m : Move} {x r : Nat}
    (ok : allowed p k m = true) (low : Low p m)
    (h₁ : 4 ≤ r) (h₂ : r ≤ 6) (man : p.board (x,r) = some (black,pawn)) :
    (after p k m).board (x,r) = some (black,pawn) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  have ps := ok.1.2
  have srcNe : (x,r) ≠ m.src := by
    intro eq
    rw [←eq,man] at src
    simp only [Option.some.injEq,Prod.mk.injEq] at src
    have rank := low.2 src.1.symm
    simp only [←src.1,←src.2,←eq,pseudo,pawnOK,nextRank,black,front,home,if_true,
      Bool.false_eq_true,if_false] at ps
    split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> omega
  have dstNe : (x,r) ≠ m.dst := fun h => by have : r=m.dst.2 := congrArg Prod.snd h; have := low.1; omega
  have castleNe : r ≠ back p.turn := by unfold back; split <;> omega
  have epNe : takeEP p k m = true → r ≠ m.src.2 := by
    intro ep
    obtain ⟨hk,_,_,diff,er⟩ := of_decide_eq_true ep
    simp only [hk,pseudo,if_true,pawnOK,if_neg diff,Bool.and_eq_true] at ps
    have forward := ps.1.1
    have := low.1
    cases e : p.turn <;> simp [e,nextRank] at er forward <;> omega
  simp only [after]
  split
  · simp [shift,corner,transit,castleNe,dstNe,srcNe,man]
  · split
    · rename_i ep
      simp [epNe ep,shift,dstNe,srcNe,man]
    · simp [shift,dstNe,srcNe,man]

private theorem rook_held {p : Pos} {k : Kind} {m : Move} (guarded : Guard p)
    (ok : allowed p k m = true) (low : Low p m) (blackMove : p.turn = black) : k ≠ rook := by
  intro h
  subst k
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  rw [blackMove] at src
  have castle := guarded.rooks m.src ((mem_squares _).mpr ok.1.1.1.1.1.1) src
  have file : m.src.1=0 ∨ m.src.1=7 := by rcases castle with h|h <;> simp [h]
  have rank : m.src.2=7 := by rcases castle with h|h <;> simp [h]
  obtain ⟨r,h₁,h₂,pawnHere⟩ := guarded.screens _ file
  have ps := ok.1.2
  simp [pseudo,isCastle,attacks,orth] at ps
  have dst := low.1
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

private theorem remains_vacant {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true) :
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

theorem guard_step {p : Pos} {k : Kind} {m : Move} (guarded : Guard p)
    (ok : allowed p k m = true) (low : Low p m) : Guard (after p k m) := by
  have noBlackCastle : p.turn=black → isCastle k m ≠ true := by
    intro turn castle
    have hk := of_decide_eq_true ((Bool.and_eq_true ..).mp castle).1
    have h := ok
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
    have ps := h.1.2
    have np : k ≠ pawn := by simp [hk]
    simp only [pseudo,if_neg np,castle,if_true,castleOK,Bool.and_eq_true,decide_eq_true_eq] at ps
    have dest := ps.1.1.1.1.1.2
    have lowR := low.1
    simp [dest,turn,back,black] at lowR
  have noProm : p.turn=black → promotes p.turn k m.dst ≠ true := by
    intro turn
    have rank := low.2 turn
    simp [promotes,turn,black,back]
    omega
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
  · intro x edge
    obtain ⟨r,h₁,h₂,man⟩ := guarded.screens _ edge
    exact ⟨r,h₁,h₂,keep_screen ok low h₁ h₂ man⟩
  · intro a ha occ
    rcases origin a rook occ with old|⟨turn,_,eq⟩
    · exact guarded.rooks _ ha old
    · exact (rook_held guarded ok low turn eq.symm).elim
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
        exact (remains_vacant ok occ).elim
      · exact eq
    · refine ⟨u,?_⟩
      intro a ha occ
      rcases origin a queen occ with old|⟨turn,_,eq⟩
      · exact un a ha old
      · exact (q ⟨turn,eq.symm⟩).elim
  · intro a ha z occ slide
    rcases origin a z occ with old|⟨turn,eq,_⟩
    · exact guarded.sliders _ ha z old slide
    · rw [eq]; exact .inr (low.2 turn)
end Chess
