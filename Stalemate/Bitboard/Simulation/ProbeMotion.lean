import Stalemate.Bitboard.Simulation.ProbeScalar
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1050000
set_option maxRecDepth 30000

variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim} {i s : Sq}
  {b : BitSearch.Board} {k : Kind} {cfg : Config} {m : Chess.Move} {z : Man}

theorem moved (g : Valid 5 n.p.board n.l) (ok : allowed n.p k m=true) :
    let u := Chess.Cpp.advance r n k m
    locate u (n.l m.src).origin = some m.dst ∧
    u.p.board m.dst=some (n.p.turn, if promotes n.p.turn k m.dst then m.promote else k) := by
  let u := Chess.Cpp.advance r n k m
  have yes : u.p.board m.dst=some (n.p.turn, if promotes n.p.turn k m.dst then m.promote else k) ∧
      (u.l m.dst).origin=(n.l m.src).origin := by
    by_cases joint : isCastle k m=true
    · have dst := (castle_info ok joint).2.2.1
      have ne : m.dst ≠ transit n.p.turn (short m) := by
        rw [dst];cases short m <;> simp [transit]
      have dis : m.dst ≠ corner n.p.turn (short m) := by
        rw [dst];cases short m <;> simp [corner]
      simp [u,Chess.Cpp.advance,after,joint,ne,dis,shift,record,write,Label.add]
    · by_cases ep : takeEP n.p k m=true
      · have dis := Ne.symm (ep_facts ok ep).2.2.2.2.2.1
        simp [u,Chess.Cpp.advance,after,joint,ep,dis,shift,record,write,Label.add]
      · simp [u,Chess.Cpp.advance,after,joint,ep,shift,record,write,Label.add]
  exact ⟨loc_at (n:=u) (valid_step g ok) (moveData ok).2.1 yes.1 yes.2,yes.1⟩

theorem joint (g : Valid 5 n.p.board n.l) (ok : allowed n.p k m=true)
    (castle : isCastle k m=true) :
    let u := Chess.Cpp.advance r n k m
    let t := transit n.p.turn (short m)
    locate u (n.l (corner n.p.turn (short m))).origin = some t ∧
    u.p.board t=some (n.p.turn,.rook) := by
  let t := transit n.p.turn (short m)
  have on : t∈squares := by unfold t;cases n.p.turn <;> cases short m <;> decide
  have dst := (castle_info ok castle).2.2.1
  have dis : corner n.p.turn (short m)≠m.dst := by
    rw [dst];cases short m <;> simp [corner]
  let u := Chess.Cpp.advance r n k m
  have occ : u.p.board t=some (n.p.turn,.rook) := by
    simp [u,Chess.Cpp.advance,after,castle,t,shift]
  have org : (u.l t).origin=(n.l (corner n.p.turn (short m))).origin := by
    simp [u,Chess.Cpp.advance,record,castle,t,write,Label.add,dis]
  exact ⟨loc_at (n:=u) (valid_step g ok) on occ org,occ⟩

theorem untouched (ok : allowed n.p k m=true) (occ : n.p.board s=some z)
    (src : s≠m.src) (rook : isCastle k m=true → s≠corner n.p.turn (short m))
    (miss : s≠victim n.p k m) :
    (after n.p k m).board s=some z ∧ record 5 n.p n.l k m s=n.l s := by
  have ne : s≠m.dst := by
    by_cases ep : takeEP n.p k m=true
    · intro eq; rw [eq,(ep_facts ok ep).2.1] at occ;contradiction
    · simpa only [victim,if_neg ep] using miss
  by_cases castle : isCastle k m=true
  · have a : s≠transit n.p.turn (short m) := by
      intro eq; rw [eq,(castle_info ok castle).2.2.2.2] at occ;contradiction
    simp [after,castle,ne,src,rook castle,a,shift,occ,record,write]
  · by_cases ep : takeEP n.p k m=true
    · have a : s≠(m.dst.1,m.src.2) := by simpa [victim,ep] using miss
      simp [after,castle,ne,src,a,ep,shift,occ,record,write]
    · simp [after,castle,ne,src,ep,shift,occ,record,write]

theorem stationary (g : Valid 5 n.p.board n.l) (ok : allowed n.p k m=true)
    (src : (n.l m.src).origin ≠ i)
    (rook : ¬(isCastle k m=true ∧ (n.l (corner n.p.turn (short m))).origin=i)) :
    let u := Chess.Cpp.advance r n k m
    locate u i = (if locate n i = some (victim n.p k m) then none else locate n i) ∧
    (∀ t, locate u i=some t → u.p.board t=n.p.board t) := by
  let u := Chess.Cpp.advance r n k m
  let a := victim n.p k m
  have forward (t : Sq) (old : locate n i=some t) (ne : t≠a) : locate u i=some t ∧
      u.p.board t=n.p.board t := by
    obtain ⟨hs,_,_,occ,org⟩ := loc_info old
    have nm : t≠m.src := fun eq => src (eq ▸ org)
    have nr : isCastle k m=true → t≠corner n.p.turn (short m) :=
      fun c e => rook ⟨c,e ▸ org⟩
    obtain ⟨pos,tag⟩ := untouched (n:=n) ok occ nm nr ne
    exact ⟨loc_at (n:=u) (valid_step g ok) hs pos (by
      change (record 5 n.p n.l k m t).origin=i; rw [tag,org]),pos.trans occ.symm⟩
  have backward (t : Sq) (new : locate u i=some t) :
      locate n i=some t ∧ t≠a ∧ u.p.board t=n.p.board t := by
    obtain ⟨hs,c,z,occ,org⟩ := loc_info new
    change (after n.p k m).board t=some (c,z) at occ
    change (record 5 n.p n.l k m t).origin=i at org
    rcases occupied_record (roof:=5) (l:=n.l) ok occ with
      ⟨before,_,_,same⟩|⟨_,_,same⟩|⟨cast,_,_,same⟩
    · rw [same] at org
      refine ⟨loc_at g hs before org,?_,occ.trans before.symm⟩
      intro dest
      subst t
      rcases enemy_only ok with emptySq|⟨z',yes⟩
      · rw [show n.p.board a = none from emptySq] at before;contradiction
      · have side := (Prod.mk.inj (Option.some.inj (before.symm.trans yes))).1
        have now : (after n.p k m).board a=none ∨
            (after n.p k m).board a=some (n.p.turn,if promotes n.p.turn k m.dst then m.promote else k) := by
          by_cases ep : takeEP n.p k m=true
          · have no : isCastle k m≠true := by simp [isCastle,(ep_facts ok ep).1]
            left;simp [a,victim,ep,after,no]
          · right
            have dst : a=m.dst := by simp [a,victim,ep]
            rw [dst]; exact (moved (r:=r) g ok).2
        rcases now with empty|found
        · rw [empty] at occ; contradiction
        · have side2 := (Prod.mk.inj (Option.some.inj (occ.symm.trans found))).1
          rw [side2] at side;cases ht : n.p.turn <;> rw [ht] at side <;> contradiction
    · rw [same] at org;exact (src org).elim
    · rw [same] at org;exact (rook ⟨cast,org⟩).elim
  refine ⟨?_,fun t e => (backward t e).2.2⟩
  change locate u i = if locate n i=some a then none else locate n i
  cases cur : locate u i with
  | some t =>
    have h := backward t cur
    simp [h.1,h.2.1]
  | none =>
    split
    · rfl
    · next miss =>
      cases old : locate n i with
      | none => rfl
      | some t =>
        have diff : t ≠ a := by intro e;rw [e] at old;exact miss old
        exact (cur.symm.trans (forward t old diff).1)

#print axioms stationary
end BitSearch.Correct.Physical
