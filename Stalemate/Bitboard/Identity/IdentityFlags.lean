import Stalemate.Bitboard.Identity.IdentityBits
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 900000
set_option maxRecDepth 30000

variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {k : Kind} {m : BitSearch.Move} {t : Chess.Move} {d : Side} {s : Bool}

theorem Aligned.currentRook (h : Aligned r x n v) (keep : n.p.rights d s=true) :
    x.b.pos (rookId (col d) s.toNat)=index (corner d s) ∧
    locate n (corner d s)=some (corner d s) := by
  obtain ⟨id,on,num,idx⟩ := cornerData d s
  have allowed : castleFlag x.b (col d) s.toNat=false := by
    have active : right x.b.flags d s=true := by rw [h.layout.flags,read,keep]
    change (x.b.flags &&& Site.ticket (col d) s.toNat == 0) = false
    rw [beq_eq_false_iff_ne]; exact bne_iff_ne.mp active
  have pos := (h.whole.flags _ _ (side d) (wing s) allowed).2.trans idx.symm
  refine ⟨pos,?_⟩
  rw [←num,h.layout.pos _ id,Memo.locationByte] at pos
  cases e : locate n (corner d s) with
  | none =>
    rw [e] at pos
    have small := square_index_bound on
    change 64=index (corner d s) at pos
    omega
  | some y =>
    rw [e] at pos
    exact congrArg _ (square_index_unique (loc_info e).1 on pos)

theorem Aligned.kingName (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (safe : Site.Safe x.b m x.c) (eq : Matched n m k t) (d : Side) :
    m.id=kingId (col d) ↔ n.p.turn=d ∧ k=.king := by
  have kind : (m.id=4 ∨ m.id=20) ↔ k=.king := by
    have iff := h.whole.king m.id safe.mover
    rw [(h.sourceData ok safe eq).2,Site.roy,decide_eq_true_eq] at iff
    rw [←iff];cases k <;> decide
  have color := safe.color
  rw [h.color] at color
  rw [←kind]
  cases d <;> cases which : n.p.turn <;>
    simp [which,col,kingId] at color ⊢ <;> omega

theorem Aligned.rookName (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (safe : Site.Safe x.b m x.c) (eq : Matched n m k t) (keep : n.p.rights d s=true) :
    m.id=rookId (col d) s.toNat ↔ t.src=corner d s := by
  have pos := (h.currentRook keep).1
  have src := (h.sourceData ok safe eq).1
  obtain ⟨_,on,_,_⟩ := cornerData d s
  constructor
  · intro tag;rw [tag] at src
    exact square_index_unique (moveData ok).1 on (src.symm.trans pos)
  · intro atCorner
    have lim := (Site.castle_bounds (side d) (wing s)).2.2.2.1
    rw [atCorner] at src
    have a : x.b.who (x.b.pos m.id)=m.id := h.whole.ok.back _ safe.mover safe.src
    have z : x.b.who (x.b.pos (rookId (col d) s.toNat))=rookId (col d) s.toNat :=
      h.whole.ok.back _ lim (show x.b.pos (rookId (col d) s.toNat)<64 by
        rw [pos]; exact square_index_bound on)
    rw [src] at a
    rw [pos] at z
    exact a.symm.trans z

theorem Aligned.capturedRook (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (keep : n.p.rights d s=true) :
    m.cap=rookId (col d) s.toNat ↔ t.dst=corner d s := by
  have loc := (h.currentRook keep).2
  obtain ⟨id,_,num,_⟩ := cornerData d s
  rw [←num,eq.cap _ id,loc,Option.some.injEq]
  unfold victim
  split
  · next ep =>
    have facts := ep_facts ok ep
    have dst : t.dst≠corner d s := by
      obtain ⟨_,_,_,occ,_⟩ := loc_info loc
      intro e; rw [←e,facts.2.1] at occ;contradiction
    have rank := facts.2.2.2.2.2.2
    rw [iff_false_intro dst]
    apply iff_false_intro
    intro impossible
    have atRank := congrArg Prod.snd impossible
    cases d <;> simp [corner,back] at atRank <;> omega
  · exact eq_comm

theorem Aligned.flagStep (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (safe : Site.Safe x.b m x.c) (eq : Matched n m k t) (pay : Nat) :
    (x.b.make m pay).flags=rightsDigit (Chess.Cpp.advance r n k t).p := by
  rw [(Edit.make_bytes _ _ _).2,h.layout.flags]
  have low := rightsBound n.p
  apply eq_of_rights (Flags.bound (Flags.bound low _) _) (rightsBound _)
  intro d s
  rw [Flags.remove (Flags.bound low _),Flags.remove low,read,read]
  change (n.p.rights d s && excludes m.id d s && excludes m.cap d s) =
    (n.p.rights d s && decide (¬(n.p.turn=d ∧ k=.king) ∧ t.src≠corner d s ∧ t.dst≠corner d s))
  by_cases keep : n.p.rights d s=true
  · have cap : m.cap≠kingId (col d) := by
      intro e
      have lim := (Site.castle_bounds (side d) (wing s)).1
      have notroy := (safe.taken (by omega)).2.2.1
      rw [e] at notroy
      cases d <;> contradiction
    apply Bool.eq_iff_iff.mpr
    simp only [keep,Bool.and_eq_true,true_and,excludes,decide_eq_true_eq,
      Ne,cap,h.kingName ok safe eq d,h.rookName ok safe eq keep,
      h.capturedRook ok eq keep]
    simp [and_assoc]
  · simp [Bool.eq_false_iff.mpr keep]

#print axioms Aligned.flagStep
end BitSearch.Correct.Physical
