import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.KingGuards
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

def surchargeMove (t : Sq) : Nat := if t.2<7 then 1 else 0
def promote (s : State) (k i t : Sq) (z : Kind) : State :=
  { s with
    occ := fill s.occ t
    req := updateReq s.occ s.req k t z
    caps := fun u => s.caps u ∧ u≠t
    occDec := inferInstance
    reqDec := inferInstance
    capsDec := fun _ => by infer_instance
    w := s.w - surchargeMove t
    dst := fun j => if j=i then encode i t z else s.dst j }

inductive KingEntry (q : Pos) (l : Labels) (cs : Option Bool) (a : State)
    (allDrops : Nat) : State → Prop where
  | ordinary (no : ∀ i, ¬missingSlot q l i) (cuts : KingCuts q l cs a allDrops)
      (ownCount : count (own q) ≤ a.w) (pass : Passes a allDrops) :
      KingEntry q l cs a allDrops a
  | promotion {t i : Sq} {z : Kind} (slot : missingSlot q l i)
      (cuts : KingCuts q l cs a allDrops)
      (on : t ∈ squares) (openT : ¬a.occ t)
      (high : a.r > a.w ∨ a.w=0 → t.2=7)
      (mandated : a.r > a.m → a.req t)
      (extra : surchargeMove t ≤ a.w) (kind : z ∈ [knight,rook,bishop])
      (next : (promote a (q.royal white) i t z).r ≤ min a.a ((a.w:Int)-surchargeMove t)) :
      KingEntry q l cs a allDrops (promote a (q.royal white) i t z)

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {s : State} {i t u : Sq} {z : Kind}

/-- Deciding membership is unique once the underlying mask is fixed. -/
theorem State.ext {a b : State}
    (occ : a.occ=b.occ) (req : a.req=b.req) (maybe : a.maybe=b.maybe) (caps : a.caps=b.caps)
    (act : a.act=b.act) (h : a.h=b.h) (w : a.w=b.w) (d : a.d=b.d) (dst : a.dst=b.dst) :
    a=b := by
  cases a; cases b
  simp only at occ req maybe caps act h w d dst
  subst_vars
  congr 1 <;> apply Subsingleton.elim

theorem ordinaryEntry (b : Prepared q l cs n) (v : Real q l cs allDrops)
    (none : ¬∃ t, promoting q l t) :
    let a := preState q l cs n
    Matches l cs a n ∧ KingEntry q l cs a allDrops a := by
  intro a
  obtain ⟨no,noSlot⟩ := v.noPromo none
  have occ : n.view.occ = before q l cs := by
    funext u; apply propext; rw [stageOcc b v]
    exact or_iff_left (fun g => none ⟨u,g⟩)
  have eq : a = rootState q l cs n (startsAll q l cs) (startsCaps q) := by
    apply State.ext <;> simp [a,preState,rootState,no,occ]
  have f : Matches l cs a n := by
    rw [eq]
    apply startMatches v b _ _ (fun _ h _ => h)
    · rw [occ]; exact fun _ => v.req
    · rw [occ]; exact fun _ c => ⟨c,(v.caps c).2.2.1⟩
  have pass := f.passes v
  have req := pass.req
  have own : count (own q) ≤ a.r := count_mono (fun _ _ h => .inr h)
  exact ⟨f,.ordinary noSlot (earlyCuts b v f (by change a.r ≤ a.m+1; arith))
    (by unfold State.m at req; arith) pass⟩

theorem promotionMatch (b : Prepared q l cs n) (v : Real q l cs allDrops)
    (p : promotion q l t z) :
    let a := preState q l cs n
    Matches l cs (promote a (q.royal white) (l t).origin t (reduced z)) n := by
  intro a
  obtain ⟨cost,_,_,enc⟩ := v.promo p
  let req := updateReq a.occ a.req (q.royal white) t (reduced z)
  let caps := fun u => a.caps u ∧ u≠t
  have occ : n.view.occ = fill a.occ t := by
    funext u; apply propext; rw [stageOcc b v]
    apply or_congr_right
    exact ⟨fun ⟨_,e⟩ => v.unique e p,fun e => e.symm ▸ (show promoting q l t from ⟨z,p⟩)⟩
  have off : (l t).origin ∉ n.active := fun e => by
    have := stageOfficers b _ e; have := p.2.2.1; arith
  have output : (fun j => if j=(l t).origin then encode (l t).origin t (reduced z) else a.dst j) =
      a.dst := by
    funext j; split
    · next e => subst j; exact enc.trans (if_neg off).symm
    · rfl
  have eq : promote a (q.royal white) (l t).origin t (reduced z) = rootState q l cs n req caps := by
    have time : a.w - surchargeMove t=n.spare := by
      simp [a,preState,cost,surchargeMove]
    exact State.ext occ.symm rfl rfl rfl rfl rfl time rfl output
  rw [eq]
  apply startMatches v b
  · intro u h free
    rw [occ] at free
    exact .inl ⟨h,(not_or.mp free).2⟩
  · rw [occ]
    rintro u (⟨old,ne⟩|⟨no,hu,step,openU⟩)
    · obtain ⟨hu,own,free⟩ := v.req old
      exact ⟨hu,own,not_or.mpr ⟨free,ne⟩⟩
    · have partialF : Endpoint.Partial q (fill a.occ t) := by rw [←occ]; exact n.view.partialOcc
      have fallback : ¬MayIgnore (fill a.occ t) (q.royal white) t z := by
        intro pin
        exact no (by rw [reduced,if_neg pin.2.1]; exact pin)
      exact ⟨hu,v.mate.neighbor partialF p.1 hu p.2.1 p.2.2.2 (v.notKing p) fallback
        (reduced_step step),openU⟩
  · rw [occ]
    rintro u ⟨old,ne⟩
    exact ⟨old,not_or.mpr ⟨(v.caps old).2.2.1,ne⟩⟩

theorem makeEntry (b : Prepared q l cs n) (v : Real q l cs allDrops) :
    ∃ s, Matches l cs s n ∧ KingEntry q l cs (preState q l cs n) allDrops s := by
  let a := preState q l cs n
  by_cases yes : ∃ t, promoting q l t
  · obtain ⟨t,z,p⟩ := yes
    obtain ⟨price,slot,kind,_⟩ := v.promo p
    let r := promote a (q.royal white) (l t).origin t (reduced z)
    have f : Matches l cs r n := promotionMatch b v p
    have pass := (f.passes v).req
    have size : r.a = a.a := rfl
    have time : a.w=n.spare+surchargeMove t := by simp [a,preState,price,surchargeMove]
    have slim : r.r ≤ a.m := by
      unfold State.m at pass ⊢
      rw [size,f.money] at pass
      arith
    have relax : a.r ≤ a.m+1 := by
      have old : a.r ≤ r.r+1 := count_remove p.1 _ _ (fun _ h ne => .inl ⟨h,ne⟩)
      arith
    have high : a.r > a.w ∨ a.w=0 → t.2=7 := by
      intro test
      have row := ((mem_squares _).mp p.1).2
      unfold State.m at pass
      rw [f.money] at pass
      have old : a.r ≤ r.r+1 := count_remove p.1 _ _ (fun _ h ne => .inl ⟨h,ne⟩)
      unfold surchargeMove at time; split at time <;> arith
    have force : a.r>a.m → a.req t := by
      intro excess
      apply Decidable.byContradiction; intro no
      have le : a.r ≤ r.r := count_mono (fun u _ h =>
        .inl ⟨h,fun e => no (e ▸ (show a.req u from h))⟩)
      arith
    refine ⟨r,f,.promotion slot (earlyCuts b v f relax) p.1 (v.free p) high force
      (by change surchargeMove t ≤ a.w; arith) kind ?_⟩
    change r.r ≤ min a.a ((a.w:Int)-surchargeMove t)
    unfold State.m at pass; rw [size,f.money] at pass; arith
  · exact ⟨a,ordinaryEntry b v yes⟩

#print axioms makeEntry
end
end Chess.Generator.Cpp
