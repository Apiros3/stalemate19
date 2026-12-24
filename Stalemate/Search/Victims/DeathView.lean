import Stalemate.Search.Victims.DeathWall

/-! Recover the White survivors and their origins directly from the
    decoded target record. The dead men, Black pieces and off-board labels
    cannot influence this view. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor Reconstruct Kind
noncomputable section

def holder (tg : Targets) (s : Sq) : Option Sq :=
  origins.find? fun a => (tg a).any fun t => decide (t.square=s)

def position (tg : Targets) : Pos :=
  { start with board := fun s =>
      ((holder tg s).bind tg).map (fun t => (white,t.kind)) }

def identities (tg : Targets) : Labels :=
  fun s => ⟨(holder tg s).getD s,0,0⟩

structure Same (p : Pos) (l : Labels) (q : Pos) (out : Labels) : Prop where
  board : ∀ s z, p.board s=some (white,z) ↔ q.board s=some (white,z)
  origin : ∀ s z, p.board s=some (white,z) → (l s).origin=(out s).origin

variable {tg : Targets} {p q : Pos} {l out : Labels} {s a : Sq}
  {z : Kind} {u : Man} {lbl : Label} {d : Deaths.Table} {r : Residual}

theorem played_square (j : Journey 5 s u lbl) : s ∈ squares := by
  cases j with
  | @initial s u h =>
    rcases s with ⟨x,y⟩
    rw [mem_squares]
    unfold start at h
    simp only at h
    split at h
    · contradiction
    · split at h <;> first | contradiction | simp only <;> arith
  | moved _ ok => exact (moveData ok).2.1
  | @joint c sh _ _ => cases c <;> cases sh <;> decide

theorem found (ag : Agrees tg q out) (hit : holder tg s=some a) :
    ∃ z, tg a=some ⟨s,z⟩ ∧ q.board s=some (white,z) ∧ (out s).origin=a := by
  unfold holder at hit
  have positive := List.find?_some hit
  have mem := List.mem_of_find?_eq_some hit
  cases e : tg a with
  | none => simp [e] at positive
  | some t =>
    rcases t with ⟨x,z⟩
    simp [e] at positive
    subst x
    exact ⟨z,rfl,(findWhite_info (ag.ends _ mem _ e)).2⟩

theorem exists_holder (ag : Agrees tg q out) (v : Valid 5 q.board out)
    (hit : q.board s=some (white,z)) : holder tg s=some (out s).origin := by
  cases e : holder tg s with
  | none =>
    have no := List.find?_eq_none.mp e _ (in_origins v hit)
    exact False.elim (no (by simp [ag.loc v (played_square (v.path _ _ hit)) hit]))
  | some a =>
    obtain ⟨_,_,_,id⟩ := found ag e
    rw [id]

theorem canonical (ag : Agrees tg q out) (v : Valid 5 q.board out) :
    Same (position tg) (identities tg) q out := by
  have back (x : Sq) (k : Kind) (occ : (position tg).board x=some (white,k)) :
      q.board x=some (white,k) ∧ (identities tg x).origin=(out x).origin := by
    cases e : holder tg x with
    | none => simp [position,e] at occ
    | some i =>
      obtain ⟨z,take,here,id⟩ := found ag e
      simp [position,e,take] at occ
      subst z
      exact ⟨here,by simp [identities,e,id]⟩
  refine ⟨fun x k => ⟨fun o => (back x k o).1,?_⟩,fun x k o => (back x k o).2⟩
  intro o
  simp [position,exists_holder ag v o,ag.loc v (played_square (v.path _ _ o)) o]

theorem white_claim {u : Option Man} (tag : u.map Prod.fst = some white) :
    ∃ k, u = some (white,k) := by
  rcases u with _|⟨c,k⟩
  · contradiction
  · change some c=some white at tag
    cases Option.some.inj tag
    exact ⟨k,rfl⟩

theorem Same.search (v : Same p l q out) (a : Sq) :
    findWhite p l a=findWhite q out a := by
  have pred : (fun s => decide ((l s).origin=a ∧ (p.board s).map Prod.fst = some white)) =
      (fun s => decide ((out s).origin=a ∧ (q.board s).map Prod.fst = some white)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨id,tag⟩
      obtain ⟨k,occ⟩ := white_claim tag
      exact ⟨(v.origin _ _ occ).symm.trans id,by rw [(v.board _ _).mp occ]; rfl⟩
    · rintro ⟨id,tag⟩
      obtain ⟨k,occ⟩ := white_claim tag
      have known := (v.board _ _).mpr occ
      exact ⟨(v.origin _ _ known).trans id,by rw [known]; rfl⟩
  unfold findWhite
  rw [pred]
  cases e : squares.find? (fun x => decide ((out x).origin=a ∧
      (q.board x).map Prod.fst = some white)) with
  | none => rfl
  | some x =>
    have yes := List.find?_some e
    simp only [decide_eq_true_eq] at yes
    have tag := yes.2
    obtain ⟨k,occ⟩ := white_claim tag
    simp [occ,(v.board _ _).mpr occ]

theorem Same.targets (v : Same p l q out) :
    actual p l=actual q out := by
  funext i; rw [actual,actual,v.search]

theorem Same.signature (v : Same p l q out) :
    Reconstruct.signature p l=Reconstruct.signature q out := by
  apply List.map_congr_left
  intro i _
  rw [field_find,field_find,v.search]

theorem Same.guards (v : Same p l q out) (d : Deaths.Table) :
    InitialGuards d p l ↔ InitialGuards d q out := by
  have dest : retainedDestination p l=retainedDestination q out := by
    funext i t
    unfold retainedDestination
    simp only [v.search]
  constructor
  · intro h
    exact ⟨by rw [←dest]; exact h.valid,by rw [←dest]; exact h.distinct,by rw [←dest]; exact h.short⟩
  · intro h
    exact ⟨by rw [dest]; exact h.valid,by rw [dest]; exact h.distinct,by rw [dest]; exact h.short⟩

#print axioms canonical
#print axioms Same.search
end
end Chess.Cpp.Victim
