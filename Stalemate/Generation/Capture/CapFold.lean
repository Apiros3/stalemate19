import Stalemate.Search.Victims.DeathFromRow
/-! Erasing the distinction between a promoted rook and a promoted
    queen does not change any input to the missing-victim sweep.
    This is independent of whether the row came from an actual game. -/
namespace Chess.Post.Fold
open Ledger Cpp Cpp.Victim Cpp.Deaths Cpp.Survivor Reconstruct Kind
noncomputable section
attribute [local irreducible] levels prices trySet

def asRook (a : Sq) (z : Kind) := if a.2=1 ∧ z=queen then rook else z

def targets (tg : Targets) : Targets :=
  fun a => (tg a).map fun t => ⟨t.square,asRook a t.kind⟩

def board (q : Pos) (l : Labels) : Pos :=
  {q with board := fun s => (q.board s).map fun u => (u.1,asRook (l s).origin u.2)}

variable {q : Pos} {l : Labels} {a s : Sq} {k : Kind} {tg : Targets}
    {cs : Option Bool} {d : Deaths.Table} {ex : Sq → Bool} {left : Nat} {spare : Int}

theorem pawn_iff (a : Sq) (z : Kind) : asRook a z=pawn ↔ z=pawn := by
  unfold asRook; split
  · next h => simp [h.2]
  · rfl

theorem num (a s : Sq) (z : Kind) : Reconstruct.encode a s (asRook a z)=Reconstruct.encode a s z := by
  unfold asRook; split
  · next h => simp [Reconstruct.encode,h.1,h.2]
  · rfl

theorem find (q : Pos) (l : Labels) (a : Sq) :
    findWhite (board q l) l a=(findWhite q l a).map (fun t => (t.1,asRook a t.2)) := by
  have colour (s : Sq) : ((board q l).board s).map Prod.fst=(q.board s).map Prod.fst := by
    cases hs : q.board s <;> simp [board,hs]
  simp only [findWhite,colour]
  cases e : squares.find? (fun s => decide ((l s).origin=a ∧
      (q.board s).map Prod.fst = some white)) with
  | none => rfl
  | some x =>
    have yes := List.find?_some e
    simp only [decide_eq_true_eq] at yes
    obtain ⟨z,occ⟩ := white_claim yes.2
    simp [board,occ,yes.1]

theorem actual_eq (q : Pos) (l : Labels) : actual (board q l) l=targets (actual q l) := by
  funext a
  rw [actual,find]
  cases h : findWhite q l a <;> simp [targets,actual,h]

theorem sig (q : Pos) (l : Labels) : signature (board q l) l=signature q l := by
  apply List.map_congr_left
  intro i _
  rw [field_find,field_find,find]
  cases findWhite q l i <;> simp [num]

theorem guards (d : Deaths.Table) (q : Pos) (l : Labels) :
    InitialGuards d (board q l) l ↔ InitialGuards d q l := by
  have same : retainedDestination (board q l) l=retainedDestination q l := by
    funext i t
    unfold retainedDestination
    rw [find]
    cases findWhite q l i with
    | none => simp
    | some v => rcases v with ⟨s,z⟩; simp [and_assoc,exists_and_left,pawn_iff]
  constructor
  · intro h
    exact ⟨by rw [←same]; exact h.valid,by rw [←same]; exact h.distinct,by rw [←same]; exact h.short⟩
  · intro h
    exact ⟨by rw [same]; exact h.valid,by rw [same]; exact h.distinct,by rw [same]; exact h.short⟩

theorem home_iff (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) (a : Sq) :
    Home cs (targets tg) ex a ↔ Home cs tg ex a := by
  cases hit : tg a with
  | none => simp [Home,targets,hit]
  | some t => rcases t with ⟨s,z⟩; simp [Home,targets,hit,and_assoc,exists_and_left,pawn_iff]

theorem walls_eq (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :
    walls cs (targets tg) ex=walls cs tg ex := by
  funext a s
  apply Bool.eq_iff_iff.mpr
  simp only [walls,decide_eq_true_eq,fixed,home_iff]

theorem grid_eq (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :
    grid cs (targets tg) ex=grid cs tg ex := by
  have o : obstacles cs (targets tg) ex = obstacles cs tg ex := by
    funext a s
    apply Bool.eq_iff_iff.mpr
    simp only [obstacles,walls_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,home_iff]
  rw [grid,grid,o]

theorem tables_eq (cs : Option Bool) (tg : Targets) :
    cppPaths.paths cs (targets tg)=cppPaths.paths cs tg := by
  funext e
  simp only [cppPaths,walls_eq]

theorem named (d : Deaths.Table) (ex : Sq → Bool) (tg : Targets) :
    namedCost d ex (targets tg)=namedCost d ex tg := by
  funext a
  cases e : tg a <;> simp [namedCost,chargeOnce,targets,e,pawn_iff]

theorem bill (d : Deaths.Table) (ex : Sq → Bool) (tg : Targets) :
    survivorBill d ex (targets tg)=survivorBill d ex tg := by
  rw [survivorBill,survivorBill,named]

theorem forced_eq (cs : Option Bool) (tg : Targets) :
    forcedHome cs (targets tg)=forcedHome cs tg := by
  funext a
  cases e : tg a <;> simp [forcedHome,targets,e]

theorem optional_eq (cs : Option Bool) (tg : Targets) :
    Survivor.optional cs (targets tg)=Survivor.optional cs tg := by
  funext a
  cases e : tg a <;> simp [Survivor.optional,targets,e]

theorem missing_eq (tg : Targets) : missing (targets tg)=missing tg := by
  funext a
  cases e : tg a <;> simp [missing,targets,e,pawn_iff]

theorem stationary_eq (tg : Targets) (spare : Int) :
    stationary (targets tg) spare=stationary tg spare := by
  funext a
  cases e : tg a <;> simp [stationary,targets,e,pawn_iff]

theorem scan_order (tg : Targets) : scanOrder (targets tg)=scanOrder tg := by
  unfold scanOrder
  congr 1
  funext a
  cases e : tg a <;> simp [targets,e,pawn_iff]

theorem charges (cs : Option Bool) (tg : Targets) : charged cs (targets tg)=charged cs tg := by
  funext bits
  simp only [charged,forced_eq]

theorem init (d : Deaths.Table) (tg : Targets) (ex : Sq → Bool) (q : Pos) (l : Labels)
    (left : Nat) :
    initialMask d (targets tg) ex (board q l) l left=initialMask d tg ex q l left := by
  have same : allowance d ex (targets tg) left=allowance d ex tg left := by
    funext a
    simp only [allowance,named]
  simp only [initialMask,same]
  congr 1
  funext s
  cases e : q.board s <;> simp [board,e,pawn_iff]

#print axioms init
end
end Chess.Post.Fold
