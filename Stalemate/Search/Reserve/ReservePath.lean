import Stalemate.Search.Reserve.ReserveStep
/-! Identify one complete queue iteration with one level of the reference
    graph, including start positions outside the board. -/
namespace Chess.Cpp.Victim.Exec.Fast
open Ledger Deaths Survivor
attribute [local irreducible] levels

def seed (src : Sq) : Queue :=
  let d := Queue.mk (Array.replicate 64 99) []
  if inside src then put 0 d src else d

def advance (a : Sq) (wall : Sq → Bool) (n : Nat) (d : Queue) :=
  block a wall (n+1) d.fresh ⟨d.dist,[]⟩

def layers (src a : Sq) (wall : Sq → Bool) : Nat → Queue
  | 0 => seed src
  | n+1 => advance a wall n (layers src a wall n)

noncomputable def dist (src a : Sq) (wall : Sq → Bool) := levels src (edgeOK (fun _ => wall) a)

structure Correct (src a : Sq) (wall : Sq → Bool) (n : Nat) (d : Queue) : Prop where
  width : d.dist.size=64
  frontier : ∀ t, t∈d.fresh ↔ t∈squares ∧ dist src a wall n t=n
  value : ∀ t∈squares, d.atSq t=dist src a wall n t

variable {src a : Sq} {wall : Sq → Bool} {d : Queue} {n : Nat}

theorem seed_ok : Correct src a wall 0 (seed src) := by
  let d : Queue := ⟨Array.replicate 64 99,[]⟩
  have w : d.dist.size = 64 := by simp [d]
  have old (s : Sq) (hs : s∈squares) : d.atSq s=99 := by
    simp [Queue.atSq,d,Array.getElem?_replicate,square_lt hs]
  have cond : inside src=true ↔ src∈squares := by simp [inside,mem_squares]
  change Correct src a wall 0 (if inside src then put 0 d src else d)
  split
  · next yes =>
    have on := cond.mp yes
    have hit := put_ok (cost:=0) w on
    refine ⟨hit.width,fun t => ?_,fun t ht => ?_⟩
    · rw [hit.fresh,dist,levels]; by_cases eq : src=t
      · subst t; simp [on,old _ on,show d.fresh=[] from rfl]
      · simp [Ne.symm eq,eq,d]
    · rw [hit.values _ ht,old _ ht,dist,levels]
      by_cases eq : src=t <;> simp [eq,eq_comm]
  · next no =>
    have off := mt cond.mpr no
    refine ⟨w,fun t => ?_,fun t ht => ?_⟩
    · rw [dist,levels]; by_cases same : src=t
      · subst t; simp [d,off]
      · simp [d,Ne.symm same]
    · rw [dist,levels,old t ht,if_neg (show ¬t=src from fun e => off (e ▸ ht))]

theorem advance_ok (h : Correct src a wall n d) (lim : n < 9) :
    Correct src a wall (n+1) (advance a wall n d) := by
  have on : d.fresh ⊆ squares := fun _ mem => ((h.frontier _).mp mem).1
  have hit := block_ok (a:=a) (wall:=wall) (d:=⟨d.dist,[]⟩) h.width on
    (show n+1≠99 by omega)
  let aim := fun t => ∃ s∈squares, dist src a wall n s=n ∧ edgeOK (fun _ => wall) a s t
  have next (t) : (∃ s∈d.fresh,edgeOK (fun _ => wall) a s t) ↔ aim t := by
    simp only [aim,h.frontier,and_assoc]
  letI (t : Sq) : Decidable (aim t) := by unfold aim; infer_instance
  have step (t) : dist src a wall (n+1) t =
      (if dist src a wall n t ≠ 99 then dist src a wall n t
       else if aim t then n+1 else 99) := by
    unfold aim dist; rw [levels]
  refine ⟨hit.width,fun t => ?_,fun t ht => ?_⟩
  · rw [advance,hit.fresh,next]
    change (t ∈ ([] : List Sq) ∨ (t ∈ squares ∧ d.atSq t = 99 ∧ aim t)) ↔ _
    by_cases ht : t ∈ squares
    · have le : dist src a wall n t=99 ∨ dist src a wall n t ≤ n := range_level .. 
      rw [h.value t ht,step]
      by_cases one : dist src a wall n t=99
      · by_cases u : aim t <;> simp [one,u,ht] <;> omega
      · have neq : dist src a wall n t ≠ n+1 := by omega
        simp [one,ht,neq]
    · simp [ht]
  · rw [advance,hit.values _ ht,next]
    change (d.atSq t=_ ∧ (d.atSq t≠99 ∨ ¬aim t)) ∨ (d.atSq t=99 ∧ aim t ∧ _)
    rw [h.value t ht,step]
    by_cases one : dist src a wall n t=99 <;> by_cases u : aim t <;> simp [one,u]

theorem layers_ok (lim : n≤9) : Correct src a wall n (layers src a wall n) := by
  induction n with
  | zero => exact seed_ok
  | succ n ih =>
    rw [layers]
    exact advance_ok (ih (by omega)) lim

@[noinline] def distances (src a : Sq) (cell : Box Bool) :=
  let d := layers src a cell.run 9
  Box.mk fun t => if inside t then d.atSq t else (officerPaths src a cell).run t

theorem distances_eq (src a : Sq) (cell : Box Bool) :
    (distances src a cell).run = (officerPaths src a cell).run := by
  funext t
  unfold distances; dsimp only
  split
  · next on =>
    have ht : t∈squares := (mem_squares _).mpr (of_decide_eq_true on)
    rw [(layers_ok (by decide : 9≤9)).value t ht,officerPaths,waves_eq]; rfl
  · rfl
#print axioms distances_eq
end Chess.Cpp.Victim.Exec.Fast
