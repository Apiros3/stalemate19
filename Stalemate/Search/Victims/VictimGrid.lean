import Stalemate.Search.Victims.DeathChecked

/-! Executable finite counterparts of the breadth-first layers and
    blocker predicates. Every cached function agrees with the original
    at *all* squares. Outside the 64 board squares use the original. -/
namespace Chess.Cpp.Victim.Exec
open Ledger Deaths Survivor Kind
attribute [local irreducible] levels

structure Box (α : Type) where
  run : Sq → α

def cache {α : Type} (f : Sq → α) : Box α :=
  let data := ((List.range 64).map fun i => f (decodeSq i)).toArray
  ⟨fun s => if s.1<8 ∧ s.2<8 then
    match data[index s]? with
    | some y => y
    | none => f s
  else f s⟩

theorem cache_eq {α : Type} (f : Sq → α) : (cache f).run=f := by
  funext s
  unfold cache
  dsimp only
  split
  · next h =>
    have lt : index s<64 := by unfold index; omega
    have eq : decodeSq (index s)=s := by
      apply Prod.ext <;> simp only [decodeSq,index] <;> omega
    simp [List.getElem?_range lt,eq]
  · rfl

def isHome (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) (b : Sq) :=
  decide (b∈origins ∧ lane cs b=false ∧ ex b=false) &&
  (tg b).any fun t => decide (t.square=refSquare cs b ∧ (b.2=1 → t.kind=pawn))

theorem home_eq (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) (b : Sq) :
    isHome cs tg ex b=true ↔ Home cs tg ex b := by
  cases h : tg b with
  | none => simp [Home,isHome,h]
  | some t =>
    rcases t with ⟨s,k⟩
    simp [Home,isHome,h,and_assoc]
    intro _ _ _ _; by_cases r : b.2=1 <;> simp [r]

def solid (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) (a s : Sq) :=
  origins.any fun b =>
    decide (b≠a ∧ isHome cs tg ex b=true ∧ involved cs b=false ∧ s=refSquare cs b)

theorem walls_eq (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :
    solid cs tg ex=walls cs tg ex := by
  funext a s
  apply Bool.eq_iff_iff.mpr
  simp only [solid,walls,List.any_eq_true,decide_eq_true_eq,home_eq,fixed]
  constructor
  · rintro ⟨b,_,ne,h,off,atB⟩; exact ⟨b,ne,⟨h,off⟩,atB⟩
  · rintro ⟨b,ne,⟨h,off⟩,atB⟩; exact ⟨b,h.1,ne,h,off,atB⟩

def barriers (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) (a s : Sq) :=
  solid cs tg ex a s ||
  (involved cs a && decide (a≠(4,0) ∧ isHome cs tg ex (4,0)=true ∧ s=refSquare cs (4,0)))

theorem barrier_eq (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :
    barriers cs tg ex=obstacles cs tg ex := by
  funext a s
  apply Bool.eq_iff_iff.mpr
  simp only [barriers,obstacles,walls_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,home_eq]

def edge (obs : Sq → Sq → Bool) (a s t : Sq) :=
  decide (s.1<8 ∧ s.2<8 ∧ t.1<8 ∧ t.2<8) && !obs a t &&
    attacks (fun _ => none) white (baseKind a.1) s t &&
    squares.all fun u => !between s t u || !obs a u

theorem edge_eq (obs : Sq → Sq → Bool) (a s t : Sq) :
    edge obs a s t=true ↔ edgeOK obs a s t := by
  have officer : baseKind a.1 ≠ pawn := by unfold baseKind; repeat' first | split | decide
  simp only [edge,edgeOK,OfficerStep,mem_squares,officer,true_and,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨x,y,u,v⟩,free⟩,att⟩,clear⟩
    exact ⟨⟨⟨x,y⟩,⟨u,v⟩,officer,att⟩,free,fun i h yes =>
      (clear i h).resolve_left (by rw [yes]; simp)⟩
  · rintro ⟨⟨⟨x,y⟩,⟨u,v⟩,_,att⟩,free,clear⟩
    refine ⟨⟨⟨⟨x,y,u,v⟩,free⟩,att⟩,?_⟩
    intro i hi
    cases off : between s t i
    · exact .inl rfl
    · exact .inr (clear i hi off)

@[noinline] def layer (arcs : Sq → Sq → Bool) (n : Nat) (prior : Box Nat) :=
  let front := squares.filter fun s => decide (prior.run s=n)
  cache fun t => if prior.run t≠99 then prior.run t else
    if front.any (fun s => arcs s t) then n+1 else 99

def waves (startSq : Sq) (arcs : Sq → Sq → Bool) : Nat → Box Nat
  | 0 => ⟨fun s => if s=startSq then 0 else 99⟩
  | n+1 =>
    layer arcs n (waves startSq arcs n)

theorem waves_eq (x : Sq) (obs : Sq → Sq → Bool) (a : Sq) (n : Nat) :
    (waves x (edge obs a) n).run=levels x (edgeOK obs a) n := by
  induction n with
  | zero => funext s; rw [waves,levels]
  | succ n ih =>
    rw [waves,layer,ih,cache_eq]
    funext t
    rw [levels]
    have eq : ((squares.filter fun s => decide (levels x (edgeOK obs a) n s=n)).any
        fun s => edge obs a s t)=true ↔
        ∃ s∈squares, levels x (edgeOK obs a) n s=n ∧ edgeOK obs a s t := by
      simp only [List.any_eq_true,List.mem_filter,decide_eq_true_eq,edge_eq,and_assoc]
    split
    · rfl
    · split
      · next h => rw [if_pos (eq.mp h)]
      · next h => rw [if_neg (mt eq.mpr h)]

def officers {α : Type} (f : Sq → α) : Box α :=
  let data := ((List.range 8).map fun i => f (i,0)).toArray
  ⟨fun s => if s.1<8 ∧ s.2=0 then
    match data[s.1]? with
    | some y => y
    | none => f s
  else f s⟩

theorem officers_eq {α : Type} (f : Sq → α) : (officers f).run=f := by
  funext s
  unfold officers
  dsimp only
  split
  · next h =>
    have eq : (s.1,0)=s := by rw [← h.2]
    simp [List.getElem?_range h.1,eq]
  · rfl

/-- Keep one obstacle array per officer when compiling the edge predicate. -/
@[noinline] def officerPaths (src a : Sq) (cell : Box Bool) :=
  waves src (edge (fun _ => cell.run) a) 9

def bfs (cs : Option Bool) (obs : Sq → Sq → Bool) : Deaths.Table :=
  let saved := officers fun a =>
    let cell := cache (obs a)
    officerPaths (refSquare cs a) a cell
  { mode := cs, obstacle := obs, path := fun a => (saved.run a).run }

theorem bfs_eq (cs : Option Bool) (obs : Sq → Sq → Bool) :
    bfs cs obs=build cs obs := by
  unfold bfs build
  dsimp only
  congr 1
  funext a
  simp only [officers_eq,officerPaths,cache_eq,waves_eq]
  rfl

def victimTable (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) :=
  bfs cs (barriers cs tg extra)

theorem table_eq (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) :
    victimTable cs tg extra=grid cs tg extra := by
  rw [victimTable,bfs_eq,barrier_eq]; rfl

#print axioms table_eq
end Chess.Cpp.Victim.Exec
