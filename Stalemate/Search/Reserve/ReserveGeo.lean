import Stalemate.Search.Victims.VictimAudit
/-! Static candidate arcs and blocker sets. The cached table retains a
    fallback function on arbitrary inputs, as in the indexed solver. -/
namespace Chess.Cpp.Victim.Exec.Fast
open Ledger Deaths Survivor Kind

structure Arc where
  target : Sq
  through : List Sq

def moves (a s : Sq) :=
  (squares.filter (attacks (fun _ => none) white (baseKind a.1) s)).map
    (fun t => Arc.mk t (t :: squares.filter (between s t)))

def graph := officers fun a => cache (moves a)
def dests (a s : Sq) := ((graph.run a).run s)

theorem dests_eq (a s : Sq) : dests a s=moves a s := by
  simp only [dests,graph,officers_eq,cache_eq]

def Arc.free (e : Arc) (wall : Sq → Bool) := e.through.all fun u => !wall u
def Fires (wall : Sq → Bool) (edges : List Arc) (t : Sq) :=
  ∃ e ∈ edges, e.target=t ∧ e.free wall=true

theorem legal {a s : Sq} {e : Arc} (h : e ∈ dests a s) : e.target ∈ squares := by
  rw [dests_eq,moves] at h
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp h
  exact (List.mem_filter.mp mem).1

theorem fires_iff {a s t : Sq} {wall : Sq → Bool} (hs : s ∈ squares) :
    Fires wall (dests a s) t ↔ edgeOK (fun _ => wall) a s t := by
  rw [←edge_eq]
  simp only [Fires,dests_eq,moves,edge,decide_eq_true_eq,Bool.and_eq_true,
    List.all_eq_true,Bool.not_eq_true',Bool.or_eq_true]
  constructor
  · rintro ⟨e,mem,eq,free⟩
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨on,att⟩ := List.mem_filter.mp hit
    change x=t at eq; subst t
    simp only [Arc.free,List.all_cons,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
      List.mem_filter] at free
    have h := (mem_squares _).mp hs
    have q := (mem_squares _).mp on
    refine ⟨⟨⟨⟨h.1,h.2,q⟩,free.1⟩,att⟩,?_⟩
    intro i hi
    cases hit : between s x i
    · exact .inl rfl
    · exact .inr (free.2 _ ⟨hi,hit⟩)
  · rintro ⟨⟨⟨⟨_,_,ht⟩,free⟩,att⟩,clear⟩
    refine ⟨_,List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨(mem_squares _).mpr ht,att⟩,rfl⟩,rfl,?_⟩
    simp only [Arc.free,List.all_cons,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
      List.mem_filter]
    exact ⟨free,fun i hi => (clear _ hi.1).resolve_left (by rw [hi.2]; simp)⟩

def solidCells (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :=
  origins.filter fun b => isHome cs tg ex b && !involved cs b

def quickSolid (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :=
  let uncharged := solidCells cs tg ex
  fun a s => uncharged.any fun b => decide (b ≠ a ∧ s=refSquare cs b)

theorem quickSolid_eq (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :
    quickSolid cs tg ex = solid cs tg ex := by
  funext a s
  apply Bool.eq_iff_iff.mpr
  simp only [quickSolid,solidCells,solid,List.any_eq_true,List.mem_filter,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨b,⟨mem,home,off⟩,ne,eq⟩
    exact ⟨b,mem,ne,home,off,eq⟩
  · rintro ⟨b,mem,ne,home,off,eq⟩
    exact ⟨b,⟨mem,home,off⟩,ne,eq⟩

def quickBarriers (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :=
  let regular := quickSolid cs tg ex
  let paired := isHome cs tg ex (4,0)
  fun a s => regular a s ||
    (involved cs a && decide (a≠(4,0) ∧ paired=true ∧ s=refSquare cs (4,0)))

theorem quickBarriers_eq (cs : Option Bool) (tg : Targets) (ex : Sq → Bool) :
    quickBarriers cs tg ex = barriers cs tg ex := by
  rw [quickBarriers,quickSolid_eq]; rfl

#print axioms fires_iff
end Chess.Cpp.Victim.Exec.Fast
