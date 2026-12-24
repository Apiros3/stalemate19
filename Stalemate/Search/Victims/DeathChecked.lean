import Stalemate.Search.Victims.DeathFromRow
import Stalemate.Search.Victims.DeathOpener

/-! The remaining archive interface after justifying deaths.h. The
    geometry, fixed walls, price writes and survivor budget all follow
    along the legal play. The numerical audit now takes only a concrete
    row, its proposed task prices and its proposed residual potential. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor Generator.Cpp
noncomputable section
attribute [local irreducible] levels prices trySet

variable {cs : Option Bool} {q : Pos} {l : Labels} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {row x : Raw}
    {pot : Raw → Potential} {rows : List Raw} {hash : Node → Nat}

/-- An explicit inhabitant of the previous Supplied interface, whenever
    both finite tests were used. The final search implication below needs
    only audit, since wall_static proves the wall property directly. -/
def supplied (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (mem : x ∈ Cpp.alternatives row) (ag : Agrees (rowTargets x) q l) (mode : modeOf x=cs)
    (bid : Bids) (num : audit (fromInput x (pot x)) (rowSurface x) bid=true)
    (wall : wallCheck (fromInput x (pot x)) (rowSurface x) (startAt n) (n/2)=true) :
    Supplied (fromInput x (pot x)) (startAt n) (n/2) q l := by
  have valid := h.actual.ok.valid
  refine ⟨rowSurface x,actualGrid cs q l,bid,num,wall,mode.symm,geom _ _ _,
    homes_for_row valid ag,?_⟩
  rw [row_surface mem ag valid mode]
  exact writes_for_row ag
    (result_ok size pl len limit h pr (stationary (actual q l) (getF row 17))).2.2

/-- An impossible base exits before prices are
    built. Correctness proves that branch is never taken on a true play. -/
def RowAudit (pot : Raw → Potential) (x : Raw) : Prop :=
  ((rowCosts x).base:Int) ≤ getF x 17 →
    ∃ bid, audit (fromInput x (pot x)) (rowSurface x) bid=true

def Audited (rows : List Raw) (pot : Raw → Potential) :=
  ∀ row ∈ rows, ∀ x ∈ Cpp.alternatives row, RowAudit pot x

theorem hit (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (check : ∀ x ∈ Cpp.alternatives row, RowAudit pot x) (hash : Node → Nat) :
    (MemoDFS.restart pot hash 15 1500000 row n).found=true := by
  rw [MemoDFS.cpp_restart]
  have firstPos : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨x,mem,fit,mode,e,ag⟩ := chooseRow h pr pot
  have valid := h.actual.ok.valid
  have canon := row_surface mem ag valid mode
  have paid : ((rowCosts x).base:Int) ≤ getF x 17 := by
    rw [row_costs mem ag valid mode,spare_same mem]
    exact (result_ok size pl len limit h pr (fun _ => false)).1
  obtain ⟨bid,num⟩ := check x mem paid
  have fees := fromAudit num
  have path : Corridor (rowSurface x) (startAt n) birth ms := by
    rw [canon]
    exact corridor_ok size pl len limit h pr
  have spare := (h.corrected pl.trace firstPos len h.actual.mate.whiteTurn limit size).2.1
  have spent : (n/2:Nat) ≤ mass 5 .labor q.board l + (fromInput x (pot x)).extra := by
    have v := pr.detour
    rw [e,pr.spare]
    omega
  rw [←mode] at pl
  apply loop_hit mem
  rcases size with rfl|rfl
  · exact run17_complete fit fees pl path spent limit
  · exact run18_complete fit fees pl path spent limit

/-- This is the later-filter hypothesis, shared with SearchChain. -/
def Retains (n : Nat) (rows : List Raw) :=
  ∀ q l cs s sub ms, Plans cs (startAt n) birth ms q l →
    2 ≤ ms.length → ms.length ≤ n →
    InitialGuards (cppPaths.empty cs) q l →
    ReadyRow n (cppPaths.paths cs (actual q l)) q l cs s sub →
    emit n (cppPaths.paths cs (actual q l)) q l cs s sub ∈ rows

structure CheckedFiles (n : Nat) (rows : List Raw) (pot : Raw → Potential)
    (hash : Node → Nat) : Prop where
  filters : Retains n rows
  numbers : Audited rows pot
  results : negative n rows pot hash=true

theorem CheckedFiles.excludes (h : CheckedFiles n rows pot hash)
    (size : n=17 ∨ n=18) {k : Nat} (lo : 2 ≤ k) (hi : k ≤ n) :
    ¬whiteStuck (startAt n) k := by
  rintro ⟨moves,final,rfl,legal,turn,stuck⟩
  obtain ⟨out,mode,s,sub,plans,guards,ready⟩ := candidate_of_play size legal lo hi turn stuck
  have mem := h.filters _ _ _ _ _ _ plans lo hi guards ready
  have yes := hit size plans lo hi ready.gen.through ready.spec (h.numbers _ mem) hash
  have no := List.all_eq_true.mp h.results _ mem
  simp [yes] at no

theorem minimum_of_files {odd even : List Raw} {u v : Raw → Potential}
    {a b : Node → Nat} (oddOK : CheckedFiles 17 odd u a)
    (evenOK : CheckedFiles 18 even v b) : LeastStalemate 19 := by
  apply window_normalized.mpr
  exact ⟨oddOK.excludes (.inl rfl) (k:=15) (by decide) (by decide),
    evenOK.excludes (.inr rfl) (k:=16) (by decide) (by decide),
    oddOK.excludes (.inl rfl) (k:=17) (by decide) (by decide),
    evenOK.excludes (.inr rfl) (k:=18) (by decide) (by decide)⟩

#print axioms supplied
#print axioms hit
#print axioms minimum_of_files
end
end Chess.Cpp.Victim
