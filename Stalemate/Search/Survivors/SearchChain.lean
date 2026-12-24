import Stalemate.Search.Survivors.EmitRow
import Stalemate.Search.Reference.SearchCheckedData

/-! Combine the C++ survivor budget loop and output record with the
    checked price interface and the restarted recursive search. -/
namespace Chess.Cpp.Survivor
open Ledger Generator.Cpp Reconstruct
variable {q : Pos} {l : Labels} {cs : Option Bool} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {ts : Nat → Deaths.Table}
    {pot : Raw → Potential} {rows : List Raw} {hash : Node → Nat}

/-- Only require the checks for an interpretation with the correct
    labelled men, promotion, mode and endpoint constraints. -/
def Priced (n : Nat) (pot : Raw → Potential) (q : Pos) (l : Labels)
    (cs : Option Bool) (row : Raw) :=
  ∀ x ∈ Cpp.alternatives row, let r := fromInput x (pot x)
    Fits r q l → r.castle=cs → Agrees r.tg q l →
    Nonempty (Supplied r (startAt n) (n/2) q l)

theorem search_hit (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length) (limit : ms.length ≤ n)
    (ready : ReadyRow n ts q l cs st sub)
    (tariff : Priced n pot q l cs (emit n ts q l cs st sub)) (hash : Node → Nat) :
    (MemoDFS.restart pot hash 15 1500000 (emit n ts q l cs st sub) n).found=true := by
  rw [MemoDFS.cpp_restart]
  have firstPos : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have h := ready.gen.through
  obtain ⟨x,mem,fit,mode,e,good⟩ := chooseRow h ready.spec pot
  obtain ⟨a⟩ := tariff x mem fit mode good
  have spare := (h.corrected pl.trace firstPos len h.actual.mate.whiteTurn limit size).2.1
  have spent : (n/2:Nat) ≤ mass 5 .labor q.board l + (fromInput x (pot x)).extra := by
    have v := ready.spec.detour
    rw [e,ready.spec.spare]
    omega
  rw [←mode] at pl
  have data := a.data (c:=startSide n) pl fit (by omega)
  have path := data.safe (c:=startSide n) fit pl (by omega) (by omega)
  apply loop_hit mem
  rcases size with rfl|rfl
  · exact run17_complete fit data.prices pl path spent limit
  · exact run18_complete fit data.prices pl path spent limit

/-- The empty-board reach table and the tables indexed by the returning
    officer mask are supplied by the preprocessing implementation. -/
structure Paths where
  empty : Option Bool → Deaths.Table
  paths : Option Bool → Targets → Nat → Deaths.Table

def ValidPaths (p : Paths) (q : Pos) (l : Labels) (cs : Option Bool) : Prop :=
  PeelInput (p.empty cs) cs q l ∧
  PeelInput (p.paths cs (actual q l) (realMask cs q l)) cs q l

/-- The following hypotheses link a surviving placement to its search path. -/
structure Remaining (n : Nat) (p : Paths) (rows : List Raw) (pot : Raw → Potential)
    (hash : Node → Nat) : Prop where
  filters : ∀ q l cs s sub ms, Plans cs (startAt n) birth ms q l →
    2 ≤ ms.length → ms.length ≤ n →
    InitialGuards (p.empty cs) q l →
    ReadyRow n (p.paths cs (actual q l)) q l cs s sub →
    emit n (p.paths cs (actual q l)) q l cs s sub ∈ rows
  prices : ∀ q l cs s sub, ReadyRow n (p.paths cs (actual q l)) q l cs s sub →
    ∀ row ∈ rows, row=emit n (p.paths cs (actual q l)) q l cs s sub →
      Priced n pot q l cs row
  results : negative n rows pot hash=true

structure Batch (n : Nat) (p : Paths) (rows : List Raw) (pot : Raw → Potential)
    (hash : Node → Nat) : Prop extends Remaining n p rows pot hash where
  reach : ∀ q l cs s sub, Generated n q l cs s sub → ValidPaths p q l cs

theorem Batch.excludes {p : Paths}
    (h : Batch n p rows pot hash) (size : n=17 ∨ n=18) {k : Nat}
    (lo : 2 ≤ k) (hi : k ≤ n) : ¬whiteStuck (startAt n) k := by
  rintro ⟨ms,q,rfl,playOk,turn,mate⟩
  obtain ⟨out,tr⟩ := trace_of_play 5 birth playOk
  obtain ⟨mode,pl⟩ := plans_of_trace tr
  obtain ⟨s,sub,gen,build⟩ := produces size pl playOk lo hi turn mate
  obtain ⟨empty,paths⟩ := h.reach _ _ _ _ _ gen
  have ready := build _ paths
  have mem := h.filters _ _ _ _ _ _ pl lo hi (ready.initial _ empty) ready
  have cert := h.prices _ _ _ _ _ ready _ mem rfl
  have hit := search_hit size pl lo hi ready cert hash
  have no := List.all_eq_true.mp h.results _ mem
  simp [hit] at no

theorem minimum_of_batches {p : Paths} {odd even : List Raw} {u v : Raw → Potential}
    {a b : Node → Nat} (oddOK : Batch 17 p odd u a) (evenOK : Batch 18 p even v b) :
    LeastStalemate 19 := by
  apply window_normalized.mpr
  exact ⟨oddOK.excludes (.inl rfl) (k:=15) (by decide) (by decide),
    evenOK.excludes (.inr rfl) (k:=16) (by decide) (by decide),
    oddOK.excludes (.inl rfl) (k:=17) (by decide) (by decide),
    evenOK.excludes (.inr rfl) (k:=18) (by decide) (by decide)⟩

#print axioms search_hit
#print axioms minimum_of_batches
end Chess.Cpp.Survivor
