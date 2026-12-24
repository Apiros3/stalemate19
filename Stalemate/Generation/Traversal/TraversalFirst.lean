import Stalemate.Constructive.Lists
import Stalemate.Generation.Frames.FrameWalk
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open BitSearch.Fast
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

namespace Sprint

@[inline] def next (u : BitSearch.U) : Option Sq :=
  if u = 0 then none else some (xy (BitSearch.lsb u))

private theorem ord : bitOrder.map index = List.range 64 := by decide +kernel

private theorem ordered : bitOrder.Pairwise (fun a b => index a < index b) := by
  have h : (bitOrder.map index).Pairwise (fun i j => i < j) := by rw [ord]; exact List.finite_pairwise_lt_range
  exact List.pairwise_map.mp h

theorem next_eq (f : Frame) : next f.req = f.first := by
  unfold next Frame.first
  cases eq : bitOrder.find? (fun t => bit f.req (index t)) with
  | none =>
    have vacant : f.req=0 := by
      apply word_ext
      intro j hj
      have mem := List.mem_range.mpr hj
      rw [←ord] at mem
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
      rw [bit_z]
      exact Bool.eq_false_iff.mpr ((List.find?_eq_none.mp eq) s hs)
    rw [if_pos vacant]
  | some t =>
    have mem := List.mem_of_find?_eq_some eq
    have hs := (Groups.mem_bits t).mp mem
    have bound := (mem_squares _).mp hs
    have lt : index t < 64 := by unfold index;omega
    obtain ⟨active,as,bs,split,early⟩ := List.find?_eq_some_iff_append.mp eq
    have lower (j : Nat) (h : j<index t) : bit f.req j=false := by
      have on := List.mem_range.mpr (show j<64 from by omega)
      rw [←ord] at on
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp on
      rw [split,List.mem_append,List.mem_cons] at hs
      rcases hs with seen | rfl | seen
      · simpa using early _ seen
      · omega
      · have ord' := ordered
        rw [split,List.pairwise_append,List.pairwise_cons] at ord'
        have := ord'.2.1.1 s seen
        omega
    obtain ⟨nz,idx,_⟩ := low_step f.req (index t) lt lower active
    rw [if_neg nz,idx]
    congr 1
    unfold xy index
    apply Prod.ext <;> dsimp <;> omega

#print axioms next_eq
end Sprint
end Chess.Generator.Scan.Rapid
