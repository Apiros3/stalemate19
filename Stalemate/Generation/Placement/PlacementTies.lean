import Stalemate.Generation.Placement.KingEntry
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {i t u : Sq} {z : Kind}

theorem Real.pawnsAt (v : Real q l cs allDrops) (t : Sq) :
    t ∈ Pawnset.taken (Pawnset.project q l) ↔ isPawn q t := by
  constructor
  · intro h
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨slot,nonneg⟩ := List.mem_filter.mp mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp slot
    have live := of_decide_eq_true nonneg
    have orig : a ∈ origins := List.mem_append_right _ ha
    have row : a.2=1 := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; rfl
    have small : ¬64≤field q l a := by
      intro big; simp [Pawnset.compress,big] at live
    rw [Pawnset.compress,if_neg small] at live ⊢
    obtain ⟨t,on,z,here,eq,same⟩ := Keys.survivor (q:=q) (l:=l) orig
      (by rw [Keys.reading _ _ orig]; exact live)
    rw [Keys.reading _ _ orig] at same
    rw [same]
    subst a
    rw [encoded v.ok.valid on here] at small
    have kind := (code on row z).1.mp (by omega)
    exact ⟨on,kind ▸ here⟩
  · rintro ⟨on,here⟩
    obtain ⟨file,row,_⟩ := journey_pawn_travel (v.ok.valid.path _ _ here)
    have mem : (l t).origin ∈ pawns :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr file,Prod.ext rfl row.symm⟩
    have low := (code on row pawn).1.mpr rfl
    have value : Pawnset.compress (field q l (l t).origin) = encode (l t).origin t pawn := by
      rw [encoded v.ok.valid on here,Pawnset.compress,if_neg (by omega)]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_,mem,value⟩,decide_eq_true (Int.ofNat_nonneg _)⟩,Keys.dest_encode _ _ on⟩

theorem Real.identities (v : Real q l cs allDrops) (hi : i ∈ officers) :
    i ∈ placedOrigins (seed q l cs) l ↔ i=(4,0) ∨ Pawnset.reference cs i (field q l i)=true := by
  have row : i.2=0 := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl
  have orig : i ∈ origins := List.mem_append_left _ hi
  constructor
  · intro old
    obtain ⟨t,ht,⟨_,z,here,why⟩,rfl⟩ := placed_mem.mp old
    rcases why with atK|⟨_,ref⟩|⟨other,_⟩
    · exact .inl ((royal_exclusive v.ok.valid v.mate here).mpr atK)
    · right; rw [Pawnset.reference,encoded v.ok.valid ht here,Keys.dest_encode _ _ ht]
      exact decide_eq_true ⟨Int.ofNat_nonneg _,ref⟩
    · omega
  · rintro (rfl|slot)
    · exact placed_mem.mpr ⟨_,v.mate.bounds white,seed_king v.mate,royal_origin v.ok.valid v.mate⟩
    obtain ⟨live,dest⟩ := of_decide_eq_true slot
    obtain ⟨t,on,z,here,eq,whereAt⟩ := Keys.survivor (q:=q) (l:=l) orig
      (by rw [Keys.reading _ _ orig]; exact live)
    rw [Keys.reading _ _ orig] at whereAt
    subst i
    exact placed_mem.mpr ⟨t,on,⟨on,z,here,.inr (.inl ⟨row,whereAt.symm.trans dest⟩)⟩,rfl⟩

theorem activeBits (v : Real q l cs allDrops) (b : Prepared q l cs n) :
    n.active = Pawnset.activeOfficers cs (field q l) := by
  rw [b.act]
  let live := fun a => decide (a ∉ placedOrigins (seed q l cs) l)
  change ((officers ++ pawns).filter live).filter (fun i => decide (i.2=0)) = _
  have rearranged : ((officers ++ pawns).filter live).filter (fun i => decide (i.2=0)) =
      officers.filter live := by
    have eq : (officers ++ pawns).filter (fun i => decide (i.2=0)) = officers := by decide +kernel
    conv => rhs; rw [←eq]
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr; intro _ _; exact Bool.and_comm ..
  rw [rearranged]
  apply List.filter_congr; intro i hi
  simp [live,Pawnset.undecided,v.identities hi,decide_not,not_or]

theorem Real.fixed (v : Real q l cs allDrops) :
    restingMan q l cs t z ↔ ∃ i ∈ officers, i ≠ (4,0) ∧
      i ∉ Pawnset.activeOfficers cs (field q l) ∧ t=refSquare cs i ∧ z=baseKind i.1 := by
  constructor
  · intro old
    obtain ⟨occ,row,nk,here⟩ := old
    have file := (white_base (v.ok.valid.path _ _ here)).1
    have hi : (l t).origin ∈ officers :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr file,Prod.ext rfl row.symm⟩
    have ne : (l t).origin ≠ (4,0) := by
      intro eq
      have same := (royal_exclusive v.ok.valid v.mate here).mp eq
      rw [same,v.mate.royals] at here
      exact nk (Prod.mk.inj (Option.some.inj here.symm)).2
    have inactive := ((v.identities hi).mp (placed_mem.mpr ⟨_,occ.1,occ,rfl⟩)).resolve_left ne
    exact ⟨_,hi,ne,by simp [Pawnset.activeOfficers,Pawnset.undecided,inactive],
      (v.startAt ⟨occ,row,nk,here⟩).1,(officer_journey (v.ok.valid.path _ _ here) row).2.1⟩
  · rintro ⟨i,hi,ne,off,atT,kind⟩
    have yes : Pawnset.reference cs i (field q l i)=true := by
      simpa [Pawnset.activeOfficers,Pawnset.undecided,hi,ne] using off
    obtain ⟨a,_,occ,rfl⟩ := placed_mem.mp ((v.identities hi).mpr (.inr yes))
    obtain ⟨x,here⟩ := (seed q l cs).partialOcc _ occ
    have row : (l a).origin.2=0 := by obtain ⟨j,_,eq⟩ := List.mem_map.mp hi; rw [←eq]
    have nk : x≠king := by intro e; rw [e] at here; exact ne (king_identity v.ok.valid here)
    have rm : restingMan q l cs a x := ⟨occ,row,nk,here⟩
    rw [atT,←(v.startAt rm).1,kind,←(officer_journey (v.ok.valid.path _ _ here) row).2.1]
    exact rm

#print axioms Real.fixed
#print axioms Real.pawnsAt
#print axioms activeBits
end
end Chess.Generator.Cpp
