import Stalemate.Generation.Filters.FilterFiles
import Stalemate.Generation.Filters.PostRates
/-! The matching test only needs the occupied squares, the White king
    and the unpromoted White pawns. None depend on the queen retry. -/
namespace Chess.Post.Match
open Ledger Kind Cpp Endpoint Generator.Cpp Reconstruct
variable {q : Pos} {l : Labels} {row : Raw} {n : Nat} {cs : Option Bool}
  {st : GState} {sub : List Sq} {o s : Sq}

def silhouette (t : Target) := (t.square,decide (t.kind=pawn))

theorem same_code {v : Int} (lo : 64≤v) (hi : v<128) :
    (decodeTarget o v).map silhouette=(decodeTarget o (v+192)).map silhouette := by
  have tag : v.toNat/64=1 := by omega
  have up : (v+192).toNat/64=4 := by omega
  have loc : decodeSq v.toNat = decodeSq (v+192).toNat := by
    apply Prod.ext <;> simp only [decodeSq] <;> omega
  simp [decodeTarget,show ¬v<0 by omega,show ¬v+192<0 by omega,tag,up,loc,silhouette]

theorem view (pr : Printed n st sub cs q l row) (v : Ledger.Valid 5 q.board l)
    (ho : o∈origins) :
    (rowTargets row o).map silhouette=(actual q l o).map silhouette := by
  rw [rowTargets,getF,raw_field pr.ids ho,Option.getD_some,←decode_correct v o,corrected]
  split
  · next h => exact same_code (queen_data h).2.1.1 (queen_data h).2.1.2
  · rfl

def seated (row : Raw) (s : Sq) :=
  ∃ o∈origins, ∃ b, (rowTargets row o).map silhouette=some (s,b)

def pawnSeat (row : Raw) (s : Sq) :=
  ∃ o∈origins, (rowTargets row o).map silhouette=some (s,true)

theorem present_iff {b : Bool} (pr : Printed n st sub cs q l row) (v : Ledger.Valid 5 q.board l) :
    (∃ o∈origins, (rowTargets row o).map silhouette=some (s,b)) ↔
      ∃ z, q.board s=some (white,z) ∧ decide (z=pawn)=b := by
  constructor
  · rintro ⟨o,ho,hit⟩
    rw [view pr v ho,actual] at hit
    cases e : findWhite q l o with
    | none => simp [e] at hit
    | some pair =>
      obtain ⟨a,k⟩ := pair
      rw [e] at hit
      change some (a,decide (k=pawn)) = some (s,b) at hit
      have pieces := Prod.mk.inj (Option.some.inj hit)
      rw [←pieces.1]
      exact ⟨k,(findWhite_info e).2.1,pieces.2⟩
  · rintro ⟨z,occ,rfl⟩
    have mem := in_origins v occ
    refine ⟨_,mem,?_⟩
    rw [view pr v mem,actual,findWhite_exact v (Victim.played_square (v.path _ _ occ)) occ]
    rfl

theorem pawn_iff (pr : Printed n st sub cs q l row) (v : Ledger.Valid 5 q.board l) :
    pawnSeat row s ↔ q.board s=some (white,pawn) := by
  rw [pawnSeat,present_iff pr v]; simp

theorem seated_iff (pr : Printed n st sub cs q l row) (v : Ledger.Valid 5 q.board l) :
    seated row s ↔ Friendly q s := by
  constructor
  · rintro ⟨o,ho,b,h⟩
    obtain ⟨z,occ,_⟩ := (present_iff pr v).mp ⟨_,ho,h⟩
    exact ⟨z,occ⟩
  · rintro ⟨z,occ⟩
    obtain ⟨o,ho,hit⟩ := (present_iff pr v (s:=s) (b:=decide (z=pawn))).mpr ⟨_,occ,rfl⟩
    exact ⟨_,ho,_,hit⟩

def kingSeat (row : Raw) := (((rowTargets row (4,0)).map silhouette).getD ((0,0),false)).1

theorem king_eq (pr : Printed n st sub cs q l row) (v : Ledger.Valid 5 q.board l)
    (term : Terminal q) : kingSeat row=q.royal white := by
  have a := findWhite_exact v (term.bounds white) (term.royals white)
  rw [royal_origin v term] at a
  rw [kingSeat,view pr v (by decide : (4,0)∈origins),actual,a]
  rfl

def input (row : Raw) : Cover.Input :=
  ⟨kingSeat row,seated row,(· ∈ pinList row),(· ∈ blockList row),
    fun _ => by unfold seated; infer_instance,
    fun _ => inferInstance,fun _ => inferInstance,
    Cover.finitePins (· ∈ pinList row) (pinList row) (fun _ h => h)⟩

/-- Only the four geometric fields matter. Each decision procedure is
    unique by proof irrelevance and function extensionality. -/
theorem input_ext {a b : Cover.Input} (k : a.king=b.king) (f : a.friends=b.friends)
    (p : a.pins=b.pins) (c : a.caps=b.caps) : a=b := by
  cases a; cases b
  simp only at k f p c
  subst_vars
  congr 1 <;> apply Subsingleton.elim

theorem input_eq (pr : Printed n st sub cs q l row) (h : ThroughPlans q l cs st sub) :
    input row=atEnd q st sub := by
  have v := Cover.atCall h
  have good := h.actual.ok.valid
  apply input_ext
  · exact king_eq pr good h.actual.mate
  · funext t
    apply propext
    change seated row t ↔ st.occ t
    rw [seated_iff pr good]
    constructor
    · rintro ⟨z,occ⟩
      exact (v.friends t (Victim.played_square (good.path _ _ occ))).mpr ⟨_,occ⟩
    · obtain ⟨node,matchN⟩ := h.ready.witness
      rw [matchN.occ]
      exact node.view.partialOcc _
  · funext t
    exact propext ((pr.pin.2 t).trans (and_iff_right_of_imp (fun x => (v.pins t x).1)))
  · funext t
    exact propext ((pr.blocks.2 t).trans (and_iff_right_of_imp (fun x => (v.caps t x).1)))

def pawnBoard (row : Raw) : Pos :=
  letI : DecidablePred (pawnSeat row) := fun _ => by unfold pawnSeat; infer_instance
  {start with board:=fun t => if pawnSeat row t then some (white,pawn) else none}

theorem forbidden_eq (pr : Printed n st sub cs q l row) (v : Ledger.Valid 5 q.board l) :
    forbidden (input row) (pawnBoard row) = forbidden (input row) q := by
  funext t
  have eq (s : Sq) : (pawnBoard row).board s=some (white,pawn) ↔
      q.board s=some (white,pawn) := by simp [pawnBoard,pawn_iff pr v]
  simp only [forbidden,eq]

#print axioms input_eq
#print axioms forbidden_eq
end Chess.Post.Match
