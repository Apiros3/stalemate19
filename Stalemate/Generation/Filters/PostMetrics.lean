import Stalemate.Generation.Filters.PostFloor
import Stalemate.Generation.Filters.FilterWeighted

/-! Pointwise strong and light tables. The ordinary pawn cannot leave a
    square of H and remain a pawn. Thus its only possible discount is at
    the last arrival. The shared promotion tag has fixed price 8 or 3. -/
namespace Chess.Post.Tables
open Ledger Kind Cpp Generator.Cpp
variable {δ : Sq → Nat} {strong : Bool} {p : Pos} {k : Kind} {m : Move}
  {l : Labels} {s o : Sq}

def pawnRate (strong : Bool) (δ : Sq → Nat) (file : Nat) (s : Sq) :=
  if δ s=0 then fee strong (pawnD file s) - 1 else fee strong (pawnD file s)

def promo (strong : Bool) := if strong then 8 else 3

def rate (strong : Bool) (δ : Sq → Nat) (s : Sq) (k : Kind) (tag : Tag) :=
  match tag with
  | none => promo strong
  | some o => if k=pawn then pawnRate strong δ o.1 s else value strong δ k o s

def weighted (strong : Bool) (δ : Sq → Nat) : Metric :=
  ⟨rate strong δ,1+strong.toNat,1+strong.toNat,promo strong,
    if strong then Cover.cheap else (fun _ => 0),false⟩

theorem rook_ground (o : Sq) (on : s ∈ squares) (low : s.2≤1) :
    0<ride rook o s := by
  have bound := ride_pos on (by omega) (o:=(0,0)) (by decide) rfl rook
  have other := ride_pos on (by omega) (o:=(7,0)) (by decide) rfl rook
  by_cases side : o.1=0
  · simpa [ride,side] using bound
  simpa [ride,side] using other

theorem rook_castle (high : ∀ t : Sq, 2≤t.2 → δ t=1) (sh : Bool) :
    value strong δ rook o (transit black sh) ≤ value strong δ rook o (corner black sh) := by
  have upper := direct_bound (strong:=strong) δ rook o (transit black sh)
  have plain : ride rook o (transit black sh) ≤ ride rook o (corner black sh) ∧
      ride rook o (transit black sh) ≤ 1 := by
    cases sh <;> by_cases dir : o.1=0 <;> simp [ride,dir] <;> decide
  apply bound_cheapest
  · cases strong <;> simp [direct,fee] at upper ⊢ <;> omega
  intro h mem
  obtain ⟨_,on,low⟩ := spot mem
  have off := high (corner black sh) (by cases sh <;> decide)
  have pos := rook_ground o on low
  cases strong <;> simp [visit,direct,fee,off] at upper ⊢ <;> omega

theorem castle_joint (high : ∀ t : Sq, 2≤t.2 → δ t=1) (sh : Bool) (a : Sq) :
    sheet (weighted strong δ) (transit black sh) rook a ≤
    sheet (weighted strong δ) (corner black sh) rook a := by
  unfold sheet
  cases ticket a rook with
  | none => exact Nat.le_refl _
  | some t => exact rook_castle (o:=t) high sh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem first (on : s ∈ squares) (occ : start.board s=some (black,k)) :
    sheet (weighted strong δ) s k s=0 := by
  have all : (squares.all fun x =>
    match start.board x with
    | some (false,z) => decide (ticket x z=some (mirrorSq x) ∧
        (if z=pawn then pawnD x.1 x else ride z (mirrorSq x) x)=0)
    | _ => true)=true := by decide +kernel
  have hit := List.all_eq_true.mp all s on
  rw [occ] at hit
  simp only [black,decide_eq_true_eq] at hit
  simp only [sheet,weighted,rate,hit.1]
  by_cases isPawn : k=pawn
  · have zero : pawnD s.1 s=0 := by simpa [isPawn] using hit.2
    simp [isPawn,pawnRate,mirrorSq,zero,fee]
  · have zero : ride k (mirrorSq s) s=0 := by simpa [isPawn] using hit.2
    rw [if_neg isPawn]
    have bound := direct_bound (strong:=strong) δ k (mirrorSq s) s
    simp [direct,fee,zero] at bound
    exact bound

theorem pawn_move (high : ∀ t : Sq, 2≤t.2 → δ t=1)
    (ok : allowed p pawn m=true) (side : p.turn=black)
    (normal : m.dst.2≠0) (x : Nat) :
    pawnRate strong δ x m.dst ≤ pawnRate strong δ x m.src + δ m.dst + strong.toNat := by
  have push := pushes ok side
  have off := high m.src (by omega)
  have step := pawn_step ok side x
  by_cases z : δ m.dst=0 <;> cases strong <;>
    simp [pawnRate,fee,z,off] <;> omega

theorem pawn_promotes (ok : allowed p pawn m=true) (side : p.turn=black)
    (dest : m.dst.2=0) (x : Nat) :
    promo strong ≤ pawnRate strong δ x m.src + δ m.dst + strong.toNat := by
  have push := pushes ok side
  have rank : m.src.2=1 := by omega
  have far : 4≤pawnD x m.src := by simp only [pawnD,rank]; split <;> (try split) <;> omega
  by_cases z : δ m.src=0 <;> cases strong <;>
    simp [promo,pawnRate,fee,z] <;> omega

theorem legal_move (high : ∀ t : Sq, 2≤t.2 → δ t=1) (v : Ledger.Valid 5 p.board l)
    (ok : allowed p k m=true) (side : p.turn=black) :
    sheet (weighted strong δ) m.dst (bornKind p k m) (l m.src).origin ≤
      sheet (weighted strong δ) m.src k (l m.src).origin + δ m.dst + strong.toNat := by
  have occ := (moveData ok).2.2.1
  rw [side] at occ
  have j := v.path _ _ occ
  by_cases isPawn : k=pawn
  · subst k
    have origin := pawn_origin j rfl
    have low : (mirrorSq (l m.src).origin).2=1 := by simp [mirrorSq,flipRank,origin]
    by_cases last : m.dst.2=0
    · have y : promotes p.turn pawn m.dst=true := by simp [promotes,side,back,black,last]
      have a := ok
      simp only [allowed,Bool.and_eq_true,if_pos y,decide_eq_true_eq] at a
      have ne := a.1.1.2.1
      simpa [sheet,weighted,rate,ticket,bornKind,y,low,ne,mirrorSq,origin,flipRank] using
        (pawn_promotes (strong:=strong) (δ:=δ) ok side last (l m.src).origin.1)
    · have no : promotes p.turn pawn m.dst=false := by simp [promotes,side,back,black,last]
      simpa [sheet,weighted,rate,ticket,bornKind,no,mirrorSq] using
        (pawn_move (strong:=strong) high ok side last (l m.src).origin.1)
  have same : bornKind p k m=k := by simp [bornKind,promotes,isPawn]
  rw [same]
  by_cases promoted : (mirrorSq (l m.src).origin).2=1
  · simp [sheet,ticket,weighted,rate,promoted,isPawn]; omega
  simp only [sheet,ticket,weighted,rate,promoted,false_and,if_false,if_neg isPawn]
  by_cases castle : isCastle k m=true
  · exact castle_step _ ok side castle high
  exact officer_step _ (reverse_step ok isPawn castle) ((mirror_mem _).mpr (origin_on j)) high

theorem edges (strong : Bool) (cs : Option Bool) (tg : Targets) :
    Edges strong (discount cs tg) (sheet (weighted strong (discount cs tg).death)) :=
  ⟨fun _ on _ occ => first on occ,
   fun _ _ _ _ v ok side => legal_move (fun _ h => discount_high h) v ok side,
   castle_joint (fun _ h => discount_high h),
   fun _ h => discount_high h,
   fun t => by simp only [discount]; split <;> decide⟩

#print axioms edges
end Chess.Post.Tables
