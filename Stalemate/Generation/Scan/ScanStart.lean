import Stalemate.Generation.Scan.ScanPieces
import Stalemate.Generation.Pawns.ThroughPlans

/-! The data passed from pawnset to kings and the stationary-officer partition.
    No endpoint position or label function is supplied by the enumerator. -/
namespace Chess.Generator.Scan
open Kind Ledger Endpoint Reconstruct Branch Cpp
structure Seed where
  sh : Bool × Nat
  slots : List Int
  cs : Option Bool
  k : Sq
  act : List Sq

namespace Seed
variable (b : Seed)
def value (i : Sq) := b.slots[i.1]?.getD (-1)
def totalPrice := account b.value (price b.sh.1) pawns
def remain := 9 - b.sh.2 - trip officerDistance b.cs b.k (4,0) king
def p (t : Sq) := t ∈ Pawnset.taken b.slots
def fixed (i : Sq) := i ≠ (4,0) ∧ i ∉ b.act
def home (i : Sq) := refSquare b.cs i
def still (t : Sq) := t=b.k ∨ ∃ i ∈ officers, b.fixed i ∧ t=b.home i
def pk (t : Sq) := b.p t ∨ t=b.k
def occ (t : Sq) := b.still t ∨ b.p t
def demand (u : Sq) :=
  u ∈ squares ∧ ¬b.still u ∧ ∃ i ∈ officers, b.fixed i ∧
    ¬MayIgnore b.still b.k (b.home i) (baseKind i.1) ∧ Nearby (baseKind i.1) (b.home i) u
def maybe (t : Sq) :=
  ∃ i ∈ officers, b.fixed i ∧ t=b.home i ∧ MayIgnore b.still b.k t (baseKind i.1)
def caps (u : Sq) :=
  ¬b.pk u ∧ ∃ t ∈ Pawnset.taken b.slots, u=ahead t ∧
    ¬(Endpoint.Screen b.pk b.k t ∧ t.1≠b.k.1)
def own (u : Sq) :=
  b.caps u ∧ ∃ t ∈ Pawnset.taken b.slots, ¬Endpoint.Screen b.pk b.k t ∧
    u.2=t.2+1 ∧ one t.1 u.1=true
def req (u : Sq) := (b.demand u ∧ ¬b.p u) ∨ b.own u

scoped instance decP : DecidablePred b.p := fun _ => by unfold p; infer_instance
scoped instance decFixed : DecidablePred b.fixed := fun _ => by unfold fixed; infer_instance
scoped instance decStill : DecidablePred b.still := fun _ => by unfold still; infer_instance
scoped instance decPk : DecidablePred b.pk := fun _ => by unfold pk; infer_instance
scoped instance decOcc : DecidablePred b.occ := fun _ => by unfold occ; infer_instance
scoped instance decDemand : DecidablePred b.demand := fun _ => by unfold demand; infer_instance
scoped instance decMaybe : DecidablePred b.maybe := fun _ => by unfold maybe; infer_instance
scoped instance decCaps : DecidablePred b.caps := fun _ => by unfold caps; infer_instance
scoped instance decOwn : DecidablePred b.own := fun _ => by unfold own; infer_instance
scoped instance decReq : DecidablePred b.req := fun _ => by unfold req; infer_instance

def out (i : Sq) : Int :=
  if i ∈ b.act then -1 else
  if i ∈ officers then encode i (if i=(4,0) then b.k else b.home i) (baseKind i.1)
  else if i ∈ pawns then b.value i else -1
def run : Run :=
  ⟨⟨b.occ,b.req,b.maybe,b.caps,b.act,account b.value (fun _ => Pawnset.lost) pawns,
    b.remain,account b.value dd pawns,b.out,b.decOcc,b.decReq,b.decMaybe,b.decCaps⟩,
   b.decOcc,b.decReq,b.decMaybe,b.decCaps⟩

variable {q : Pos} {l : Labels} {cs : Option Bool} {d : Nat} {i : Sq} {sh : Bool × Nat}

def data (q : Pos) (l : Labels) (cs : Option Bool) (sh : Bool × Nat) : Seed :=
  ⟨sh,Pawnset.project q l,cs,q.royal white,Pawnset.activeOfficers cs (field q l)⟩

theorem val_at (hi : i ∈ pawns) :
    (data q l cs sh).value i = Pawnset.compress (field q l i) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have h := List.mem_range.mp hx
  simp [value,data,Pawnset.project,pawns,files,List.getElem?_range h,h]

theorem min_field (q : Pos) (l : Labels) (a : Sq) : -1 ≤ field q l a := by
  unfold field; split
  · exact Int.le_refl _
  · exact Int.le_trans (by decide : (-1:Int) ≤ 0) (Int.ofNat_nonneg _)

theorem slot_facts (hi : i ∈ pawns) :
    let b := data q l cs sh
    Pawnset.lost (b.value i) = missingPay i (field q l i) ∧
    dd i (b.value i) = dd i (field q l i) ∧
    price sh.1 i (b.value i) = price sh.1 i (field q l i) := by
  have row : i.2=1 := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl
  have eq := Pawnset.cost_eq i _ row (min_field q l i)
  dsimp only
  rw [val_at hi]
  refine ⟨eq.2.1,?_,eq.2.2.1 _⟩
  unfold Pawnset.compress
  split
  · next h => simp [dd,show ¬field q l i<64 by omega]
  · rfl

theorem sum_eq {f g : Sq → Int} {c e : Fee} (a : ∀ i ∈ pawns, c i (f i)=e i (g i)) :
    account f c pawns = account g e pawns :=
  congrArg List.sum (List.map_congr_left a)

theorem price_eq (eq : drops sh.1 (signature q l) = drops true (signature q l)) :
    (data q l cs sh).totalPrice=drops true (signature q l) := by
  rw [←eq,←Pawnset.payments]
  exact sum_eq fun _ hi => (slot_facts hi).2.2

theorem ps (v : Real q l cs d) : (data q l cs sh).p = isPawn q := by
  funext t; exact propext (v.pawnsAt t)

theorem still_eq (v : Real q l cs d) : (data q l cs sh).still = rest q l cs := by
  funext t; apply propext
  unfold still rest
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,⟨ne,off⟩,home⟩
    exact ⟨_,v.fixed.mpr ⟨_,hi,ne,off,home,rfl⟩⟩
  · rintro ⟨_,h⟩
    obtain ⟨i,hi,ne,off,home,_⟩ := v.fixed.mp h
    exact ⟨i,hi,⟨ne,off⟩,home⟩

theorem demand_eq (v : Real q l cs d) : (data q l cs sh).demand = startsReq q l cs := by
  funext u; apply propext
  unfold demand startsReq
  rw [still_eq v]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  constructor
  · rintro ⟨i,hi,⟨ne,off⟩,ob,close⟩
    exact ⟨_,_,v.fixed.mpr ⟨i,hi,ne,off,rfl,rfl⟩,ob,close⟩
  · rintro ⟨t,z,h,ob,close⟩
    obtain ⟨i,hi,ne,off,rfl,rfl⟩ := v.fixed.mp h
    exact ⟨i,hi,⟨ne,off⟩,ob,close⟩

theorem maybe_eq (v : Real q l cs d) : (data q l cs sh).maybe = startsMaybe q l cs := by
  funext t; apply propext
  unfold maybe startsMaybe
  rw [still_eq v]
  constructor
  · rintro ⟨i,hi,⟨ne,off⟩,home,ok⟩
    exact ⟨_,v.fixed.mpr ⟨i,hi,ne,off,home,rfl⟩,ok⟩
  · rintro ⟨z,h,ok⟩
    obtain ⟨i,hi,ne,off,home,rfl⟩ := v.fixed.mp h
    exact ⟨i,hi,⟨ne,off⟩,home,ok⟩

theorem pk_eq (v : Real q l cs d) : (data q l cs sh).pk = Cpp.pk q := by
  unfold pk; rw [ps v]; rfl

theorem caps_eq (v : Real q l cs d) : (data q l cs sh).caps = startsCaps q := by
  unfold caps
  rw [pk_eq v]
  funext u; apply propext
  simp only [data,startsCaps,v.pawnsAt]

theorem own_eq (v : Real q l cs d) : (data q l cs sh).own = Cpp.own q := by
  unfold own
  rw [caps_eq v,pk_eq v]
  funext u; apply propext
  simp only [data,Cpp.own,v.pawnsAt]

theorem req_eq (v : Real q l cs d) : (data q l cs sh).req = startsAll q l cs := by
  unfold req; rw [own_eq v,demand_eq v,ps v]; rfl

theorem occ_eq (v : Real q l cs d) : (data q l cs sh).occ = before q l cs := by
  unfold occ; rw [still_eq v,ps v]; rfl

end Seed
end Chess.Generator.Scan
