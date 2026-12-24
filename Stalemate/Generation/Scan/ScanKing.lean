import Stalemate.Constructive.Lists
import Stalemate.Generation.Scan.ScanStart
namespace Chess.Generator.Scan
open Kind Ledger Endpoint Reconstruct Branch Cpp
open scoped Run

namespace Seed
variable {q : Pos} {l : Labels} {cs : Option Bool} {d : Nat} {i j : Sq} {sh : Bool × Nat}
    {n : Node q} {a s : State}

theorem outside (v : Real q l cs d) (hi : i ∉ origins) : field q l i = -1 := by
  unfold field
  split
  · rfl
  · next t h =>
    have ok := List.find?_some h
    obtain ⟨e,w⟩ := of_decide_eq_true ok
    cases o : q.board t with
    | none => simp [o] at w
    | some u =>
      obtain ⟨c,k⟩ := u
      have eq : c=white := by simpa [o] using w
      subst c
      exact (hi (e ▸ in_origins v.ok.valid o)).elim

theorem fixed_code (v : Real q l cs d) (hi : i ∈ officers)
    (off : i ∉ Pawnset.activeOfficers cs (field q l)) :
    encode i (if i=(4,0) then q.royal white else refSquare cs i) (baseKind i.1) = field q l i := by
  have row : i.2=0 := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl
  by_cases eq : i=(4,0)
  · have found := encoded v.ok.valid (v.mate.bounds white) (v.mate.royals white)
    rw [royal_origin v.ok.valid v.mate] at found
    rw [eq,if_pos rfl,found]; rfl
  have yes : Pawnset.reference cs i (field q l i)=true := by
    simpa [Pawnset.activeOfficers,Pawnset.undecided,hi,eq] using off
  obtain ⟨live,dest⟩ := of_decide_eq_true yes
  have orig : i ∈ origins := List.mem_append_left _ hi
  obtain ⟨t,ht,z,occ,id,loc⟩ := Keys.survivor (q:=q) (l:=l) orig
    (by rw [Keys.reading _ _ orig]; exact live)
  rw [Keys.reading _ _ orig,dest] at loc
  have e := encoded v.ok.valid ht occ
  rw [id,←loc] at e
  rw [if_neg eq,e]
  simp [Reconstruct.encode,row]

theorem out_eq (v : Real q l cs d) (st : Prepared q l cs n)
    (no : ¬missingSlot q l i) : (data q l cs sh).out i = (preState q l cs n).dst i := by
  change _ = if i ∈ n.active then -1 else field q l i
  rw [activeBits v st,out]
  change (if i ∈ Pawnset.activeOfficers cs (field q l) then _ else _) = _
  by_cases act : i ∈ Pawnset.activeOfficers cs (field q l)
  · simp only [act,if_true]
  rw [if_neg act,if_neg act]
  by_cases hi : i ∈ officers
  · rw [if_pos hi]; exact fixed_code v hi act
  rw [if_neg hi]
  by_cases hp : i ∈ pawns
  · rw [if_pos hp,val_at hp,Pawnset.compress]
    split
    · next e => exact (no ⟨hp,by simp [Pawnset.compress,e]⟩).elim
    · rfl
  rw [if_neg hp,outside v (show i ∉ origins from fun h => (List.mem_append.mp h).elim hi hp)]

theorem pre (v : Real q l cs d) (st : Prepared q l cs n)
    (part : sh.2=account (field q l) pawnPart) :
    (data q l cs sh).run.s = {preState q l cs n with dst := (data q l cs sh).out} := by
  have lost : account (data q l cs sh).value (fun _ => Pawnset.lost) pawns = n.lost :=
    (sum_eq fun _ hi => (slot_facts hi).1).trans (chargesAtRoot st v).1.symm
  have cost : account (data q l cs sh).value dd pawns = n.offers :=
    (sum_eq fun _ hi => (slot_facts hi).2.1).trans (chargesAtRoot st v).2.1.symm
  have time : (data q l cs sh).remain=n.spare+extraMove q l := by
    simp only [remain,data,part,remainingTime v st]
  exact State.ext (occ_eq v) (req_eq v) (maybe_eq v) (caps_eq v)
    (activeBits v st).symm lost time cost rfl

theorem oneSlot (v : Real q l cs d) (a : missingSlot q l i) (b : missingSlot q l j) : i=j := by
  have high (x : Sq) (e : missingSlot q l x) : 64≤field q l x := by
    have bnd := min_field q l x
    have h := e.2
    unfold Pawnset.compress at h
    split at h <;> omega
  obtain ⟨t,_,u,rfl⟩ := v.slot a.1 (high i a)
  obtain ⟨s,_,w,rfl⟩ := v.slot b.1 (high j b)
  rw [v.unique u w]

def cuts (b : Seed) : Bool :=
  let x := b.run
  decide (countD (fun u => b.demand u ∧ u.2=0) ≤ min 7 (x.s.w:Int) ∧
    (∀ t ∈ squares, ¬(b.still t ∧ b.p t)) ∧
    countD (fun u => b.own u ∧ u.2<6) ≤ x.s.w ∧
    (x.s.h:Int) + x.s.d + capD x.s.caps - x.s.w ≤ 9 ∧
    (b.totalPrice:Int) + capD x.s.caps + taxD x.s.caps ≤ 9 + 2*x.s.w ∧
    x.s.h + x.s.a - x.s.m < 9 ∧ x.size ≤ x.s.m+1 ∧
    x.s.h + x.s.a + x.s.d + capD x.s.caps - x.s.w - x.save ≤ 9)

theorem pass (v : Real q l cs d) (st : Prepared q l cs n)
    (part : sh.2=account (field q l) pawnPart)
    (eq : drops sh.1 (signature q l)=drops true (signature q l))
    (h : KingCuts q l cs (preState q l cs n) (drops true (signature q l))) :
    (data q l cs sh).cuts=true := by
  simp only [cuts,decide_eq_true_eq,Run.size_eq,Run.save_eq,capD_eq,taxD_eq,countD_eq,
    demand_eq v,still_eq v,ps v,own_eq v,price_eq eq,pre v st part]
  exact ⟨h.home,fun t _ => h.clear t,h.own,h.base,h.coarse,h.losses,h.r,h.saved⟩

def upgrade (x : Run) (k i t : Sq) (z : Kind) : Run :=
  ⟨promote x.s k i t z,Run.dFill x.s.occ t,Run.dUpdate x.s.occ x.s.req k t z,x.maybe,
    fun u => by simp only [promote]; infer_instance⟩

def slotsToFill (b : Seed) := pawns.filter fun i => decide (b.value i = -2)

theorem slot_iff : i ∈ (data q l cs sh).slotsToFill ↔ missingSlot q l i := by
  rw [slotsToFill,List.mem_filter,decide_eq_true_eq,missingSlot]
  apply and_congr_right; intro hi; rw [val_at hi]

def entries (b : Seed) : List Run :=
  let x := b.run
  if b.cuts then
    if b.slotsToFill=[] then
      if countD b.own ≤ x.s.w ∧ x.check b.totalPrice=true then [x] else []
    else
      b.slotsToFill.flatMap fun i => squares.flatMap fun t =>
        if ¬x.s.occ t ∧ (x.size > x.s.w ∨ x.s.w=0 → t.2=7) ∧
            (x.size>x.s.m → x.s.req t) ∧ surchargeMove t ≤ x.s.w then
          [knight,rook,bishop].flatMap fun z =>
            let y := upgrade x b.k i t z
            if y.size ≤ min x.s.a ((x.s.w:Int)-surchargeMove t) then [y] else []
        else []
  else []

theorem entered (v : Real q l cs d) (st : Prepared q l cs n)
    (part : sh.2=account (field q l) pawnPart)
    (eq : drops sh.1 (signature q l)=drops true (signature q l))
    (h : KingEntry q l cs (preState q l cs n) (drops true (signature q l)) s) :
    ∃ y ∈ (data q l cs sh).entries, y.s=s := by
  let b := data q l cs sh
  have a := pre v st part
  cases h with
  | ordinary no tests own passAll =>
    have out : b.out=(preState q l cs n).dst := funext fun _ => out_eq v st (no _)
    have same : b.run.s=preState q l cs n := a.trans (by rw [show b.out=_ from out])
    have emp : b.slotsToFill=[] := List.finite_eq_nil_iff_forall_not_mem.mpr
      fun i hi => no i (slot_iff.mp hi)
    have go : countD b.own ≤ b.run.s.w ∧ b.run.check b.totalPrice=true := by
      simp only [countD_eq,Run.check_eq,b,own_eq v,price_eq eq,show (data q l cs sh).run.s=_ from same]
      exact ⟨own,passAll⟩
    unfold b at go
    simp only [entries,pass v st part eq tests,if_true,show (data q l cs sh).slotsToFill=[] from emp,
      if_pos go]
    exact ⟨_,List.mem_cons_self,same⟩
  | @promotion t i z slot tests on free high must extra kind next =>
    have here : i ∈ b.slotsToFill := slot_iff.mpr slot
    have nonempty : b.slotsToFill ≠ [] := List.ne_nil_of_mem here
    have ok : ¬b.run.s.occ t ∧ (b.run.size > b.run.s.w ∨ b.run.s.w=0 → t.2=7) ∧
        (b.run.size>b.run.s.m → b.run.s.req t) ∧ surchargeMove t ≤ b.run.s.w := by
      simp only [Run.size_eq,b,a]; exact ⟨free,high,must,extra⟩
    have same : (upgrade b.run b.k i t z).s = promote (preState q l cs n) (q.royal white) i t z := by
      change promote (data q l cs sh).run.s (q.royal white) i t z = _
      rw [a]
      apply State.ext <;> try rfl
      dsimp only [promote]
      funext j
      split
      · rfl
      · next ne => exact out_eq v st (fun h => ne (oneSlot v h slot))
    have price : (upgrade b.run b.k i t z).size ≤ min b.run.s.a ((b.run.s.w:Int)-surchargeMove t) := by
      rw [Run.size_eq,same]
      simp only [b,a]; exact next
    change ∃ y ∈ b.entries, _
    have cut : b.cuts=true := pass v st part eq tests
    simp only [entries,cut,if_true,if_neg nonempty]
    refine ⟨_,List.mem_flatMap.mpr ⟨i,here,List.mem_flatMap.mpr ⟨t,on,?_⟩⟩,same⟩
    rw [if_pos ok]
    refine List.mem_flatMap.mpr ⟨z,kind,?_⟩
    simp only [if_pos price,List.mem_cons_self]

#print axioms entered
end Seed
end Chess.Generator.Scan
