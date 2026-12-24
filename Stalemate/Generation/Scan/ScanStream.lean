import Stalemate.Generation.Scan.ScanRows
/-! A streaming universal test of the generated list. The outer loops need
    not allocate every pawn vector or every terminal officer assignment.
    The checker may stop at its first failed obligation. -/
namespace Chess.Generator.Scan
open Chess.Cpp Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp

abbrev CheckRow := Raw → Bool

def scanCalls (supp : Bool) : List Sq → Pawnset.State → (List Int → Bool) → Bool
  | [], s, k =>
    if s.rem=0 ∧ s.miss≤9 ∧ s.d+s.e≤9 ∧ (supp=true → ↑s.saved≠s.d+s.e)
      then k [] else true
  | a::ids, s, k =>
    if s.miss≤9 ∧ s.d+s.e≤9 then
      (Pawnset.choices a s.rem s.prom).all fun c =>
        if Pawnset.pcost a c ≤ s.rem ∧ (0≤c → Keys.dest c ∉ s.used) then
          scanCalls supp ids (s.next supp a c) (fun tail => k (c::tail))
        else true
    else true

theorem scanCalls_eq (supp : Bool) (ids : List Sq) (s : Pawnset.State) (k : List Int → Bool) :
    scanCalls supp ids s k = (Pawnset.calls supp ids s).all k := by
  induction ids generalizing s k with
  | nil => rw [scanCalls,Pawnset.calls]; split <;> simp
  | cons a ids ih =>
    rw [scanCalls,Pawnset.calls]
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,List.mem_flatMap,forall_exists_index,and_imp]
      constructor
      · rintro all _ c hc mem
        specialize all c hc
        split at mem
        · next good =>
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
          rw [if_pos good,ih] at all
          exact List.all_eq_true.mp all v hv
        · contradiction
      · intro all c hc
        split
        · next e =>
          rw [ih]
          exact List.all_eq_true.mpr fun t ht => all _ _ hc (by rw [if_pos e]; exact List.mem_map.mpr ⟨t,ht,rfl⟩)
        · rfl
    · rfl

def scanWalk (cs : Option Bool) (k : Sq) (d : Nat) (f : Run → Bool) : Nat → Run → Bool
  | 0, _ => true
  | fuel+1, y =>
    if y.s.act=[] ∨ y.s.w=0 then
      if y.pick=none then f y else true
    else if y.check d then
      (y.branches cs k).all (scanWalk cs k d f fuel)
    else true

theorem flat {α β : Type} (xs : List α) (f : α → List β) (k : β → Bool) :
    (xs.flatMap f).all k = xs.all fun a => (f a).all k := by
  induction xs <;> simp_all

theorem scanWalk_eq (cs : Option Bool) (k : Sq) (d : Nat) (f : Run → Bool) (fuel : Nat) (x : Run) :
    scanWalk cs k d f fuel x = (Run.walk cs k d fuel x).all f := by
  induction fuel generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [scanWalk,Run.walk]
    split
    · split <;> simp
    · split
      · simp only [flat]; rw [show scanWalk cs k d f n = _ from funext ih]
      · rfl

def checkOffer (n : Nat) (go : CheckRow) (p : Proposal) :=
  if p.accept n then go (p.raw n) else true

def visit (n : Nat) (go : CheckRow) (b : Seed) :=
  b.entries.all fun y =>
    scanWalk b.cs b.k b.totalPrice
      (fun x => (x.offer n b.cs b.k b.totalPrice).all (checkOffer n go))
      (y.s.act.length+1) y

theorem visit_eq (n : Nat) (go : CheckRow) (b : Seed) :
    visit n go b = (b.collect n).all (checkOffer n go) := by
  simp only [visit,Seed.collect,flat,scanWalk_eq]

def checkShard (n : Nat) (go : CheckRow) (sh : Bool × Nat) :=
  scanCalls sh.1 pawns {rem:=sh.2} fun slots =>
    modes.all fun cs =>
      (squares.filter fun k => decide
        (k ∉ Pawnset.taken slots ∧ sh.2 + trip officerDistance cs k (4,0) king ≤ 9)).all fun k =>
        (Endpos.subsets officers).all fun act => visit n go ⟨sh,slots,cs,k,act⟩

theorem checkShard_eq (n : Nat) (go : CheckRow) (sh : Bool × Nat) :
    checkShard n go sh = (rowsOf n sh).all go := by
  have filter (xs : List Proposal) :
      ((xs.filter (fun p => p.accept n)).map fun p => p.raw n).all go = xs.all (checkOffer n go) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.filter_cons,List.all_cons,checkOffer]
      split <;> simp_all [checkOffer]
  rw [rowsOf,filter]
  simp only [checkShard,scanCalls_eq,shard,Pawnset.kings,flat,List.all_map,Function.comp_def,visit_eq]

def checkAll (n : Nat) (go : CheckRow) := batches.all (checkShard n go)

theorem checkAll_eq (n : Nat) (go : CheckRow) :
    checkAll n go = (generatedRows n).all go := by
  simp only [checkAll,generatedRows,flat]; rw [show checkShard n go = _ from funext (checkShard_eq n go)]

#print axioms checkAll_eq
end Chess.Generator.Scan
