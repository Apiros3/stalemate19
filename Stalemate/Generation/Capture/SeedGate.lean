import Stalemate.Generation.Scan.ScanStream
/-! Hoist the king-wide guards outside the 256-way
    officer split. The first demand count can be tabulated without any
    pawn assignment, and the cheap overlap test scans only pawn slots.
    `same` proves exact equality to the original evaluator for every
    callback, without assuming valid data. -/
namespace Chess.Generator.Scan.Gate
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed

def common (b : Seed) :=
  let x := b.run
  let count := capD x.s.caps
  decide ((x.s.h:Int) + x.s.d + count - x.s.w ≤ 9 ∧
    (b.totalPrice:Int) + count + taxD x.s.caps ≤ 9 + 2*x.s.w ∧
    countD (fun u => u.2<6 ∧ b.own u) ≤ x.s.w)

def noOverlap (b : Seed) : Bool :=
  (Pawnset.taken b.slots).all fun t => decide (t ∉ squares ∨ ¬b.still t)

def demand (b : Seed) := countD (fun u => u.2=0 ∧ b.demand u)

def active (b : Seed) :=
  let s := b.run.s
  decide ((s.h:Int) + s.a - s.m < 9) && noOverlap b

variable {b : Seed} {n : Nat} {go : CheckRow} {sh : Bool × Nat}
    {slots : List Int} {cs : Option Bool} {k : Sq} {a : List Sq}

theorem prerequisites (ok : b.cuts=true) :
    common b=true ∧ demand b ≤ min 7 (b.remain:Int) ∧ active b=true := by
  simp only [Seed.cuts,decide_eq_true_eq] at ok
  obtain ⟨home,clear,own,base,coarse,lost,_⟩ := ok
  have flip (f g : Sq → Prop) [DecidablePred f] [DecidablePred g] :
      countD (fun t => f t ∧ g t)=countD (fun t => g t ∧ f t) := by
    simp only [countD_eq]
    apply count_congr
    funext t
    exact propext and_comm
  refine ⟨?_,?_,?_⟩
  · simp only [common,decide_eq_true_eq]
    refine ⟨base,coarse,?_⟩
    rw [flip (fun u => u.2<6) b.own]; exact own
  · unfold demand
    rw [flip (fun u => u.2=0) b.demand]
    exact home
  · simp only [active,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨lost,List.all_eq_true.mpr ?_⟩
    intro t mem
    apply decide_eq_true
    by_cases hs : t∈squares
    · exact .inr (fun yes => clear _ hs ⟨yes,mem⟩)
    · exact .inl hs

def Starts := List (List Sq × Int)

@[noinline] def init (cs : Option Bool) (k : Sq) : Starts :=
  (Endpos.subsets officers).map fun a => (a,demand ⟨(false,0),[],cs,k,a⟩)

def entry (n : Nat) (go : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) (z : List Sq × Int) : Bool :=
  let b := Seed.mk sh slots cs k z.1
  if z.2 ≤ min 7 (b.remain:Int) ∧ active b=true then visit n go b else true

def test (n : Nat) (go : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) (starts : Starts) : Bool :=
  if common ⟨sh,slots,cs,k,[]⟩ then
    starts.all (entry n go sh slots cs k)
  else true

theorem skip_seed (h : b.cuts≠true) : visit n go b=true := by simp [visit,Seed.entries,h]

theorem simple (n : Nat) (go : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) :
    test n go sh slots cs k (init cs k) =
      (Endpos.subsets officers).all (fun a => visit n go ⟨sh,slots,cs,k,a⟩) := by
  simp only [test,init,List.all_map,Function.comp_def]
  split
  · congr 1
    funext a
    simp only [entry]
    split
    · rfl
    · next no =>
      exact (skip_seed (fun h => no (prerequisites h).2)).symm
  · next no =>
    symm
    apply List.all_eq_true.mpr
    intro a _
    exact skip_seed (fun h => no (prerequisites h).1)

@[never_extract, noinline] def tables (cs : Option Bool) := Victim.Exec.cache (init cs)

/-- Delay the three officer tables until a generation job needs them. -/
def lazyBank : Option Bool → Thunk (Victim.Exec.Box Starts)
  | none => ⟨fun _ => tables none⟩
  | some false => ⟨fun _ => tables (some false)⟩
  | some true => ⟨fun _ => tables (some true)⟩

def bank (cs : Option Bool) := (lazyBank cs).get

theorem read (cs : Option Bool) : (bank cs).run=init cs := by
  rcases cs with _|(_|_) <;> exact Victim.Exec.cache_eq _

def shard (n : Nat) (go : CheckRow) (sh : Bool × Nat) :=
  scanCalls sh.1 pawns {rem:=sh.2} fun slots =>
    modes.all fun cs =>
      (squares.filter fun k => decide
        (k ∉ Pawnset.taken slots ∧ sh.2 + trip officerDistance cs k (4,0) king ≤ 9)).all fun k =>
        test n go sh slots cs k ((bank cs).run k)

theorem same (n : Nat) (go : CheckRow) (sh : Bool × Nat) :
    shard n go sh=checkShard n go sh := by
  simp only [shard,checkShard,read,simple]

#print axioms same
end Chess.Generator.Scan.Gate
