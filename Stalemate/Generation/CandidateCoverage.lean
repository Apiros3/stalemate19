import Stalemate.Generation.Enumerate
import Stalemate.Generation.Partition

/-! Closed search universe, before stronger terminal and matching cuts.
The independent candidate lists do not read archived data or play games.
The 10 normal and 9 supplemental shards cover every legal normalized
stalemate through 18 plies for the corresponding parity. -/
namespace Chess.Generator
open Kind Ledger PawnPath Keys Reconstruct Endpoint

def frontsToBuy (key : List Int) : List Sq :=
  squares.filter (fullFronts key).contains

def finalCost (key : List Int) : Nat :=
  drops true key + ((frontsToBuy key).map fun s => landing true s.1 s.2).sum

def acceptsPass (allowF : Bool) (key : List Int) :=
  (!allowF || decide (drops false key ≠ drops true key)) && decide (finalCost key ≤ 9)

def shard (W : Nat) (allowF : Bool) (part : Nat) (cs : Option Bool) :=
  ((go cs allowF order W part 9 8 []).map rearrange).filter (acceptsPass allowF)

def batches : List (Bool × Nat) :=
    ((List.range 10).map (fun i => (false,i))) ++
    ((List.range 9).map (fun i => (true,i+1)))

def modes : List (Option Bool) := [none,some true,some false]

def candidates (W : Nat) :=
  batches.flatMap fun sh => modes.flatMap fun cs => shard W sh.1 sh.2 cs

variable {p q : Pos} {ms : List Move} {l : Labels} {W : Nat}

theorem priced (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (g : Valid 5 q.board l) (h : Terminal q) (b : (ms.length+1)/2 ≤ 9) :
    finalCost (signature q l) ≤ 9 := by
  have nd : (frontsToBuy (signature q l)).Nodup := List.Pairwise.filter _ squares_once
  exact Nat.le_trans (with_blockers tr first g h nd
    (fun _ mem => List.contains_iff_mem.mp (List.mem_filter.mp mem).2)) b

theorem cover (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (moves : ms.length/2 ≤ W) (width : W ≤ 9)
    (b : (ms.length+1)/2 ≤ 9) (playable : play p ms=some q)
    (turn : q.turn=white) (st : stale q=true) :
    signature q l ∈ candidates W := by
  have h := terminal first playable turn st
  have caps := normalized tr first len turn (by decide)
  have g := caps.valid
  obtain ⟨_,cs,shared⟩ := tr.from_start first
  have upper := caps.limit .labor
  have gone := caps.limit .losses
  simp only [initial,budget,saving] at upper gone
  have spent := spend_le g shared
  have counts := loss_eq q l
  have kills := loss_exact g
  unfold lossTarget at kills
  have travelCap : account (field q l) (effort cs) ≤ W := by
    rw [effort_eq]
    omega
  have lossCap : account (field q l) (fun _ => loss) ≤ 8 := by omega
  have final := priced tr first g h b
  have priceCap : drops true (signature q l) ≤ 9 := by unfold finalCost at final; omega
  let part := account (field q l) pawnPart
  have pc : part ≤ 9 := Nat.le_trans (part_le _ cs) (Nat.le_trans travelCap width)
  have choose : ∃ allowF, (allowF,part) ∈ batches ∧
      account (field q l) (price allowF) ≤ 9 ∧ acceptsPass allowF (signature q l)=true := by
    by_cases eq : drops false (signature q l)=drops true (signature q l)
    · refine ⟨false,List.mem_append_left _ (List.mem_map.mpr ⟨part,List.mem_range.mpr (by omega),rfl⟩),
       by rw [price_eq,eq]; exact priceCap,by simp [acceptsPass,final]⟩
    · have positive : part≠0 := by
        intro zero
        exact eq ((zero_part g zero false).trans (zero_part g zero true).symm)
      refine ⟨true,List.mem_append_right _ (List.mem_map.mpr
        ⟨part-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel (by omega : 1 ≤ part)]⟩),
        by rw [price_eq]; exact priceCap,by simp [acceptsPass,eq,final]⟩
  obtain ⟨allowF,shardMem,priceOk,pass⟩ := choose
  have raw : order.map (field q l) ∈ go cs allowF order W part 9 8 [] :=
    go_complete g h (fun _ m => order_perm.mem_iff.mp m) travelCap rfl priceOk lossCap
      (sitting_once q l) (by simp)
  have option : cs ∈ modes := by rcases cs with _|(_|_) <;> decide
  exact List.mem_flatMap.mpr ⟨_,shardMem,List.mem_flatMap.mpr
    ⟨_,option,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,raw,rearrange_eq _⟩,pass⟩⟩⟩

theorem in_list (n W : Nat) (first : p=start ∨ p=darkStart) (len : 2 ≤ n)
    (m : n/2 ≤ W) (width : W ≤ 9) (b : (n+1)/2 ≤ 9) : InFile (candidates W) p n := by
  intro ms q out size run tr turn st
  exact cover tr first (by omega) (by omega) width (by omega) run turn st

theorem exhaustive :
    InFile (candidates 8) darkStart 15 ∧ InFile (candidates 9) start 16 ∧
    InFile (candidates 8) darkStart 17 ∧ InFile (candidates 9) start 18 :=
  ⟨in_list _ _ (.inr rfl) (by decide) (by decide) (by decide) (by decide),
   in_list _ _ (.inl rfl) (by decide) (by decide) (by decide) (by decide),
   in_list _ _ (.inr rfl) (by decide) (by decide) (by decide) (by decide),
   in_list _ _ (.inl rfl) (by decide) (by decide) (by decide) (by decide)⟩

theorem criterion :
    LeastStalemate 19 ↔ replayed ((candidates 8).map fromFields) ((candidates 9).map fromFields)=true :=
  (file_criterion _ _).trans ⟨And.right, fun done => ⟨exhaustive,done⟩⟩

#check exhaustive
#print axioms exhaustive
#print axioms criterion
end Chess.Generator
