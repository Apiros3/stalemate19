import Stalemate.Generation.Fees.FrameFee

/- The survivor calculation depends only on the first sixteen target
   codes. Neither prefix collisions nor promotions require hypotheses. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

theorem findSame {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ a ∈ xs, p a=q a) : xs.find? p=xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons,List.find?_cons,h x List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

structure Prefix (a b : Raw) : Prop where
  la : 16 ≤ a.size
  lb : 16 ≤ b.size
  same : ∀ i, i < 16 → a[i]?=b[i]?

theorem prefix_holder {a b : Raw} (ab : Prefix a b) :
    holder (rowTargets a) = holder (rowTargets b) := by
  funext s
  apply findSame
  intro i hi
  simp only [rowTargets,getF,ab.same _ (code_bounds hi).2.2]

theorem prefix_pos {a b : Raw} (ab : Prefix a b) :
    position (rowTargets a) = position (rowTargets b) := by
  simp only [position,prefix_holder ab]
  congr 1
  funext s
  cases h : holder (rowTargets b) s with
  | none => rfl
  | some i =>
    have hi := List.mem_of_find?_eq_some h
    have v : rowTargets a i = rowTargets b i := by simp only [rowTargets,getF,ab.same _ (code_bounds hi).2.2]
    exact congrArg (fun u : Option Chess.Cpp.Target => u.map (fun t => (white,t.kind))) v

theorem prefix_id {a b : Raw} (ab : Prefix a b) :
    identities (rowTargets a) = identities (rowTargets b) := by
  funext s
  simp only [identities,prefix_holder ab]

def promote (a : Raw) (i : Nat) : Raw := a.set! i (a[i]!+192)

theorem prefix_promote {a b : Raw} (ab : Prefix a b) (i : Nat) :
    Prefix (promote a i) (promote b i) := by
  simp only [promote,Array.set!_eq_setIfInBounds]
  constructor
  · simpa using ab.la
  · simpa using ab.lb
  · intro j hj
    rw [Array.getElem?_setIfInBounds,Array.getElem?_setIfInBounds,ab.same j hj]
    by_cases same : i=j
    · subst i
      rw [if_pos rfl,if_pos rfl,if_pos (Nat.lt_of_lt_of_le hj ab.la),
        if_pos (Nat.lt_of_lt_of_le hj ab.lb),getElem!_def,getElem!_def,ab.same j hj]
    · simp only [if_neg same]

def scanPrefix (cs : Option Bool) (w : Nat) (a : Raw) :=
  let t := rowTargets a
  fastAffordable cs (position t) (identities t) w

theorem prefix_cost {a b : Raw} (ab : Prefix a b) (cs : Option Bool) (w : Nat) :
    scanPrefix cs w a=scanPrefix cs w b := by
  simp only [scanPrefix,prefix_pos ab,prefix_id ab]

theorem prefix_choices {a b : Raw} (ab : Prefix a b) (cs : Option Bool) (w : Nat) :
    (Chess.Cpp.alternatives a).flatMap (scanPrefix cs w) =
      (Chess.Cpp.alternatives b).flatMap (scanPrefix cs w) := by
  let opts := (List.range 8).map (·+8)
  let pred := fun (x : Raw) (i : Nat) => let j := x[i]?.getD (-1); decide (64≤j ∧ j<128)
  have h : opts.find? (pred a) = opts.find? (pred b) := by
    apply findSame
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := List.mem_range.mp hj
    simp only [pred,ab.same _ (show j+8<16 by omega)]
  unfold Chess.Cpp.alternatives
  rw [h]
  cases opts.find? (pred b) with
  | none => simp only [List.flatMap_cons,List.flatMap_nil,prefix_cost ab]
  | some i =>
    change ([a,promote a i].flatMap _) = ([b,promote b i].flatMap _)
    simp only [List.flatMap_cons,List.flatMap_nil,prefix_cost ab,prefix_cost (prefix_promote ab i)]

def feeKey (x : Run) : Raw := (origins.map x.s.output).toArray

theorem key_prefix (x : Run) (sub : List Sq) (n : Nat) (cs : Option Bool)
    (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :
    Prefix (filing x sub n cs 0 db dr) (feeKey x) := by
  constructor
  · simp [filing,origins_length]
  · simp [feeKey,origins_length]
  · intro i hi
    simp only [filing,feeKey,List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa [origins_length] using hi)]

theorem feePrefix (x : Run) (cs : Option Bool) (n : Nat) (sub : List Sq)
    (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :
    fastFee x n cs sub db dr =
    (Chess.Cpp.alternatives (feeKey x)).flatMap (scanPrefix cs x.s.w) :=
  prefix_choices (key_prefix x sub n cs db dr) cs x.s.w

#print axioms feePrefix
end Chess.Generator.Scan.Rapid
