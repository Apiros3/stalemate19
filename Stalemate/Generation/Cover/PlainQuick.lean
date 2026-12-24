import Stalemate.Generation.Cover.PlainFast
/-! Cache shared blockers once per mandatory pin. Every option retains
    exactly the support squares of the original existential attack and
    price computation. -/
namespace Chess.Generator.Scan.Plain.Fast
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Plain
set_option maxHeartbeats 1000000
set_option maxRecDepth 19000

def blockers (r : Raw) : Job → List Sq
  | .single _ => []
  | .pin t => squares.filter fun u =>
      decide ((Match.input r).caps u ∧ (Match.input r).ray t u)

def support (r : Raw) (j : Job) (a : Sq) :=
  squares.filter fun u => decide (u=a ∨ u∈blockers r j)

theorem support_mask (r : Raw) (j : Job) (a : Sq) :
    support r j a=squares.filter (fun u => decide (supports (Match.input r) j a u)) := by
  unfold support
  apply List.filter_congr
  intro u hu
  apply Bool.eq_iff_iff.mpr
  cases j <;> simp [blockers,supports,Input.shared,hu,and_comm]

theorem support_mem (r : Raw) (j : Job) {a : Sq} (ha : a∈squares) (u : Sq) :
    u∈support r j a ↔ supports (Match.input r) j a u := by
  rw [support_mask,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rcases List.mem_cons.mp (bound h) with rfl|mem
  · exact ha
  · exact mem

def pack (r : Raw) (scope : List Sq) (a : Sq) (places : List Sq) (z y : Kind) : Offer :=
  let c := fun u => if u=a then z else y
  let marks := scope.filter fun t =>
    decide ((Match.input r).escape t) && places.any (fun u => decide ((Match.input r).attack u (c u) t))
  let price := (places.map (fun u => (defenderPrice u (c u):Int) - debit r u)).sum
  ⟨marks,price⟩

private theorem charge (xs : List Sq) (p : Sq → Prop) [DecidablePred p] (f : Sq → Int) :
    ((xs.filter (fun u => decide (p u))).map f).sum =
      (xs.map fun u => if p u then f u else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases m : p x <;> simp [m,ih]

theorem pack_eq (r : Raw) (j : Job) (scope : List Sq) {a : Sq} (ha : a∈squares)
    (z y : Kind) :
    pack r scope a (support r j a) z y=compile scope (candidate r j a z y) := by
  unfold pack compile
  dsimp only
  congr 1
  · apply List.filter_congr
    intro t _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff,List.any_eq_true,support_mem r j ha,decide_eq_true_eq]
    change _ ↔ attacksBy (Match.input r) (supports (Match.input r) j a)
      (fun u => if u=a then z else y) t
    constructor
    · rintro ⟨esc,u,mem,hit⟩
      exact ⟨u,mem,esc,hit⟩
    · rintro ⟨u,mem,esc,hit⟩
      exact ⟨esc,u,mem,hit⟩
  · rw [support_mask]
    exact charge squares (supports (Match.input r) j a)
      (fun u => (defenderPrice u (if u=a then z else y):Int) - debit r u)

def safe (r : Raw) (a : Sq) (places : List Sq) (z y : Kind) :=
  places.all fun u => decide (¬Unscreenable (if u=a then z else y) u (Match.input r).king)

theorem safe_eq (r : Raw) (j : Job) (a : Sq) (z y : Kind) :
    safe r a (support r j a) z y=true ↔
      ∀ u ∈ squares, supports (Match.input r) j a u →
        ¬Unscreenable (if u=a then z else y) u (Match.input r).king := by
  simp only [safe,List.all_eq_true,support_mask,List.mem_filter,decide_eq_true_eq,and_imp]

def primary (r : Raw) (j : Job) (a : Sq) :=
  match j with
  | .single t => decide (a=t)
  | .pin t => decide ((Match.input r).ray t a)

def works (r : Raw) (j : Job) (z : Kind) :=
  match j with
  | .single _ => true
  | .pin t => decide ((Match.input r).align t z)

theorem permits (r : Raw) (j : Job) (a : Sq) (z : Kind) :
    permitted r j a z=(primary r j a && works r j z) := by
  cases j <;> simp [permitted,primary,works]

def prepared (r : Raw) (scope : List Sq) (j : Job) :=
  let shared := blockers r j
  collapse (squares.flatMap fun a =>
    if primary r j a then
      let places := squares.filter fun u => decide (u=a ∨ u∈shared)
      kinds.flatMap fun z =>
        if works r j z then
          (match j with | .pin _ => kinds | .single _ => [pawn]).flatMap fun y =>
            if safe r a places z y then [pack r scope a places z y] else []
        else []
    else [])

private theorem splice {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,h x List.mem_cons_self,
      ih (fun t ht => h t (List.mem_cons_of_mem x ht))]

theorem prepared_eq (r : Raw) (scope : List Sq) (j : Job) :
    prepared r scope j=group scope (pool r j) := by
  unfold prepared group pool
  dsimp only
  rw [List.map_flatMap]
  congr 1
  apply splice
  intro a ha
  rw [List.map_flatMap]
  split
  · next on =>
    apply splice
    intro z _
    rw [permits,on,Bool.true_and]
    split
    · rw [List.map_flatMap]
      apply splice
      intro y _
      by_cases ok : safe r a (support r j a) z y=true
      · exact (show (if safe r a (support r j a) z y then [pack r scope a (support r j a) z y] else [])=_
          by rw [if_pos ok,pack_eq r j scope ha,if_pos ((safe_eq _ _ _ _ _).mp ok)];rfl)
      · have no := mt (safe_eq r j a z y).mpr ok
        rw [if_neg no]
        exact if_neg ok
    · rfl
  · next off => simp [permits,off]

def quick (row : Raw) (budget : Int) :=
  let b := budget-total (debit row)
  decide (0≤b) &&
    let scope := active ⟨(Match.input row).escape,Geo.dEscape row⟩
    search (optional row scope) ((Geo.jobs row).map fun j => Thunk.mk fun _ => prepared row scope j) scope b

theorem quick_eq (row : Raw) (budget : Int) : quick row budget=Plain.test row budget := by
  rw [←test_eq]
  simp only [quick,test,prepared_eq,mandatory]
  rfl

#print axioms quick_eq
end Chess.Generator.Scan.Plain.Fast
