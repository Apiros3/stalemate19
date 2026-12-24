import Stalemate.Generation.DropTravel
import Stalemate.Generation.Keys.KeyFull
namespace Chess.Generator
open Kind Ledger PawnPath Reconstruct Keys Endpoint

def dropAt (allowF : Bool) (a : Sq) (code : Int) : Nat :=
  if a.2=1 ∧ code<64 then drop allowF a.1 (dest code) else 0

def drops (allowF : Bool) (key : List Int) : Nat :=
  ((active key).map (fun a => dropAt allowF a (get key a))).sum

private theorem sum_mono {xs : List Sq} {f : Sq → Nat} {v : Sq → Int}
    (small : ∀ a ∈ xs, (f a : Int) ≤ v a) :
    ((xs.map f).sum : Int) ≤ (xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    exact Int.add_le_add (small a (by simp)) (ih (fun x mem => small x (by simp [mem])))

variable {p q : Pos} {l : Labels} {xs : List Move}

def pawnValue (q : Pos) (l : Labels) (s : Sq) : Int :=
  match q.board s with
  | some (true,pawn) => drop true (l s).origin.1 s
  | _ => 0

theorem pawn_budget (g : Valid 5 q.board l) :
    (drops true (signature q l) : Int) ≤ total (pawnValue q l) := by
  have pos (s : Sq) : 0 ≤ pawnValue q l s := by
    unfold pawnValue; split <;> omega
  have sub := subset_cost (u:=pawnValue q l) (v:=pawnValue q l) (survivors_nodup q l)
    (fun t ht => ((survivor_iff g t).mp ht).1) (fun _ _ => Int.le_refl _) pos
  unfold survivors at sub
  rw [List.map_map] at sub
  apply Int.le_trans _ sub
  apply sum_mono
  intro a ha
  simp only [Function.comp_apply,dropAt]
  split
  · next cond =>
    have here := ordinary_pawn g ha (decide_eq_true cond)
    rw [pawnValue,here,(located ha).2.1]
    exact Int.le_refl _
  · exact pos _

theorem across (tr : Trace 5 p birth xs q l) (first : p=start ∨ p=darkStart)
    (g : Valid 5 q.board l) :
    (drops true (signature q l) : Int) + total (priceAt q) ≤ (↑((xs.length+1)/2 : Nat) : Int) := by
  apply Int.le_trans (Int.add_le_add (pawn_budget g) (Int.le_refl _))
  rw [add_total]
  apply Int.le_trans _ (bound tr first)
  apply mono_total
  intro t _
  cases eq : q.board t with
  | none => simp [val,pawnValue,priceAt,eq]
  | some man =>
    obtain ⟨c,k⟩ := man
    cases c
    · have enough := Defence.price_of_trace tr first eq
      simpa [val,pawnValue,priceAt,eq] using enough
    · cases k <;> simp [val,pawnValue,priceAt,eq]

/-- An arbitrary duplicate-free subset of the mandatory pawn blockers
    can be priced simultaneously with captures by surviving pawns. -/
theorem with_blockers (tr : Trace 5 p birth xs q l) (first : p=start ∨ p=darkStart)
    (g : Valid 5 q.board l) (h : Terminal q)
    {ts : List Sq} (nd : ts.Nodup)
    (sub : ∀ s ∈ ts, s ∈ fullFronts (signature q l)) :
    drops true (signature q l) + (ts.map (fun s => landing true s.1 s.2)).sum ≤
      (xs.length+1)/2 := by
  have pos (s : Sq) : 0 ≤ priceAt q s := by unfold priceAt; split <;> omega
  have enough := subset_cost (u:=priceAt q) (v:=priceAt q) nd
    (fun t ht => (fullFront_enemy g h (sub t ht)).1) (fun _ _ => Int.le_refl _) pos
  have need : ((ts.map (fun s => landing true s.1 s.2)).sum : Int) ≤ total (priceAt q) := by
    apply Int.le_trans _ enough
    apply sum_mono
    intro t ht
    have mem := sub t ht
    obtain ⟨inside,z,here⟩ := fullFront_enemy g h mem
    have low : 2 ≤ t.2 := by
      unfold fullFronts at mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      obtain ⟨active,info⟩ := List.mem_filter.mp ha
      have pawnAt := ordinary_pawn g active ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp info).1).1
      have advance := (journey_pawn_travel (g.path _ _ pawnAt)).2.2.1
      exact Nat.succ_le_succ advance
    rw [priceAt,here]
    exact Int.ofNat_le.mpr (capture_price inside low z)
  have lim := across tr first g
  omega

#print axioms with_blockers
end Chess.Generator
