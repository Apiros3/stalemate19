import Stalemate.Generation.CandidateAlternatives
namespace Chess.Generator.Endpos
open Kind Ledger Endpoint

/-- Finite version of the screen check in getpin. -/
def potential (friends : List Sq) (k s : Sq) : Bool :=
  (squares.all fun v => !(between s k v) || !(friends.contains v)) &&
  (squares.any fun v => decide (s.1 ≤ v.1+1 ∧ v.1 ≤ s.1+1 ∧ s.2 ≤ v.2+1 ∧ v.2 ≤ s.2+1) &&
    between v k s && !(friends.contains v))

def top (ps friends : List Sq) := ps.filter fun s => !(friends.contains (ahead s))
def options (ps friends : List Sq) (k : Sq) :=
  (top ps friends).filter fun s => potential friends k s && decide (s.1≠k.1)
def blocks (ps friends sub : List Sq) :=
  ((top ps friends).filter fun s => !(sub.contains s)).map ahead
def danger (ps caps : List Sq) :=
  ps.filter fun s => caps.any fun t => decide (t.2=s.2+1) && one s.1 t.1

def subsets : List Sq → List (List Sq)
  | [] => [[]]
  | s::ss => let tail := subsets ss; tail ++ tail.map (s :: ·)

theorem among (p : Sq → Bool) (xs : List Sq) : xs.filter p ∈ subsets xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons s xs ih =>
    rw [subsets,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

variable {q : Pos} {s : Sq} {ps friends : List Sq}

theorem possible (h : Terminal q) (hs : s ∈ squares) (inside : ∀ t ∈ friends, Friendly q t)
    (pin : ∃ a, AbsolutePin q s a) : potential friends (q.royal white) s = true := by
  obtain ⟨a,pa⟩ := pin
  obtain ⟨empty,u,hu,nearby,seg,no⟩ := h.screen (occ:=fun t => t ∈ friends) inside hs pa
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro v hv
    by_cases onLine : between s (q.royal white) v = true
    · simp [empty v hv onLine]
    · simp [onLine]
  · exact List.any_eq_true.mpr ⟨u,hu,by
      obtain ⟨⟨x,y⟩,z,w⟩ := nearby
      simp [x,y,z,w,seg,no]⟩

/-- The actual final board witnesses one of the enumerated subsets of
    possibly pinned pawns. Every requested blocker is really an enemy,
    and every pawn attacking such a blocker has a real absolute pin. -/
theorem complete (h : Terminal q)
    (pawns : ∀ s ∈ ps, s ∈ squares ∧ q.board s=some (white,pawn))
    (own : ∀ t, t ∈ friends ↔ t ∈ squares ∧ Friendly q t) :
    ∃ sub ∈ subsets (options ps friends (q.royal white)),
      (∀ t ∈ blocks ps friends sub, t ∈ squares ∧ Enemy q t) ∧
      ∀ s ∈ sub ++ danger ps (blocks ps friends sub),
        potential friends (q.royal white) s=true ∧ ∃ a, AbsolutePin q s a := by
  let pick := fun s => decide (q.board (ahead s)=none)
  let opts := options ps friends (q.royal white)
  let sub := opts.filter pick
  have partialF : ∀ t ∈ friends, Friendly q t := fun t ht => ((own t).mp ht).2
  have within (s : Sq) (mem : s ∈ ps) : ahead s ∈ squares := by
    obtain ⟨hs,occ⟩ := pawns s mem
    have rank := h.pawns s hs occ
    exact (mem_squares _).mpr ⟨((mem_squares _).mp hs).1,by simp [ahead]; omega⟩
  have actual : ∀ t ∈ blocks ps friends sub, t ∈ squares ∧ Enemy q t := by
    intro t ht
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp ht
    obtain ⟨front,skip⟩ := List.mem_filter.mp mem
    obtain ⟨pawnIn,no⟩ := List.mem_filter.mp front
    obtain ⟨hs,occ⟩ := pawns s pawnIn
    have on := within s pawnIn
    refine ⟨on,?_⟩
    cases b : q.board (ahead s) with
    | none =>
      obtain ⟨a,pin,diff⟩ := h.push_pin hs occ b
      have screened := possible h hs partialF ⟨a,pin⟩
      have opt : s ∈ opts := List.mem_filter.mpr ⟨front,by simp [screened,diff]⟩
      have marked : s ∈ sub := List.mem_filter.mpr ⟨opt,decide_eq_true b⟩
      simp [marked] at skip
    | some u =>
      obtain ⟨c,z⟩ := u
      cases c
      · exact ⟨z,b⟩
      · have fr := (own _).mpr ⟨on,z,b⟩
        simp [fr] at no
  refine ⟨sub,among pick opts,actual,?_⟩
  intro s hs
  have forced : s ∈ ps ∧ ∃ a, AbsolutePin q s a := by
    rcases List.mem_append.mp hs with chose|attacks
    · obtain ⟨opt,empty⟩ := List.mem_filter.mp chose
      have mem := (List.mem_filter.mp (List.mem_filter.mp opt).1).1
      obtain ⟨on,occ⟩ := pawns s mem
      obtain ⟨a,pin,_⟩ := h.push_pin on occ (of_decide_eq_true empty)
      exact ⟨mem,a,pin⟩
    · obtain ⟨mem,hits⟩ := List.mem_filter.mp attacks
      obtain ⟨t,ht,shot⟩ := List.any_eq_true.mp hits
      obtain ⟨on,occ⟩ := pawns s mem
      obtain ⟨inside,enemy⟩ := actual t ht
      obtain ⟨rank,file⟩ := Bool.and_eq_true_iff.mp shot
      obtain ⟨a,pin,_⟩ := h.capture_pin on inside occ (of_decide_eq_true rank) file enemy
      exact ⟨mem,a,pin⟩
  exact ⟨possible h (pawns _ forced.1).1 partialF forced.2,forced.2⟩

def pawnSquares (key : List Int) :=
  ((Keys.active key).filter (Keys.ordinary key)).map (Keys.endpoint key)

theorem from_board {l : Labels} (g : Valid 5 q.board l) (h : Terminal q) :
    let key := Reconstruct.signature q l
    let pp := pawnSquares key
    let occ := Keys.survivors key
    ∃ sub ∈ subsets (options pp occ (Keys.royalSquare key)),
      (∀ t ∈ blocks pp occ sub, t ∈ squares ∧ Enemy q t) ∧
      ∀ s ∈ sub ++ danger pp (blocks pp occ sub),
        potential occ (Keys.royalSquare key) s=true ∧ ∃ a, AbsolutePin q s a := by
  intro key pp occ
  have k : Keys.royalSquare key=q.royal white := Keys.king_eq g h
  rw [k]
  apply complete h _ (Keys.survivor_iff g)
  intro s mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  obtain ⟨live,pawnAt⟩ := List.mem_filter.mp ha
  exact ⟨(Keys.located live).1,Keys.ordinary_pawn g live pawnAt⟩

#print axioms complete
#print axioms from_board
end Chess.Generator.Endpos
