import Stalemate.Bitboard.Refinement.ReplaySearch
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

private theorem bytes :
    ∀ i ∈ List.range 16, init.pos i < 64 ∧ init.who (init.pos i) = i ∧ bit init.w (init.pos i) = true := by
  rw [literal_eq]
  decide +kernel

private theorem squares :
    ∀ s ∈ List.range 64, (init.who s<32 → init.pos (init.who s)=s) ∧
      (bit init.w s=true ↔ init.who s<16) ∧ (bit init.b s=true ↔ 16≤init.who s ∧ init.who s<32) := by
  rw [literal_eq]
  decide +kernel

theorem init_proper (r : Config) : Proper r init := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    exact Nat.le_of_lt (bytes i (List.mem_range.mpr hi)).1
  · intro i hi _
    exact (bytes i (List.mem_range.mpr hi)).2.1
  · intro s hs live
    obtain ⟨idx,col,_⟩ := squares s (List.mem_range.mpr hs)
    exact ⟨col.mp live,idx (Nat.lt_trans (col.mp live) (by decide))⟩
  · intro i hi _
    exact (bytes i (List.mem_range.mpr hi)).2.2
  · intro i hi _
    exact (bytes i (List.mem_range.mpr hi)).1

theorem init_layout (r : Config) {c : Nat} (hc : c=0 ∨ c=1) : Layout r init c := by
  refine ⟨?_,init_proper r,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [literal_eq];decide +kernel
  · intro s hs; exact (squares s (List.mem_range.mpr hs)).1
  · intro s hs; exact (squares s (List.mem_range.mpr hs)).2.1
  · intro s hs; exact (squares s (List.mem_range.mpr hs)).2.2
  · intro e;rw [show init.ep = 64 by rw [literal_eq];decide +kernel] at e;exact (Nat.lt_irrefl _ e).elim
  · intro e;rw [show init.ep = 64 by rw [literal_eq];decide +kernel] at e;exact (Nat.lt_irrefl _ e).elim
  · rw [literal_eq];rcases hc with rfl|rfl <;> decide +kernel
  · rw [literal_eq];rcases hc with rfl|rfl <;> decide +kernel
  · intro j side _ _
    rw [literal_eq]
    rcases hc with rfl|rfl <;> rcases side with rfl|rfl <;> decide +kernel

/-- A single-step preservation condition for the concrete indexed board.
    The induction covers all roots, counts, cutoffs and memo settings. -/
def Preservation (r : Config) : Prop :=
  ∃ extra : Board → Nat → Prop,
  (∀ c, (c=0 ∨ c=1) → extra init c) ∧
  ∀ (memo : Bool) (limit : Nat) (x : Frame), (x.c=0 ∨ x.c=1) →
  Layout r x.b x.c → extra x.b x.c →
  ∀ (m : Move), Issued r.g x.b x.c m → ∀ (ex sp : Nat) (y : Frame),
    attempt ⟨r,memo,limit⟩ x ex sp m=some y → Layout r y.b y.c ∧ extra y.b y.c

theorem preserved {r : Config} (h : Preservation r) (memo : Bool)
    (cut c w a : Nat) (hc : c=0 ∨ c=1) :
    Maintained ⟨r,memo,cut⟩ (startFrame r c w a) := by
  obtain ⟨extra,initial,step⟩ := h
  intro y hy
  have p : Layout r y.b y.c ∧ extra y.b y.c := by
    induction hy with
    | start => exact ⟨init_layout r hc,initial _ hc⟩
    | next prev issued ok ih =>
      exact step memo cut _ (prev.color hc) ih.1 ih.2 _ issued _ _ _ ok
  exact p.1

theorem runs {r : Config} (h : Preservation r) (n : Nat) (memo : Bool) : LayoutRun r n memo := by
  unfold LayoutRun
  dsimp only [options]
  split
  · exact preserved h _ _ _ _ _ (.inl rfl)
  · exact ⟨preserved h _ _ _ _ _ (.inr rfl),preserved h _ _ _ _ _ (.inl rfl)⟩

theorem setup_eq {g : Geo} {xs : Array Int} (h : Preservation (setup g xs))
    (n : Nat) (memo : Bool) (prior : Nat) :
    run (setup g xs) n memo prior = BitSearch.run (setup g xs) n memo prior :=
  setup_run (runs h n memo) prior

#print axioms init_layout
#print axioms setup_eq
end BitSearch.Fast
