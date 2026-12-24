import Stalemate.Search.Memo.MemoWire

/-! A concrete policy for direct use with the search theorem. The left
    summand totalizes the policy on nodes outside representable bounds.
    It is never used on a recorded, cache-eligible call. -/
namespace Chess.Cpp.MemoDFS
open Ledger Groups Kind

def counters (r : Config) (n : Node) : Victim := fun i =>
  if i ∈ origins then ((locate n i).map fun s => tally r n s white).getD 0 else 0

def encodable (r : Config) (g : Nat) (n : Node) : Bool :=
  decide (g < 2^32 ∧ 0 ≤ n.slack ∧ n.slack ≤ 255 ∧ 0 ≤ n.doomed ∧ n.doomed ≤ 15) &&
  decide (n.a<16 ∧ n.w<16) &&
  (match n.p.ep with
    | none => true
    | some s => decide (s ∈ squares ∧ 0 < index s)) &&
  origins.all (fun i => decide (counters r n i+n.w<16))

def packet (r : Config) (g : Nat) (dead : Node → Sq → Kind) (n : Node) : Key ⊕ Wire :=
  if encodable r g n then .inr (packed g n (counters r n) (dead n)) else .inl (key r n)

def packedPolicy (r : Config) (g : Nat) (dead : Node → Sq → Kind) (hash : Node → Nat)
    (bits : Nat := 15) : Policy (Key ⊕ Wire) := ⟨packet r g dead,hash,bits⟩

variable {r : Config} {g : Nat} {n u : Node} {v : Victim} {s : Sq} {z : Kind}

theorem counter_at (ok : Good r n) (occ : n.p.board s=some (white,z)) :
    counters r n (n.l s).origin=tally r n s white := by
  have own := in_origins ok.valid occ
  simp only [counters,if_pos own]
  cases e : locate n (n.l s).origin with
  | none =>
    have path := ok.valid.path _ _ occ
    have mem : s ∈ squares := by
      generalize h : n.l s = tag at path
      generalize t : (white,z) = v at path
      cases path with
      | initial home =>
        apply (mem_squares _).mpr
        simp only [start] at home
        split at home
        · contradiction
        · split at home <;> try contradiction
          all_goals simp_all <;> omega
      | moved _ ok =>
        simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
        exact (mem_squares _).mpr ok.1.1.1.1.1.2
      | @joint c sh _ _ => cases c <;> cases sh <;> decide
    have bad := List.find?_eq_none.mp e s mem
    simp [occ] at bad
  | some t =>
    have eq := List.find?_some e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at eq
    obtain ⟨_,seen⟩ := Option.isSome_iff_exists.mp eq.1
    rw [ok.valid.distinct t s _ _ seen occ eq.2]
    rfl

theorem packed_input (ok : Good r n) (e : encodable r g n=true) :
    Recorded r n (counters r n) ∧ Within g n := by
  simp only [encodable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
  obtain ⟨⟨⟨limits,clock⟩,ep⟩,budget⟩ := e
  refine ⟨⟨ok,clock,?_,fun _ _ occ => counter_at ok occ,?_⟩,limits⟩
  · intro i
    by_cases hi : i ∈ origins
    · exact budget i hi
    · simp [counters,hi,clock.2]
  · cases a : n.p.ep <;> simp [a,validEP] at ep ⊢
    exact ep

theorem packed_law (r : Config) (g : Nat) (dead : Node → Sq → Kind) (hash : Node → Nat)
    (bits : Nat) : Law r (Good r) (packedPolicy r g dead hash bits) := by
  refine ⟨fun _ ok _ h => ok.step h,?_⟩
  intro n u a b eq
  change packet r g dead n=packet r g dead u at eq
  unfold packet at eq
  split at eq <;> split at eq <;> try contradiction
  · rename_i en eu
    obtain ⟨rn,limn⟩ := packed_input a en
    obtain ⟨ru,limu⟩ := packed_input b eu
    exact (packed_answer rn ru limn limu (Sum.inr.inj eq)).2
  · exact (concrete_law r hash bits).equal n u a b (Sum.inl.inj eq)

theorem cached_packed_root (r : Config) (g : Nat) (dead : Node → Sq → Kind)
    (hash : Node → Nat) (bits : Nat) (c : Side) (w a delta : Nat) :
    (cached r (packedPolicy r g dead hash bits) (root r c w a delta)).found =
    (search r (root r c w a delta)).found :=
  cached_correct (packed_law r g dead hash bits) (good_root r c w a delta)

#print axioms cached_packed_root
theorem Recorded.counter {i : Sq} (h : Recorded r n v) (hi : i ∈ origins) :
    counters r n i = movedDigit n v i := by
  cases e : locate n i with
  | none => simp [counters,movedDigit,e]
  | some t =>
    have f := List.find?_some e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨⟨c,k⟩,occ⟩ := Option.isSome_iff_exists.mp f.1
    obtain ⟨z,home⟩ := origin_exists (h.valid.path _ _ occ)
    rw [f.2] at home
    have side : c=white := by
      simp only [origins,List.mem_append,List.mem_map,files,List.mem_range] at hi
      rcases hi with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;>
        simp [start,show ¬x≥8 by omega] at home <;> exact home.1
    subst c
    have pay := h.charges _ _ occ
    rw [f.2] at pay
    simp [counters,movedDigit,e,hi,pay]

theorem packet_on_visit {dep : Nat} (gen : g < 2^32) (h : Recorded r n v)
    (yes : ready r n dep=true) (dead : Node → Sq → Kind) :
    packet r g dead n = .inr (packed g n v (dead n)) := by
  have e : encodable r g n=true := by
    simp only [encodable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨⟨within_of_ready gen yes,h.clock⟩,?_⟩,?_⟩
    · have ep := h.ep
      cases eq : n.p.ep <;> simp [eq,validEP] at ep ⊢
      exact ep
    · intro i hi
      rw [h.counter hi,movedDigit]
      have b := h.budget i
      split <;> omega
  have eq : origins.map (movedDigit n (counters r n)) = origins.map (movedDigit n v) := by
    apply List.map_congr_left
    intro i hi
    unfold movedDigit
    rw [h.counter hi,movedDigit]
    split <;> rfl
  simp only [packet,e,if_true,packed,eq]

#print axioms packet_on_visit
end Chess.Cpp.MemoDFS
