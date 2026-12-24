import Stalemate.Bitboard.Kinds.KindReach
namespace BitSearch.Correct.Physical.Scan
open BitSearch.Fast Chess Chess.Cpp Chess.Ledger Chess.Groups Chess.Cpp.MemoDFS
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
abbrev Acc := MProd (Option Bool) PUnit
def yes : Acc := ⟨some true,PUnit.unit⟩
def no : Acc := ⟨none,PUnit.unit⟩
def test (ok : Nat → Bool) (i : Nat) (_ : Acc) : Id (ForInStep Acc) :=
  if ok i then .done yes else .yield no

def run (ok : Nat → Bool) (fuel : Nat) (x : U) :=
  match (Id.run (foldBits (test ok) fuel x no)).fst with
  | none => false
  | some v => v

theorem step (ok : Nat → Bool) (fuel : Nat) (x : U) (nz : x≠0) :
    run ok (fuel+1) x = (ok (lsb x) || run ok fuel (eraseLow x)) := by
  unfold run
  rw [foldBits]
  simp only [Id.bind_eq,if_neg (show ¬(x==0)=true by simpa using nz),test]
  by_cases a : ok (lsb x)=true
  · rw [if_pos a,a];rfl
  · rw [if_neg a,Bool.eq_false_iff.mpr a];rfl

theorem empty (ok : Nat → Bool) (fuel : Nat) : run ok fuel 0=false := by
  cases fuel <;> simp [run,foldBits,no] <;> rfl

theorem loop (ok : Nat → Bool) (x : U) (n i fuel : Nat) (eq : i+n=64) (le : n≤fuel)
    (pre : ∀ j, j<i → bit x j = false) :
    run ok fuel x = ((List.range' i n).filter (bit x)).any ok := by
  induction n generalizing x i fuel with
  | zero =>
    have hx : x=0 := by
      apply word_ext
      intro j hj
      rw [pre j (by omega),bit_z]
    subst x
    simp [empty]
  | succ n ih =>
    rw [List.range'_succ,List.filter_cons]
    by_cases on : bit x i = true
    · obtain ⟨nz,idx,low',hi⟩ := low_step x i (by omega) pre on
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [step _ _ _ nz,idx,if_pos on,List.any_cons,
          ih (eraseLow x) (i+1) fuel (by omega) (by omega) low']
        congr 2
        apply List.filter_congr
        intro j hj
        obtain ⟨t,_,rfl⟩ := List.mem_range'.mp hj
        exact hi _ (by omega)
    · rw [if_neg on]
      apply ih x (i+1) fuel (by omega) (by omega)
      intro j hj
      by_cases e : j=i
      · simpa [e] using on
      · exact pre j (by omega)

theorem square_enum (i : Nat) (hi : i<64) : ∃ a ∈ squares, index a=i := by
  have mem := List.mem_range.mpr hi
  rw [←enum,List.mem_map] at mem
  obtain ⟨s,h,e⟩ := mem
  exact ⟨s,enum_on s h,e⟩

theorem any_bit (ok : Nat → Bool) (x : U) :
    run ok 64 x=true ↔ ∃ a∈squares, bit x (index a)=true ∧ ok (index a)=true := by
  rw [loop ok x 64 0 64 rfl (Nat.le_refl _) (by intros;omega),←List.range_eq_range',List.any_eq_true]
  constructor
  · rintro ⟨i,h,pass⟩
    obtain ⟨r,on⟩ := List.mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := square_enum _ (List.mem_range.mp r)
    exact ⟨_,ha,on,pass⟩
  · rintro ⟨a,ha,on,pass⟩
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr (square_index_bound ha),on⟩,pass⟩

theorem nonzero (x : U) :
    (x != 0)=true ↔ ∃ a ∈ squares, bit x (index a)=true := by
  rw [bne_iff_ne]
  constructor
  · intro nz
    apply Decidable.byContradiction
    intro bad
    apply nz
    apply word_ext
    intro i hi
    obtain ⟨a,ha,rfl⟩ := square_enum _ hi
    rw [bit_z]
    exact Bool.eq_false_iff.mpr fun on => bad ⟨a,ha,on⟩
  · rintro ⟨a,_,on⟩ eq
    rw [eq,bit_z] at on
    contradiction

def close (b : BitSearch.Board) (g : Geo) (s c : Nat) :=
  ((g.take[c*64+s]! &&& b.pa) ||| (g.go[64+s]! &&& b.kn) ||| (g.go[256+s]! &&& b.ki)) &&& b.ours (1-c)
def rays (b : BitSearch.Board) (g : Geo) (s c : Nat) :=
  ((g.go[s]! &&& (b.ro ||| b.qu)) ||| (g.go[128+s]! &&& (b.bi ||| b.qu))) &&& b.ours (1-c)
def clear (b : BitSearch.Board) (g : Geo) (s a : Nat) :=
  g.between[a*64+s]! &&& (b.w ||| b.b)==0

private def visit [ForIn Id Mask Nat] (early : Bool) (x : U) (ok : Nat → Bool) : Bool := Id.run do
  if early then return true
  for a in Mask.mk x do
    if ok a then return true
  return false

private def finish (early : Bool) (z : Id Acc) : Bool :=
  if early then true else
    match (Id.run z).fst with
    | none => false
    | some a => a

private theorem visit_rule [ForIn Id Mask Nat] (early : Bool) (x : U) (ok : Nat → Bool) :
    visit early x ok = finish early (forIn (Mask.mk x) no (test ok)) := by
  cases early
  · simp only [visit,finish,Id.run,Id.bind_eq,Id.pure_eq,Bool.false_eq_true,if_false]
    change (match (forIn (Mask.mk x) no (test ok)).fst with
             | none => false
             | some v => v) = _
    cases (forIn (Mask.mk x) no (test ok)).fst <;> rfl
  · rfl

private theorem finish_rule (early : Bool) (x : U) (ok : Nat → Bool) (fuel : Nat) :
    finish early (foldBits (test ok) fuel x no) = (early || run ok fuel x) := by
  cases early
  · unfold finish run
    cases (Id.run (foldBits (test ok) fuel x no)).fst <;> rfl
  · rfl

private theorem attack_event (b : BitSearch.Board) (g : Geo) (s c : Nat) :
    b.attacked g s c = visit (close b g s c != 0) (rays b g s c) (clear b g s) := by rfl

theorem attacked_eq (b : BitSearch.Board) (g : Geo) (s c : Nat) :
    b.attacked g s c = ((close b g s c != 0) || run (clear b g s) 64 (rays b g s c)) := by
  rw [attack_event,visit_rule]
  exact finish_rule _ _ _ _

theorem attack_some (b : BitSearch.Board) (g : Geo) (s c : Nat) :
    b.attacked g s c=true ↔ ∃ a ∈ squares,
      (bit (close b g s c) (index a) || (bit (rays b g s c) (index a) && clear b g s (index a)))=true := by
  rw [attacked_eq,Bool.or_eq_true,nonzero,any_bit]
  simp only [Bool.or_eq_true,Bool.and_eq_true_iff]
  constructor
  · rintro (⟨a,h,l⟩|⟨a,h,r⟩)
    · exact ⟨a,h,.inl l⟩
    · exact ⟨a,h,.inr r⟩
  · rintro ⟨a,h,l|r⟩
    · exact .inl ⟨a,h,l⟩
    · exact .inr ⟨a,h,r⟩

#print axioms attack_some
end BitSearch.Correct.Physical.Scan
