import Stalemate.Generation.Fees.FeePrefix

/- The first origin naming a destination wins, including on duplicate
   targets. Build the lookup by overwriting in reverse order. -/
namespace Chess.Generator.Scan.Rapid.Origin
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim Chess.Cpp.Victim.Exec
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

def build (tg : Targets) : List Sq → Array (Option Sq)
  | [] => Array.replicate 64 none
  | a::l =>
    let v := build tg l
    match tg a with
    | none => v
    | some i =>
      if inside i.square then v.setIfInBounds (index i.square) (some a) else v

theorem build_size (tg : Targets) (l : List Sq) : (build tg l).size=64 := by
  induction l with
  | nil => simp [build]
  | cons a l ih =>
    cases h : tg a <;> simp only [build,h]
    · exact ih
    · split <;> simp [ih]

theorem build_ok (tg : Targets) (l : List Sq) {s : Sq} (hs : s∈squares) :
    (build tg l)[index s]? = some (l.find? fun a => (tg a).any fun t => decide (t.square=s)) := by
  induction l with
  | nil => simp [build,Array.getElem?_replicate,Fast.square_lt hs]
  | cons a l ih =>
    cases h : tg a with
    | none => simp [build,h,ih]
    | some t =>
      by_cases eq : t.square=s
      · have insideS : inside s=true := by simpa [inside,mem_squares] using hs
        simp [build,h,eq,insideS,Array.getElem?_setIfInBounds,build_size,Fast.square_lt hs]
      · simp only [build,h,List.find?_cons,Option.any_some,decide_eq_false eq]
        split
        · next h =>
          have on : t.square∈squares := by simpa [inside,mem_squares] using h
          rw [Array.getElem?_setIfInBounds,if_neg (Fast.diff_index on hs eq)]
          exact ih
        · exact ih

@[noinline] def owners (tg : Targets) : Box (Option Sq) :=
  let v := build tg origins
  ⟨fun s => if inside s then v[index s]?.getD none else holder tg s⟩

theorem owners_eq (tg : Targets) : (owners tg).run=holder tg := by
  funext s
  simp only [owners]
  split
  · next h =>
    have on : s∈squares := by simpa [inside,mem_squares] using h
    rw [build_ok _ _ on]
    rfl
  · rfl

theorem named {tg : Targets} {s a : Sq} (h : holder tg s=some a) :
    a∈origins ∧ ∃ z, tg a=some ⟨s,z⟩ := by
  refine ⟨List.mem_of_find?_eq_some h,?_⟩
  have m := List.find?_some h
  cases hit : tg a with
  | none => simp [hit] at m
  | some t =>
    obtain ⟨p,z⟩ := t
    simp [hit] at m
    rw [m]
    exact ⟨z,rfl⟩

theorem find_from {tg : Targets} {s a : Sq} {z : Kind}
    (h : findWhite (position tg) (identities tg) a = some (s,z)) :
    s∈squares ∧ holder tg s=some a ∧ tg a=some ⟨s,z⟩ := by
  obtain ⟨hs,b,l⟩ := findWhite_info h
  cases hit : holder tg s with
  | none => simp [position,hit] at b
  | some o =>
    obtain ⟨_,u,hu⟩ := named hit
    simp [position,hit,hu] at b
    simp [identities,hit] at l
    subst o; subst u
    exact ⟨hs,rfl,hu⟩

theorem find_to {tg : Targets} {s a : Sq} {z : Kind}
    (hs : s∈squares) (hit : holder tg s=some a) (ht : tg a=some ⟨s,z⟩) :
    findWhite (position tg) (identities tg) a = some (s,z) := by
  cases h : findWhite (position tg) (identities tg) a with
  | none =>
    simp [findWhite,List.find?_eq_none] at h
    have bad := h s.1 s.2 hs (by simp [identities,hit]) z
    exact False.elim (bad (by simp [position,hit,ht]))
  | some y =>
    obtain ⟨t,k⟩ := y
    have ht' := (find_from h).2.2
    rw [ht] at ht'
    simp at ht'
    rw [ht'.1,ht'.2]

def fixed (tg : Targets) (own : Sq → Option Sq) (a : Sq) : Option Target :=
  (tg a).filter fun t => inside t.square && decide (own t.square=some a)

theorem fixed_eq (tg : Targets) :
    fixed tg (holder tg)=actual (position tg) (identities tg) := by
  funext a
  unfold fixed actual
  cases h : findWhite (position tg) (identities tg) a with
  | some y =>
    obtain ⟨t,k⟩ := y
    obtain ⟨hs,ho,hk⟩ := find_from h
    have ht : inside t=true := by simpa [inside,mem_squares] using hs
    simp [hk,ho,ht]
  | none =>
    cases ht : tg a with
    | none => rfl
    | some t =>
      have no : ¬(inside t.square=true ∧ holder tg t.square=some a) := by
        rintro ⟨hs,ho⟩
        have on : t.square∈squares := by simpa [inside,mem_squares] using hs
        exact Option.noConfusion (h.symm.trans (find_to on ho ht))
      simp [Option.filter,no]

def initial (d : Deaths.Table) (tg : Targets) :=
  origins.all fun a => (tg a).all fun t =>
    decide ((a.2=1 → t.kind=pawn) → d.reach a t.square ≤ 9)

theorem initial_eq (d : Deaths.Table) (tg : Targets) :
    initial d (actual (position tg) (identities tg)) = initOK d (position tg) (identities tg) := by
  apply Bool.eq_iff_iff.mpr
  rw [init_eq,initial,List.all_eq_true]
  constructor
  · intro good
    constructor
    · rintro a s ⟨_,f,_⟩
      exact MemoDFS.square_index_bound (findWhite_info f).1
    · rintro a b s ⟨_,f,_⟩ ⟨_,g,_⟩
      exact (findWhite_info f).2.2.symm.trans (findWhite_info g).2.2
    · rintro a s ⟨z,f,plain⟩
      obtain ⟨_,hit,_⟩ := find_from f
      have act := good a (named hit).1
      simp [actual,f,plain] at act
      exact act.resolve_left (fun h => h.2 (plain h.1))
  · intro good a _
    unfold actual
    cases hit : findWhite (position tg) (identities tg) a with
    | none => rfl
    | some t =>
      obtain ⟨s,z⟩ := t
      exact decide_eq_true fun h => good.short a s ⟨z,hit,h⟩

def codes (tg : Targets) :=
  origins.map fun a => ((tg a).map fun t => encode a t.square t.kind).getD (-1)

theorem codes_eq (q : Pos) (l : Labels) : codes (actual q l)=signature q l := by
  unfold codes signature
  apply List.map_congr_left
  intro a _
  rw [field_find,actual,Option.map_map];rfl

#print axioms owners_eq
#print axioms fixed_eq
#print axioms initial_eq
end Chess.Generator.Scan.Rapid.Origin
