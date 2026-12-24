import Stalemate.Search.Memo.MemoEquiv

/-! Decoded C++ keys. For each identity the cell includes its position,
    its current type only if born a pawn, and the victim count only for a
    missing White man. Captured identities have no cell. A stale type byte
    for a dead pawn can safely distinguish additional keys. -/
namespace Chess.Cpp.MemoDFS
open Ledger Groups Kind

def ids := origins ++ (files.map fun x => (x,7)) ++ (files.map fun x => (x,6))

def locate (n : Node) (i : Sq) := squares.find? fun s =>
  (n.p.board s).isSome && decide ((n.l s).origin=i)

def varied (i : Sq) (z : Kind) :=
  if i.2=1 ∨ i.2=6 then some z else none

def tally (r : Config) (n : Node) (s : Sq) (c : Side) :=
  if c && (r.tg (n.l s).origin).isNone then (n.l s).paid else 0

abbrev Cell := Option (Sq × Option Kind × Nat)

def cell (r : Config) (n : Node) (i : Sq) : Cell :=
  (locate n i).map fun s =>
    let u := (n.p.board s).getD (white,pawn)
    (s,varied i u.2,tally r n s u.1)

variable {r : Config} {n u : Node} {b : Board} {l : Labels} {c : Side}
  {s i : Sq} {k z : Kind} {m : Move} {a : Label} {v : Man}

private theorem initial_data (home : start.board s = some v) :
    s ∈ squares ∧ s ∈ ids ∧ (v.2=pawn → s.2=1 ∨ s.2=6) ∧
      (v.2=king → s=(4,back v.1)) := by
  obtain ⟨x,y⟩ := s
  have hx : x ∈ files := by
    apply List.mem_range.mpr; dsimp
    have nx : ¬x ≥ 8 := by intro h; simp [start,h] at home
    omega
  have nx : ¬ x ≥ 8 := Nat.not_le.mpr (List.mem_range.mp hx)
  have officer : baseKind x ≠ pawn ∧ (baseKind x=king → x=4) := by
    have lt : x<8 := List.mem_range.mp hx
    unfold baseKind
    repeat first | split | constructor | contradiction | (solve | simp_all | omega)
  simp only [start,if_neg nx] at home
  split at home <;> try contradiction
  all_goals
    cases home
    simp [ids,origins,hx,mem_squares,show x<8 from List.mem_range.mp hx,
      white,black,back,officer.1]
    try exact officer.2

private theorem original (path : Journey 5 s v a) :
    ∃ z, start.board a.origin=some (v.1,z) ∧ (z=pawn ∨ v.2=z) ∧
      (v.2=king → z=king) := by
  induction path with
  | initial home => exact ⟨_,home,.inr rfl,id⟩
  | @moved p k m a prev ok ih =>
    obtain ⟨z,home,birth,king⟩ := ih
    refine ⟨z,home,?_⟩
    by_cases yes : promotes p.turn k m.dst=true
    · have isp : k=pawn := (of_decide_eq_true yes).1
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      have no := ok.1.1.2
      simp only [yes,if_true,decide_eq_true_eq] at no
      simp only [yes,if_true]
      exact ⟨.inl (birth.elim id (fun e => e.symm.trans isp)),fun eq => (no.2 eq).elim⟩
    · simp only [if_neg yes]; exact ⟨birth,king⟩
  | joint _ ih => exact ih

private theorem belongs (path : Journey 5 s v a) : s ∈ squares := by
  cases path with
  | initial home => exact (initial_data home).1
  | moved _ ok =>
    simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
    exact (mem_squares _).mpr ok.1.1.1.1.1.2
  | @joint c sh label _ => cases c <;> cases sh <;> decide

theorem royal_id (good : Valid 5 b l) (occ : b s=some (c,king)) :
    (l s).origin=(4,back c) := by
  obtain ⟨_,home,_,isk⟩ := original (good.path _ _ occ)
  exact (initial_data home).2.2.2 (isk rfl)

private theorem locate_eq (good : Valid 5 n.p.board n.l) (occ : n.p.board s=some v) :
    locate n (n.l s).origin = some s := by
  unfold locate
  cases e : List.find? _ squares with
  | none =>
    have ne := List.find?_eq_none.mp e s (belongs (good.path _ _ occ))
    simp [occ] at ne
  | some t =>
    have h := List.find?_some e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨_,seen⟩ := Option.isSome_iff_exists.mp h.1
    rw [good.distinct t s _ _ seen occ h.2]

private theorem cell_eq (good : Valid 5 n.p.board n.l) (occ : n.p.board s=some v)
    (r : Config) : cell r n (n.l s).origin =
    some (s,varied (n.l s).origin v.2,tally r n s v.1) := by
  simp [cell,locate_eq good occ,occ]

private theorem unpack {kind : Option Kind} {paid : Nat}
    (h : cell r n i=some (s,kind,paid)) :
    ∃ v, n.p.board s=some v ∧ (n.l s).origin=i ∧ varied i v.2=kind ∧ tally r n s v.1=paid := by
  cases atSq : locate n i with
  | none => simp [cell,atSq] at h
  | some t =>
    have f := List.find?_some atSq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp f.1
    simp [cell,atSq,seen] at h
    obtain ⟨rfl,z,p⟩ := h
    exact ⟨v,seen,f.2,z,p⟩

theorem move_across (g : Valid 5 n.p.board n.l) (h : Valid 5 u.p.board u.l)
    (eq : ids.map (cell r n) = ids.map (cell r u)) (occ : n.p.board s=some v) :
    u.p.board s=some v ∧ (u.l s).origin=(n.l s).origin ∧ tally r u s v.1=tally r n s v.1 := by
  obtain ⟨z,home,birth,_⟩ := original (g.path _ _ occ)
  have entry := cell_eq g occ r
  rw [List.map_inj_left.mp eq _ (initial_data home).2.1] at entry
  obtain ⟨v',seen,id,kind,pay⟩ := unpack entry
  obtain ⟨z',home',birth',_⟩ := original (h.path _ _ seen)
  rw [id,home] at home'
  obtain ⟨side,zs⟩ := Prod.mk.inj (Option.some.inj home')
  subst z'
  have same : v=v' := by
    apply Prod.ext side
    by_cases pawnBorn : z=pawn
    · simpa [varied,(initial_data home).2.2.1 pawnBorn] using kind.symm
    · exact (birth.resolve_left pawnBorn).trans (birth'.resolve_left pawnBorn).symm
  cases same
  exact ⟨seen,id,pay⟩

end Chess.Cpp.MemoDFS
