import Stalemate.Search.Survivors.SurvivorPaths

/-! Victim-specific obstacles in deaths.h. The moving castling rook may
    be screened by the king on its post-castling reference square. Only
    paths of missing identities are queried by the writes. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor
open scoped Deaths.FiniteTests
noncomputable section
attribute [local irreducible] levels

variable {cs : Option Bool} {tg : Targets} {extra : Sq → Bool} {a s : Sq}
    {q : Pos} {l : Labels} {d : Deaths.Table}

/-- A surviving promoted pawn is omitted by potential.h while it builds
    dest. It becomes an additional possible victim, which is harmless. -/
def missing (tg : Targets) (a : Sq) : Bool :=
  match tg a with
  | none => true
  | some t => decide (a.2=1 ∧ t.kind≠Kind.pawn)

def obstacles (cs : Option Bool) (tg : Targets) (extra : Sq → Bool)
    (a u : Sq) : Bool :=
  walls cs tg extra a u ||
  (involved cs a && decide (a≠(4,0) ∧ Home cs tg extra (4,0) ∧ u=refSquare cs (4,0)))

def grid (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) :=
  build cs (obstacles cs tg extra)

theorem geom (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) :
    Geometry (grid cs tg extra) := built _ _

theorem homes (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) :
    HomeRule (grid cs tg extra) tg extra := by
  intro i _ u _ hit
  change obstacles cs tg extra i u=true at hit
  simp only [obstacles,walls,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  change ∃ b, b≠i ∧ Home cs tg extra b ∧ u=refSquare cs b ∧
    (involved cs b=true → involved cs i=true)
  rcases hit with ⟨b,diff,⟨ok,off⟩,same⟩ | ⟨inPair,diff,stay,same⟩
  · exact ⟨b,diff,ok,same,by rw [off]; simp⟩
  · exact ⟨(4,0),Ne.symm diff,stay,same,fun _ => inPair⟩

theorem absent (lost : missing tg a = true) : ¬Home cs tg extra a := by
  rintro ⟨_,_,_,z,eq,plain⟩
  simp [missing,eq] at lost
  exact lost.2 (plain lost.1)

/-- For missing men the omitted self-obstacle and king self-case are
    impossible, so the mask equals fixed plus the conditional king bit. -/
theorem mask_for_missing (lost : missing tg a=true) :
    obstacles cs tg extra a s=true ↔
      (∃ b, fixed cs tg extra b ∧ s=refSquare cs b) ∨
      (involved cs a=true ∧ Home cs tg extra (4,0) ∧ s=refSquare cs (4,0)) := by
  simp only [obstacles,walls,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨b,_,ok⟩ | ⟨pair,_,king⟩)
    · exact .inl ⟨b,ok⟩
    · exact .inr ⟨pair,king⟩
  · rintro (⟨b,ok,u⟩ | ⟨pair,king,u⟩)
    · exact .inl ⟨b,fun h => absent lost (h ▸ ok.1),ok,u⟩
    · exact .inr ⟨pair,fun h => absent lost (h.symm ▸ king),king,u⟩

theorem pawn_ref (cs : Option Bool) (row : a.2=1) : refSquare cs a=a := by
  apply (original_ref (mode:=cs) ?_).1
  rcases cs with _|(_|_) <;> simp [involved,corner,white,back] <;>
    constructor <;> intro h <;> rw [h] at row <;> contradiction

theorem pawn_low (row : a.2=1) (reach : d.reach a s ≤ 9) (low : s.2 ≤ 1) :
    a=s := by
  simp only [Deaths.Table.reach,row,if_true,distance,pawnTravel,deltaCoord] at reach
  apply Prod.ext <;> split at reach <;> arith

theorem zero_reach (ha : a ∈ origins) (vanish : (grid cs tg extra).reach a s = 0) :
    s=refSquare cs a := by
  rcases (birth_row ha).2 with row|row
  · rw [Deaths.Table.reach, if_neg (by arith)] at vanish
    change levels (refSquare cs a) _ 9 s=0 at vanish
    have hit := frontier (by decide : 0≤9) vanish (by decide)
    rw [levels] at hit
    split at hit
    · assumption
    · contradiction
  · rw [pawn_ref cs row]
    simp only [Deaths.Table.reach,row,if_true,distance,pawnTravel,deltaCoord] at vanish
    apply Prod.ext <;> split at vanish <;> (try split at vanish) <;> arith

theorem pawn_unblocked (ha : a ∈ origins) (row : a.2=1) (hs : s ∈ squares)
    (reach : (grid cs tg extra).reach a s ≤ 9) :
    (grid cs tg extra).obstacle a s=false := by
  apply Bool.eq_false_iff.mpr
  intro obst
  have neutral : involved cs a=false := by
    rcases cs with _|(_|_) <;> simp [involved,corner,white,back] <;>
      constructor <;> intro h <;> rw [h] at row <;> contradiction
  obtain ⟨b,diff,home,same,blocked⟩ := homes _ _ _ _ ha _ hs obst
  have never : involved cs b=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have bad : involved cs a=true := blocked h
    rw [neutral] at bad; contradiction
  change s=refSquare cs b at same
  rw [(original_ref never).1] at same
  have rank := (birth_row home.1).2
  rw [same] at reach
  exact diff (pawn_low row reach (by arith)).symm

#print axioms pawn_unblocked
end
end Chess.Cpp.Victim
