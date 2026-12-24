import Stalemate.Search.Captures.DeathTracks
import Stalemate.Search.Reference.SearchWalls
namespace Chess.Cpp.Deaths
open Ledger Kind Groups

/-- These are the three writes into costs in deaths.h. The actual C++
    minimum may be cheaper if some other missing identity can reach s. -/
structure Writes (f : Surface) (tg : Targets) (d : Table) (room : Nat) : Prop where
  direct : ∀ a ∈ origins, tg a=none → ∀ s ∈ squares,
    d.reach a s ≤ room → d.reach a s ≤ 9 → f.death s ≤ d.reach a s
  promoted : ∀ a ∈ origins, tg a=none → a.2=1 → 6 ≤ room →
    ∀ s ∈ squares, d.obstacle a s=false → f.death s ≤ 6

/-- At every prefix, any designated obstacle to a given walk is occupied
    by a different friendly man. The castling rook can only start its walk
    after the castle, so its king may act as a blocker then. -/
inductive Screens (d : Table) : Option Bool → Pos → Labels → List Move → Prop
  | nil {p l} : Screens d none p l []
  | cons {p l k m rem ms} (ok : allowed p k m=true)
      (permit : possibleCastle (after p k m) rem=true)
      (blocked : Blocked d (earlier p k m rem) p l)
      (tail : Screens d rem (after p k m) (record 5 p l k m) ms) :
      Screens d (earlier p k m rem) p l (m::ms)

variable {d : Table} {p q : Pos} {k z : Kind} {l out : Labels} {m : Move}
  {s a : Sq} {pending rem : Option Bool} {ms : List Move} {sh : Bool}
  {f : Surface} {tg : Targets} {room : Nat}

theorem Screens.step (screens : Screens d (earlier p k m rem) p l (m::ms))
    (ok : allowed p k m=true) (perm : possibleCastle (after p k m) rem=true) :
    Blocked d (earlier p k m rem) p l ∧
    Screens d rem (after p k m) (record 5 p l k m) ms := by
  generalize eq : earlier p k m rem = maybe at screens
  cases screens with
  | @cons _ _ z _ more _ other grant shield next =>
    have same := (mover ok).symm.trans (mover other)
    cases same
    have restore : rem=more := by
      unfold earlier at eq
      split at eq
      · next h =>
        rw [castle_last ok h.1 h.2 perm]
        exact (castle_last ok h.1 h.2 grant).symm
      · exact eq
    cases restore
    exact ⟨shield,next⟩

theorem victim_free (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (side : p.turn=black)
    (occ : p.board (victim p k m)=some (white,z))
    (perm : possibleCastle (after p k m) rem=true)
    (kept : tg (4,0)≠none) (gone : tg (l (victim p k m)).origin=none) :
    involved rem (l (victim p k m)).origin=false := by
  cases rem with
  | none => rfl
  | some sh =>
    simp only [possibleCastle,after,Bool.and_eq_true,decide_eq_true_eq] at perm
    obtain ⟨rookAt,tag⟩ := (clean sh perm.1).2
    simp only [involved,decide_eq_false_iff_not]
    rintro (kingId|rookId)
    · rw [kingId] at gone; contradiction
    · have same := g.distinct _ _ _ _ occ rookAt (by rw [tag];exact rookId)
      by_cases ep : takeEP p k m=true
      · have rank := (direct_ep ok side ep).2.1
        simp [victim,ep,rank,corner,white,back] at same
      · rw [victim,if_neg ep] at same
        exact perm.2.2.2 same

theorem capture_bound (costs : Writes f tg d room) (g : Valid 5 p.board l)
    (clean : Pristine p l) (ok : allowed p k m=true) (side : p.turn=black)
    (live : Alive tg (after p k m) (record 5 p l k m))
    (perm : possibleCastle (after p k m) rem=true)
    (kept : tg (4,0)≠none) (track : Tracks d rem p l)
    (shield : Blocked d rem p l) (ep : EnPassant p l)
    (budget : Limit tg room p l (m::ms)) (small : room ≤ 9)
    (hit : (p.board (victim p k m)).isSome=true) :
    f.death m.dst ≤ (l (victim p k m)).paid ∧ f.death m.dst ≤ 9 := by
  rcases enemy_only ok with empty|⟨z,occ⟩
  · simp [empty] at hit
  rw [side] at occ
  change p.board (victim p k m)=some (white,z) at occ
  have gone := live.victim_ok g ok side
  simp [occ] at gone
  have no := victim_free g clean ok side occ perm kept gone
  have low := track _ _ occ no
  have spend := budget _ _ occ gone
  have mem := in_origins g occ
  have dst := (moveData ok).2.1
  have basic (reach : d.reach (l (victim p k m)).origin m.dst ≤ (l (victim p k m)).paid) :
      f.death m.dst ≤ (l (victim p k m)).paid ∧ f.death m.dst ≤ 9 := by
    have price := costs.direct _ mem gone _ dst (by arith) (by arith)
    arith
  by_cases special : takeEP p k m=true
  · obtain ⟨rt,rs,token⟩ := direct_ep ok side special
    obtain ⟨id,paid⟩ := ep _ side token
    apply basic
    rw [victim,if_pos special,rs,id]
    simpa [Table.reach,distance,pawnTravel,rt,deltaCoord] using paid
  · have normal : victim p k m=m.dst := by rw [victim,if_neg special]
    rcases (birth_row mem).2 with row|row
    · have path := low.2 row (by arith)
      apply basic
      rw [Table.reach,if_neg (by arith),←normal]
      arith
    · rcases (low.1 row).1 with direct|promoted
      · apply basic
        rw [Table.reach,if_pos row,←normal]
        exact direct
      · have clear : d.obstacle (l (victim p k m)).origin m.dst=false := by
          apply Bool.eq_false_iff.mpr
          intro used
          obtain ⟨_,_,ne⟩ := shield _ _ occ no _ dst used
          exact ne (by rw [normal])
        have price := costs.promoted _ mem gone row (by arith) _ dst clear
        arith

end Chess.Cpp.Deaths
