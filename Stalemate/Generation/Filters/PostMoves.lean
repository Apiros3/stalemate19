import Stalemate.Generation.Filters.PostJobs
/-! Matching distances. This filter allows a king its castled destination
    without a charge, and charges a promoted defender exactly five moves. -/
namespace Chess.Post.Match
open Ledger Kind Cpp Endpoint Generator.Cpp Reconstruct

variable {q : Pos} {l r : Labels} {n : Nat} {cs : Option Bool}
  {s o : Sq} {k : Kind} {who : Tag} {ms : List Move}

def kingD (x : Sq) :=
  min (distance king x (4,7)) (min (distance king x (2,7)) (distance king x (6,7)))

def moves (x : Sq) (z : Kind) (a : Tag) : Nat :=
  match a with
  | none => 5
  | some i =>
    if z=pawn then Tables.pawnD i.1 x
    else if z=king then kingD x
    else Tables.ride z i x

theorem king_low (on : s∈squares) (low : s.2<6) : 0<kingD s := by
  have pos (u : Sq) (hu : u ∈ squares) (high : u.2=7) : 0<distance king s u := by
    by_cases same : distance king s u=0
    · have eq := (distance_zero on hu).mp same
      rw [←eq] at high
      omega
    omega
  have a := pos (4,7) (by decide) rfl
  have b := pos (2,7) (by decide) rfl
  have c := pos (6,7) (by decide) rfl
  unfold kingD; omega

theorem positive (on : s∈squares) (legal : authentic s k who) (low : s.2<6) :
    0<moves s k who := by
  cases who with
  | none => exact (by decide : 0<5)
  | some a =>
    obtain ⟨hm,h⟩ := legal
    rcases h with ⟨rank,rfl⟩|⟨_,rfl,_⟩
    · have np : baseKind a.1 ≠ pawn := by unfold baseKind; repeat first | split | decide
      simp only [moves,if_neg np]
      split
      · exact king_low on low
      exact Tables.ride_pos on low (Deaths.birth_row hm).1 rank _
    · simp only [moves,if_true,Tables.pawnD]
      split <;> (try split) <;> omega

theorem unit_edges : Edges false ⟨fun _ => false,fun _ => 1⟩
    (sheet (Tables.weighted false (fun _ => 1))) :=
  ⟨fun _ on _ occ => Tables.first on occ,
   fun _ _ _ _ v ok side => Tables.legal_move (fun _ _ => rfl) v ok side,
   Tables.castle_joint (fun _ _ => rfl),fun _ _ => rfl,fun _ => Nat.le_refl _⟩

theorem ordinary_distance (s o : Sq) (k : Kind) :
    moves s k (some o) ≤ Tables.rate false (fun _ => 1) s k (some o) := by
  by_cases pawnNow : k=pawn
  · simp [moves,pawnNow,Tables.rate,Tables.pawnRate,Tables.fee]
  have empty : Tables.landings (fun _ => 1)=[] := by decide
  simp only [moves,Tables.rate,if_neg pawnNow,Tables.value,empty,Tables.cheapest,List.foldr_nil,
    Tables.direct,Tables.fee,Bool.false_eq_true,if_false]
  split
  · next kingNow =>
    subst k; simp [Tables.ride,kingD]; omega
  exact Nat.le_refl _

theorem distance_bound (pl : Plans cs (startAt n) birth ms q l) (people : Persons q l r)
    (live : alive q s) : moves s (Cover.colourAt q s) (man q r s) ≤ (l s).paid := by
  cases name : man q r s with
  | none => exact people.promotion live name
  | some o =>
    have room := bounded unit_edges (p:=startAt n) (initial_valid 5) pl.trace
      (by intro a ha z occ; simp [birth,unit_edges.initial a ha z occ])
    have occ : q.board s=some (black,Cover.colourAt q s) := by
      obtain ⟨k,e⟩ := live.2
      simp [Cover.colourAt,e]
    have cap := room s live.1 _ occ
    rw [sheet,weighted_cost,name] at cap
    exact Nat.le_trans (ordinary_distance _ _ _) (by simpa using cap)
  where
    weighted_cost :
        (Tables.weighted false (fun _ => 1)).cost s (Cover.colourAt q s)
          (ticket (l s).origin (Cover.colourAt q s)) =
          Tables.rate false (fun _ => 1) s (Cover.colourAt q s) (man q r s) := by
      simp only [Tables.weighted,man,ticket,people.origin]

#print axioms distance_bound
end Chess.Post.Match
