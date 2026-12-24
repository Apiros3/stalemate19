import Stalemate.Search.Reference.SearchKnight
namespace Chess.Cpp
open Kind Ledger
variable {p : Pos} {k : Kind} {s t u : Sq} {m : Move}
set_option maxHeartbeats 0

theorem distance_zero (hs : s ∈ squares) (ht : t ∈ squares) :
    distance k s t = 0 ↔ s=t := by
  cases k with
  | knight => exact hop_zero hs ht
  | pawn =>
    simp only [distance,pawnTravel,deltaCoord,Prod.ext_iff]
    split <;> (try split) <;> arith
  | king =>
    simp only [distance,officerDistance,kingTravel,deltaCoord,Prod.ext_iff]
    arith
  | bishop =>
    simp only [distance,officerDistance,quickTravel]
    by_cases eq : s=t
    · simp [eq]
    · simp [eq]; repeat first | split | decide
  | rook | queen =>
    simp only [distance,officerDistance,quickTravel]
    by_cases eq : s=t
    · simp [eq]
    · simp [eq]; split <;> decide

theorem dist_le_99 (hs : s ∈ squares) (ht : t ∈ squares) :
    distance k s t ≤ 99 := by
  have i := (mem_squares _).mp hs
  have j := (mem_squares _).mp ht
  cases k <;> simp only [distance,pawnTravel,hops,officerDistance,quickTravel,kingTravel,deltaCoord]
  all_goals repeat first | split | arith

theorem officer_triangle (step : OfficerStep k s t) (hu : u ∈ squares) :
    distance k s u ≤ distance k t u + 1 := by
  have attack := step.2.2.2
  cases k with
  | pawn => exact (step.2.2.1 rfl).elim
  | knight => exact hop_triangle step hu
  | king =>
    simp only [attacks,near,one,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at attack
    simp only [distance,officerDistance,kingTravel,deltaCoord]
    arith
  | bishop =>
    have ray : diag s t=true := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp attack).2).1
    have same : colour s = colour t := by
      have shape := of_decide_eq_true ray
      unfold colour
      arith
    by_cases done : t=u
    · rw [←done]
      simp [distance,officerDistance,same,quickTravel,ray]
      split <;> decide
    · simp only [distance,officerDistance,same,quickTravel,if_neg done]
      repeat first | split | arith
  | rook | queen =>
    have ray := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp attack).2).1
    by_cases done : t=u
    · rw [←done]
      simp [distance,officerDistance,quickTravel,ray]
      split <;> decide
    · simp only [distance,officerDistance,quickTravel,if_neg done]
      repeat first | split | arith

theorem pawn_triangle (ok : allowed p pawn m=true) (whiteTurn : p.turn=white) (hu : u ∈ squares) :
    distance pawn m.src u ≤ distance pawn m.dst u + 1 := by
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,if_true,pawnOK,whiteTurn,nextRank,home,front,white,one,Bool.true_eq,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
  simp only [distance,pawnTravel,deltaCoord]
  have hi := (mem_squares _).mp hu
  split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> repeat first | split | arith

#print axioms all_hops
#print axioms officer_triangle
#print axioms pawn_triangle
end Chess.Cpp
