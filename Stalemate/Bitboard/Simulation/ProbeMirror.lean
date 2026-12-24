import Stalemate.Bitboard.Simulation.ProbeShape
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1050000
set_option maxRecDepth 38000

variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {s t i : Sq} {z k : Kind} {src dst : U}

theorem captured_on (hs : s∈squares) (ht : t∈squares) (p : Pos) (k z : Kind) :
    victim p k ⟨s,t,z⟩∈squares := by
  rw [victim];split
  · exact (mem_squares _).mpr ⟨((mem_squares _).mp ht).1,((mem_squares _).mp hs).2⟩
  · exact ht

theorem who_location (h : Aligned r x n v) (hi : i∈ids) (hs : s∈squares) :
    x.b.who (index s)=Memo.number i ↔ locate n i=some s := by
  have lt := square_index_bound hs
  have j := Memo.number_lt _ hi
  have pos := h.layout.pos i hi
  rw [Memo.locationByte] at pos
  constructor
  · intro who
    have bound : x.b.who (index s)<32 := by rw [who];exact j
    have loc : x.b.pos (x.b.who (index s))=index s := h.whole.ok.there _ lt bound
    rw [who,pos] at loc
    cases e : locate n i with
    | none =>
      rw [e] at loc
      change 64=index s at loc
      omega
    | some q =>
      rw [e] at loc
      exact congrArg some (square_index_unique (loc_info e).1 hs loc)
  · intro located
    rw [located] at pos
    change x.b.pos _=index s at pos
    rw [←pos]
    exact h.whole.ok.back _ j (show x.b.pos _<64 by rwa [pos])

theorem issued_regular {b : BitSearch.Board} {g : Geo} {c a u z : Nat}
    (ha : a<64) (hu : u<64) (own : bit (b.ours c) a=true)
    (aim : bit (shots b g c dst a) u=true) (jump : unobstructed b g c a u=true)
    (pr : if ascends b a u then z ∈ [3,0,2,1] else z=6) :
    Issued g b c (regularMove b a u z) := by
  simp only [shots,bit_and,bit_not _ hu,bit_or,Bool.and_eq_true,Bool.not_eq_true',
    Bool.or_eq_false_iff] at aim
  refine .normal a u z ha hu own aim.2.2.1 aim.2.2.2 aim.1 ?_ pr
  unfold unobstructed at jump
  exact fun bad => bne_iff_ne.mp bad (beq_iff_eq.mp jump)

theorem matched_regular (h : Aligned r x n v) (hs : s∈squares) (ht : t∈squares)
    (own : n.p.board s=some (n.p.turn,k)) (go : motion n.p k s t=true)
    (cap : regCap x.b (index s) (index t)=x.b.who (index (victim n.p k ⟨s,t,z⟩))) :
    Matched n (regularMove x.b (index s) (index t)
      (if promotes n.p.turn k t then pieceIndex z else 6)) k ⟨s,t,z⟩ := by
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · intro i hi
    rw [regularMove]
    dsimp only
    rw [who_location h hi hs]
    refine ⟨?_, fun org => loc_at h.book.valid hs own org⟩
    intro loc
    obtain ⟨_,_,_,org⟩ := (loc_info loc).2
    exact org
  · intro i hi
    have bound := Memo.number_lt i hi
    simp [regularMove,no_joint go,show 32≠Memo.number i by omega]
  · intro i hi
    simp only [regularMove,cap]
    exact who_location h hi (captured_on hs ht _ _ _)

#print axioms matched_regular
end BitSearch.Correct.Physical
