import Stalemate.Bitboard.Refinement.MaskDeltas
namespace BitSearch.Fast
open BitSearch.Correct

structure WhiteShape (b : Board) (m : Move) : Prop where
  len : b.idx.size=144
  id : m.id<16
  source : b.pos m.id<64
  dest : m.dst<64
  empty : bit b.w m.dst=false
  enemy : 16≤m.cap
  victim : m.cap<32 → b.pos m.cap<64
  ordinary : m.castle=32

structure BlackShape (b : Board) (m : Move) : Prop where
  len : b.idx.size=144
  id : 16≤m.id
  range : m.id<32
  source : b.pos m.id<64
  dest : m.dst<64
  victim : m.cap<32 → m.cap<16 ∧ b.pos m.cap<64
  rook : m.castle<32 → 16≤m.castle ∧ b.pos m.castle<64 ∧ rookTo m.dst<64

end BitSearch.Fast
