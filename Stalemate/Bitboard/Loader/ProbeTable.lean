import Stalemate.Bitboard.Loader.ProbeHome
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Generator.Scan BitSearch.Fast Chess.Ledger

structure GroupRep (g : BitSearch.Group) (h : Chess.Groups.Group) : Prop where
  opts : ∀ s∈squares, bit g.opts (index s)=decide (s∈h.opt)
  on : ∀ s∈h.opt, s∈squares
  nd : h.opt.Nodup
  kind : (g.kind=6 ∧ h.kind=none) ∨ (g.kind=2 ∧ h.kind=some .bishop) ∨
    (g.kind=0 ∧ h.kind=some .rook)

inductive Paired : List BitSearch.Group → List Chess.Groups.Group → Prop where
  | nil : Paired [] []
  | cons {g h gs hs} : GroupRep g h → Paired gs hs → Paired (g::gs) (h::hs)

structure Loaded (cfg : BitSearch.Config) (r : Chess.Cpp.Config) : Prop where
  block : ∀ s∈squares, bit cfg.block (index s)=decide (s∈r.block)
  on : ∀ s∈r.block, s∈squares
  nd : r.block.Nodup
  groups : Paired cfg.groups.toList r.groups
  options : ∀ g∈r.groups, ∀ s∈g.opt, s∈squares

end BitSearch.Correct.Physical
