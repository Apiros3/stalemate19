import Stalemate.Generation.Setup.ScanRates
/-! The two loaders agree on the block mask, piece tags, and the set of
    destinations for each group. Test each promotion alternative. -/
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Generator.Scan BitSearch.Fast Chess.Ledger

def sameSet (word : U) (xs : List Sq) :=
  decide (xs.Nodup) &&
    xs.all inside && squares.all fun s => bit word (index s) == decide (s∈xs)

def checkPairs : List BitSearch.Group → List Chess.Groups.Group → Bool
  | [],[] => true
  | g::gs,h::hs => sameSet g.opts h.opt &&
    decide ((g.kind=6 ∧ h.kind=none) ∨ (g.kind=2 ∧ h.kind=some .bishop) ∨
      (g.kind=0 ∧ h.kind=some .rook)) && checkPairs gs hs
  | _,_ => false

def checkedTables (cfg : BitSearch.Config) (r : Chess.Cpp.Config) :=
  sameSet cfg.block r.block && checkPairs cfg.groups.toList r.groups

def checkedTable (x : Raw) :=
  targetCodes x && decide (0≤getF x 4) &&
  checkedTables (config geometry x Propose.blank) (fromInput x Propose.blank)

def checkedRowTables (x : Raw) := (Chess.Cpp.alternatives x).all checkedTable

end BitSearch.Correct.Physical
