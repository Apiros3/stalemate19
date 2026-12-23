import PostMoves
import PostGet
/-! Export uncompressed mask thresholds to an independent C++ consumer. -/
open Chess Chess.Ledger Chess.Cpp Chess.Post Chess.Post.Tables Chess.Kind

def main : IO Unit := do
  for i in origins do
    let k := if i.2=1 then pawn else baseKind i.1
    for xx in [:64] do
      let s := decodeSq xx
      let low := Chess.Generator.Cpp.Cover.cheap s
      let d := Match.moves s k (some i)
      let mut out := s!"{index i} {xx} {low} {d}"
      for strong in [true,false] do
        let base := if k=pawn then Tables.fee strong (pawnD i.1 s) else direct strong k i s
        out := out ++ s!" {base}"
        for h in origins do
          let next := if k=pawn then pawnVisit strong (fun _ => 0) i.1 h s
            else visit strong (fun _ => 0) k i h s
          out := out ++ s!" {next}"
      IO.println out
