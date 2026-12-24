import Stalemate.Chess.Minimum
namespace Chess

def flipRank (y : Nat) : Nat := if y < 8 then 7-y else y
def mirrorSq (a : Sq) : Sq := (a.1,flipRank a.2)
def mirrorMove (m : Move) : Move := ⟨mirrorSq m.src, mirrorSq m.dst, m.promote⟩
def mirrorMan (x : Man) : Man := (!x.1,x.2)
def mirrorBoard (b : Board) : Board := fun a => (b (mirrorSq a)).map mirrorMan
def mirror (p : Pos) : Pos where
  board := mirrorBoard p.board
  turn := !p.turn
  royal := fun c => mirrorSq (p.royal (!c))
  rights := fun c => p.rights (!c)
  ep := p.ep.map mirrorSq
end Chess
