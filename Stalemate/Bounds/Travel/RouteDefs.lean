import Stalemate.Chess.Minimum
namespace Chess.Route
def targets : List Sq := [20,32,50,31,51,49,57,58,44].map xy
def allowedDst (s : Sq) := s ∈ targets
def restricted (p : Pos) (m : Move) := p.turn = white → allowedDst m.dst

def visits : Side → List Move → List Sq
  | _, [] => []
  | c, m::ms => if c=white then m.dst :: visits (!c) ms else visits (!c) ms
end Chess.Route
