import Chess
namespace Chess
open Kind
def xy (n : Nat) : Sq := (n%8, n/8)
def mv (a b : Nat) : Move := ⟨xy a,xy b,queen⟩
-- 1.e3 a5 2.Qh5 Ra6 3.Qxa5 h5 4.Qxc7 Rah6 5.h4 f6
-- 6.Qxd7+ Kf7 7.Qxb7 Qd3 8.Qxb8 Qh7 9.Qxc8 Kg6 10.Qe6
def loyd : List Move := [
  mv 12 20, mv 48 32, mv 3 39, mv 56 40, mv 39 32, mv 55 39,
  mv 32 50, mv 40 47, mv 15 31, mv 53 45, mv 50 51, mv 60 53,
  mv 51 49, mv 59 19, mv 49 57, mv 19 55, mv 57 58, mv 53 46, mv 58 44]

#eval endsStale loyd
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem loyd_is_stalemate : endsStale loyd = true := by decide +kernel
theorem upper : possibleAt 19 := ⟨loyd, rfl, loyd_is_stalemate⟩
#print axioms upper
end Chess
