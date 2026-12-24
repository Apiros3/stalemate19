import Stalemate.Bitboard.Rays.RayBase
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem ray_6_0 : test (6,0) := by decide +kernel
theorem ray_6_1 : test (6,1) := by decide +kernel
theorem ray_6_2 : test (6,2) := by decide +kernel
theorem ray_6_3 : test (6,3) := by decide +kernel
theorem ray_6_4 : test (6,4) := by decide +kernel
theorem ray_6_5 : test (6,5) := by decide +kernel
theorem ray_6_6 : test (6,6) := by decide +kernel
theorem ray_6_7 : test (6,7) := by decide +kernel
end BitSearch.Correct.Physical.Ray
