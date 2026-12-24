import Stalemate.Bitboard.Rays.RayBase
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem ray_5_0 : test (5,0) := by decide +kernel
theorem ray_5_1 : test (5,1) := by decide +kernel
theorem ray_5_2 : test (5,2) := by decide +kernel
theorem ray_5_3 : test (5,3) := by decide +kernel
theorem ray_5_4 : test (5,4) := by decide +kernel
theorem ray_5_5 : test (5,5) := by decide +kernel
theorem ray_5_6 : test (5,6) := by decide +kernel
theorem ray_5_7 : test (5,7) := by decide +kernel
end BitSearch.Correct.Physical.Ray
