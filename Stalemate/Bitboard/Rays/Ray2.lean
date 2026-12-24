import Stalemate.Bitboard.Rays.RayBase
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem ray_2_0 : test (2,0) := by decide +kernel
theorem ray_2_1 : test (2,1) := by decide +kernel
theorem ray_2_2 : test (2,2) := by decide +kernel
theorem ray_2_3 : test (2,3) := by decide +kernel
theorem ray_2_4 : test (2,4) := by decide +kernel
theorem ray_2_5 : test (2,5) := by decide +kernel
theorem ray_2_6 : test (2,6) := by decide +kernel
theorem ray_2_7 : test (2,7) := by decide +kernel
end BitSearch.Correct.Physical.Ray
