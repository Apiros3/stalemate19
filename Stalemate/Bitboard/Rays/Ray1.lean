import Stalemate.Bitboard.Rays.RayBase
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem ray_1_0 : test (1,0) := by decide +kernel
theorem ray_1_1 : test (1,1) := by decide +kernel
theorem ray_1_2 : test (1,2) := by decide +kernel
theorem ray_1_3 : test (1,3) := by decide +kernel
theorem ray_1_4 : test (1,4) := by decide +kernel
theorem ray_1_5 : test (1,5) := by decide +kernel
theorem ray_1_6 : test (1,6) := by decide +kernel
theorem ray_1_7 : test (1,7) := by decide +kernel
end BitSearch.Correct.Physical.Ray
