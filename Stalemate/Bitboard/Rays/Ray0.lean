import Stalemate.Bitboard.Rays.RayBase
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem ray_0_0 : test (0,0) := by decide +kernel
theorem ray_0_1 : test (0,1) := by decide +kernel
theorem ray_0_2 : test (0,2) := by decide +kernel
theorem ray_0_3 : test (0,3) := by decide +kernel
theorem ray_0_4 : test (0,4) := by decide +kernel
theorem ray_0_5 : test (0,5) := by decide +kernel
theorem ray_0_6 : test (0,6) := by decide +kernel
theorem ray_0_7 : test (0,7) := by decide +kernel
end BitSearch.Correct.Physical.Ray
