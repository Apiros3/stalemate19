import Stalemate.Bitboard.Rays.RayBase
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem ray_3_0 : test (3,0) := by decide +kernel
theorem ray_3_1 : test (3,1) := by decide +kernel
theorem ray_3_2 : test (3,2) := by decide +kernel
theorem ray_3_3 : test (3,3) := by decide +kernel
theorem ray_3_4 : test (3,4) := by decide +kernel
theorem ray_3_5 : test (3,5) := by decide +kernel
theorem ray_3_6 : test (3,6) := by decide +kernel
theorem ray_3_7 : test (3,7) := by decide +kernel
end BitSearch.Correct.Physical.Ray
