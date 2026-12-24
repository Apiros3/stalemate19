import Stalemate.Bitboard.Rays.RayBase
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem ray_4_0 : test (4,0) := by decide +kernel
theorem ray_4_1 : test (4,1) := by decide +kernel
theorem ray_4_2 : test (4,2) := by decide +kernel
theorem ray_4_3 : test (4,3) := by decide +kernel
theorem ray_4_4 : test (4,4) := by decide +kernel
theorem ray_4_5 : test (4,5) := by decide +kernel
theorem ray_4_6 : test (4,6) := by decide +kernel
theorem ray_4_7 : test (4,7) := by decide +kernel
end BitSearch.Correct.Physical.Ray
