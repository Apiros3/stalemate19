import Stalemate.Bitboard.Rays.RayBase
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem ray_7_0 : test (7,0) := by decide +kernel
theorem ray_7_1 : test (7,1) := by decide +kernel
theorem ray_7_2 : test (7,2) := by decide +kernel
theorem ray_7_3 : test (7,3) := by decide +kernel
theorem ray_7_4 : test (7,4) := by decide +kernel
theorem ray_7_5 : test (7,5) := by decide +kernel
theorem ray_7_6 : test (7,6) := by decide +kernel
theorem ray_7_7 : test (7,7) := by decide +kernel
end BitSearch.Correct.Physical.Ray
