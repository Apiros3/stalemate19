import Stalemate.Bitboard.Rays.Ray0
import Stalemate.Bitboard.Rays.Ray1
import Stalemate.Bitboard.Rays.Ray2
import Stalemate.Bitboard.Rays.Ray3
import Stalemate.Bitboard.Rays.Ray4
import Stalemate.Bitboard.Rays.Ray5
import Stalemate.Bitboard.Rays.Ray6
import Stalemate.Bitboard.Rays.Ray7
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
theorem exact_rays : ∀ s ∈ squares, test s := by
  simp only [squares,Chess.files,show List.range 8=[0,1,2,3,4,5,6,7] from rfl,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.forall_mem_cons,List.forall_mem_nil,and_true]
  exact ⟨ray_0_0,ray_0_1,ray_0_2,ray_0_3,ray_0_4,ray_0_5,ray_0_6,ray_0_7,ray_1_0,ray_1_1,ray_1_2,ray_1_3,ray_1_4,ray_1_5,ray_1_6,ray_1_7,ray_2_0,ray_2_1,ray_2_2,ray_2_3,ray_2_4,ray_2_5,ray_2_6,ray_2_7,ray_3_0,ray_3_1,ray_3_2,ray_3_3,ray_3_4,ray_3_5,ray_3_6,ray_3_7,ray_4_0,ray_4_1,ray_4_2,ray_4_3,ray_4_4,ray_4_5,ray_4_6,ray_4_7,ray_5_0,ray_5_1,ray_5_2,ray_5_3,ray_5_4,ray_5_5,ray_5_6,ray_5_7,ray_6_0,ray_6_1,ray_6_2,ray_6_3,ray_6_4,ray_6_5,ray_6_6,ray_6_7,ray_7_0,ray_7_1,ray_7_2,ray_7_3,ray_7_4,ray_7_5,ray_7_6,ray_7_7,by simp⟩
#print axioms exact_rays
end BitSearch.Correct.Physical.Ray
