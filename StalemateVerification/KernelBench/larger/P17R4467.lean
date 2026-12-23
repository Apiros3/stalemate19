import NodeProof
namespace Chess.Cpp.KernelBench.P17R4467
set_option maxRecDepth 200000
set_option maxHeartbeats 200000000

def row : Array Int := #[-1, 11, 2, -1, 4, 5, -1, -1, -1, -1, 10, -1, 28, -1, 14, 31, 0, 5, 2084, 618479747072, 0, 0, 0]
def digits : Kind → Nat
  | .rook => 0x2030000010200010203000001020001020300000102000105030205020202020203000001020001030603030305030302000000010000010303020202020202
  | .knight => 0x2000000000000000002000000000005000305020002000001020300000102010600010105000000000203000001020300030002010200
  | .bishop => 0x2000002000003000002020000030002010202000300020005010005000200020302030002000200000602020005000103000302020002000002000302010002
  | .queen => 0x2030202010203010203020001030102020302000302020105030205020202020303030002020201030603030305030303000302020002010303020302020202
  | .king => 0x20200000000000005020005000000000303030002020200030603020205020103000302020002010102020201010101
  | .pawn => 0x200000000000005000005000000000301030002000200000600010005000002000201000001000303030302020202
def proposal (_ : Array Int) : Potential :=
  ⟨22, fun k s => (digits k >>> (8 * index s)) % 256⟩

def cfg := fromInput row (proposal row)
def na : Node := root cfg black 8 9 0
theorem shapea : Fused.frontier cfg 17 na = some (1,[⟨(4,6),(4,4),.queen⟩,⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_0 : Node := child cfg na ⟨(4,6),(4,4),.queen⟩
theorem shapea_0 : Fused.frontier cfg 16 na_0 = some (1,[⟨(1,0),(0,2),.queen⟩,⟨(1,0),(2,2),.queen⟩,⟨(6,0),(5,2),.queen⟩,⟨(6,0),(7,2),.queen⟩,⟨(0,1),(0,2),.queen⟩,⟨(0,1),(0,3),.queen⟩,⟨(1,1),(1,2),.queen⟩,⟨(1,1),(1,3),.queen⟩,⟨(3,1),(3,2),.queen⟩,⟨(3,1),(3,3),.queen⟩,⟨(4,1),(4,2),.queen⟩,⟨(4,1),(4,3),.queen⟩,⟨(5,1),(5,2),.queen⟩,⟨(5,1),(5,3),.queen⟩,⟨(7,1),(7,2),.queen⟩,⟨(7,1),(7,3),.queen⟩]) := by decide +kernel
def na_0_0 : Node := child cfg na_0 ⟨(1,0),(0,2),.queen⟩
theorem shapea_0_0 : Fused.frontier cfg 15 na_0_0 = some (1,[]) := by decide +kernel
def na_0_1 : Node := child cfg na_0 ⟨(1,0),(2,2),.queen⟩
theorem shapea_0_1 : Fused.frontier cfg 15 na_0_1 = some (1,[]) := by decide +kernel
def na_0_2 : Node := child cfg na_0 ⟨(6,0),(5,2),.queen⟩
theorem shapea_0_2 : Fused.frontier cfg 15 na_0_2 = some (1,[]) := by decide +kernel
def na_0_3 : Node := child cfg na_0 ⟨(6,0),(7,2),.queen⟩
theorem shapea_0_3 : Fused.frontier cfg 15 na_0_3 = some (1,[]) := by decide +kernel
def na_0_4 : Node := child cfg na_0 ⟨(0,1),(0,2),.queen⟩
theorem shapea_0_4 : Fused.frontier cfg 15 na_0_4 = some (1,[]) := by decide +kernel
def na_0_5 : Node := child cfg na_0 ⟨(0,1),(0,3),.queen⟩
theorem shapea_0_5 : Fused.frontier cfg 15 na_0_5 = some (1,[]) := by decide +kernel
def na_0_6 : Node := child cfg na_0 ⟨(1,1),(1,2),.queen⟩
theorem shapea_0_6 : Fused.frontier cfg 15 na_0_6 = some (1,[]) := by decide +kernel
def na_0_7 : Node := child cfg na_0 ⟨(1,1),(1,3),.queen⟩
theorem shapea_0_7 : Fused.frontier cfg 15 na_0_7 = some (1,[⟨(5,7),(1,3),.queen⟩]) := by decide +kernel
def na_0_7_0 : Node := child cfg na_0_7 ⟨(5,7),(1,3),.queen⟩
theorem shapea_0_7_0 : Fused.frontier cfg 14 na_0_7_0 = some (1,[⟨(1,0),(0,2),.queen⟩,⟨(1,0),(2,2),.queen⟩,⟨(2,0),(1,1),.queen⟩,⟨(2,0),(0,2),.queen⟩,⟨(6,0),(5,2),.queen⟩,⟨(6,0),(7,2),.queen⟩,⟨(0,1),(0,2),.queen⟩,⟨(0,1),(0,3),.queen⟩,⟨(4,1),(4,2),.queen⟩,⟨(4,1),(4,3),.queen⟩,⟨(5,1),(5,2),.queen⟩,⟨(5,1),(5,3),.queen⟩,⟨(7,1),(7,2),.queen⟩,⟨(7,1),(7,3),.queen⟩]) := by decide +kernel
def na_0_7_0_0 : Node := child cfg na_0_7_0 ⟨(1,0),(0,2),.queen⟩
theorem shapea_0_7_0_0 : Fused.frontier cfg 13 na_0_7_0_0 = some (1,[]) := by decide +kernel
def na_0_7_0_1 : Node := child cfg na_0_7_0 ⟨(1,0),(2,2),.queen⟩
theorem shapea_0_7_0_1 : Fused.frontier cfg 13 na_0_7_0_1 = some (1,[]) := by decide +kernel
def na_0_7_0_2 : Node := child cfg na_0_7_0 ⟨(2,0),(1,1),.queen⟩
theorem shapea_0_7_0_2 : Fused.frontier cfg 13 na_0_7_0_2 = some (1,[]) := by decide +kernel
def na_0_7_0_3 : Node := child cfg na_0_7_0 ⟨(2,0),(0,2),.queen⟩
theorem shapea_0_7_0_3 : Fused.frontier cfg 13 na_0_7_0_3 = some (1,[]) := by decide +kernel
def na_0_7_0_4 : Node := child cfg na_0_7_0 ⟨(6,0),(5,2),.queen⟩
theorem shapea_0_7_0_4 : Fused.frontier cfg 13 na_0_7_0_4 = some (1,[]) := by decide +kernel
def na_0_7_0_5 : Node := child cfg na_0_7_0 ⟨(6,0),(7,2),.queen⟩
theorem shapea_0_7_0_5 : Fused.frontier cfg 13 na_0_7_0_5 = some (1,[]) := by decide +kernel
def na_0_7_0_6 : Node := child cfg na_0_7_0 ⟨(0,1),(0,2),.queen⟩
theorem shapea_0_7_0_6 : Fused.frontier cfg 13 na_0_7_0_6 = some (1,[]) := by decide +kernel
def na_0_7_0_7 : Node := child cfg na_0_7_0 ⟨(0,1),(0,3),.queen⟩
theorem shapea_0_7_0_7 : Fused.frontier cfg 13 na_0_7_0_7 = some (1,[]) := by decide +kernel
def na_0_7_0_8 : Node := child cfg na_0_7_0 ⟨(4,1),(4,2),.queen⟩
theorem shapea_0_7_0_8 : Fused.frontier cfg 13 na_0_7_0_8 = some (1,[]) := by decide +kernel
def na_0_7_0_9 : Node := child cfg na_0_7_0 ⟨(4,1),(4,3),.queen⟩
theorem shapea_0_7_0_9 : Fused.frontier cfg 13 na_0_7_0_9 = some (1,[]) := by decide +kernel
def na_0_7_0_10 : Node := child cfg na_0_7_0 ⟨(5,1),(5,2),.queen⟩
theorem shapea_0_7_0_10 : Fused.frontier cfg 13 na_0_7_0_10 = some (1,[]) := by decide +kernel
def na_0_7_0_11 : Node := child cfg na_0_7_0 ⟨(5,1),(5,3),.queen⟩
theorem shapea_0_7_0_11 : Fused.frontier cfg 13 na_0_7_0_11 = some (1,[]) := by decide +kernel
def na_0_7_0_12 : Node := child cfg na_0_7_0 ⟨(7,1),(7,2),.queen⟩
theorem shapea_0_7_0_12 : Fused.frontier cfg 13 na_0_7_0_12 = some (1,[]) := by decide +kernel
def na_0_7_0_13 : Node := child cfg na_0_7_0 ⟨(7,1),(7,3),.queen⟩
theorem shapea_0_7_0_13 : Fused.frontier cfg 13 na_0_7_0_13 = some (1,[]) := by decide +kernel
def na_0_8 : Node := child cfg na_0 ⟨(3,1),(3,2),.queen⟩
theorem shapea_0_8 : Fused.frontier cfg 15 na_0_8 = some (1,[]) := by decide +kernel
def na_0_9 : Node := child cfg na_0 ⟨(3,1),(3,3),.queen⟩
theorem shapea_0_9 : Fused.frontier cfg 15 na_0_9 = some (1,[]) := by decide +kernel
def na_0_10 : Node := child cfg na_0 ⟨(4,1),(4,2),.queen⟩
theorem shapea_0_10 : Fused.frontier cfg 15 na_0_10 = some (1,[]) := by decide +kernel
def na_0_11 : Node := child cfg na_0 ⟨(4,1),(4,3),.queen⟩
theorem shapea_0_11 : Fused.frontier cfg 15 na_0_11 = some (1,[]) := by decide +kernel
def na_0_12 : Node := child cfg na_0 ⟨(5,1),(5,2),.queen⟩
theorem shapea_0_12 : Fused.frontier cfg 15 na_0_12 = some (1,[]) := by decide +kernel
def na_0_13 : Node := child cfg na_0 ⟨(5,1),(5,3),.queen⟩
theorem shapea_0_13 : Fused.frontier cfg 15 na_0_13 = some (1,[]) := by decide +kernel
def na_0_14 : Node := child cfg na_0 ⟨(7,1),(7,2),.queen⟩
theorem shapea_0_14 : Fused.frontier cfg 15 na_0_14 = some (1,[]) := by decide +kernel
def na_0_15 : Node := child cfg na_0 ⟨(7,1),(7,3),.queen⟩
theorem shapea_0_15 : Fused.frontier cfg 15 na_0_15 = some (1,[]) := by decide +kernel
def na_1 : Node := child cfg na ⟨(7,6),(7,4),.queen⟩
theorem shapea_1 : Fused.frontier cfg 16 na_1 = some (1,[⟨(1,0),(0,2),.queen⟩,⟨(1,0),(2,2),.queen⟩,⟨(6,0),(5,2),.queen⟩,⟨(6,0),(7,2),.queen⟩,⟨(0,1),(0,2),.queen⟩,⟨(0,1),(0,3),.queen⟩,⟨(1,1),(1,2),.queen⟩,⟨(1,1),(1,3),.queen⟩,⟨(3,1),(3,2),.queen⟩,⟨(3,1),(3,3),.queen⟩,⟨(4,1),(4,2),.queen⟩,⟨(4,1),(4,3),.queen⟩,⟨(5,1),(5,2),.queen⟩,⟨(5,1),(5,3),.queen⟩,⟨(7,1),(7,2),.queen⟩,⟨(7,1),(7,3),.queen⟩]) := by decide +kernel
def na_1_0 : Node := child cfg na_1 ⟨(1,0),(0,2),.queen⟩
theorem shapea_1_0 : Fused.frontier cfg 15 na_1_0 = some (1,[]) := by decide +kernel
def na_1_1 : Node := child cfg na_1 ⟨(1,0),(2,2),.queen⟩
theorem shapea_1_1 : Fused.frontier cfg 15 na_1_1 = some (1,[]) := by decide +kernel
def na_1_2 : Node := child cfg na_1 ⟨(6,0),(5,2),.queen⟩
theorem shapea_1_2 : Fused.frontier cfg 15 na_1_2 = some (1,[]) := by decide +kernel
def na_1_3 : Node := child cfg na_1 ⟨(6,0),(7,2),.queen⟩
theorem shapea_1_3 : Fused.frontier cfg 15 na_1_3 = some (1,[]) := by decide +kernel
def na_1_4 : Node := child cfg na_1 ⟨(0,1),(0,2),.queen⟩
theorem shapea_1_4 : Fused.frontier cfg 15 na_1_4 = some (1,[]) := by decide +kernel
def na_1_5 : Node := child cfg na_1 ⟨(0,1),(0,3),.queen⟩
theorem shapea_1_5 : Fused.frontier cfg 15 na_1_5 = some (1,[]) := by decide +kernel
def na_1_6 : Node := child cfg na_1 ⟨(1,1),(1,2),.queen⟩
theorem shapea_1_6 : Fused.frontier cfg 15 na_1_6 = some (1,[]) := by decide +kernel
def na_1_7 : Node := child cfg na_1 ⟨(1,1),(1,3),.queen⟩
theorem shapea_1_7 : Fused.frontier cfg 15 na_1_7 = some (1,[]) := by decide +kernel
def na_1_8 : Node := child cfg na_1 ⟨(3,1),(3,2),.queen⟩
theorem shapea_1_8 : Fused.frontier cfg 15 na_1_8 = some (1,[]) := by decide +kernel
def na_1_9 : Node := child cfg na_1 ⟨(3,1),(3,3),.queen⟩
theorem shapea_1_9 : Fused.frontier cfg 15 na_1_9 = some (1,[]) := by decide +kernel
def na_1_10 : Node := child cfg na_1 ⟨(4,1),(4,2),.queen⟩
theorem shapea_1_10 : Fused.frontier cfg 15 na_1_10 = some (1,[]) := by decide +kernel
def na_1_11 : Node := child cfg na_1 ⟨(4,1),(4,3),.queen⟩
theorem shapea_1_11 : Fused.frontier cfg 15 na_1_11 = some (1,[]) := by decide +kernel
def na_1_12 : Node := child cfg na_1 ⟨(5,1),(5,2),.queen⟩
theorem shapea_1_12 : Fused.frontier cfg 15 na_1_12 = some (1,[]) := by decide +kernel
def na_1_13 : Node := child cfg na_1 ⟨(5,1),(5,3),.queen⟩
theorem shapea_1_13 : Fused.frontier cfg 15 na_1_13 = some (1,[]) := by decide +kernel
def na_1_14 : Node := child cfg na_1 ⟨(7,1),(7,2),.queen⟩
theorem shapea_1_14 : Fused.frontier cfg 15 na_1_14 = some (1,[]) := by decide +kernel
def na_1_15 : Node := child cfg na_1 ⟨(7,1),(7,3),.queen⟩
theorem shapea_1_15 : Fused.frontier cfg 15 na_1_15 = some (1,[]) := by decide +kernel
def nb : Node := root cfg white 8 8 0
theorem shapeb : Fused.frontier cfg 16 nb = some (0,[]) := by decide +kernel
theorem ansa_0_0 : Fused.solve cfg 15 na_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_0
  exact Fused.empty _
theorem ansa_0_1 : Fused.solve cfg 15 na_0_1 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_1
  exact Fused.empty _
theorem ansa_0_2 : Fused.solve cfg 15 na_0_2 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_2
  exact Fused.empty _
theorem ansa_0_3 : Fused.solve cfg 15 na_0_3 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_3
  exact Fused.empty _
theorem ansa_0_4 : Fused.solve cfg 15 na_0_4 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_4
  exact Fused.empty _
theorem ansa_0_5 : Fused.solve cfg 15 na_0_5 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_5
  exact Fused.empty _
theorem ansa_0_6 : Fused.solve cfg 15 na_0_6 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_6
  exact Fused.empty _
theorem ansa_0_7_0_0 : Fused.solve cfg 13 na_0_7_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_0
  exact Fused.empty _
theorem ansa_0_7_0_1 : Fused.solve cfg 13 na_0_7_0_1 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_1
  exact Fused.empty _
theorem ansa_0_7_0_2 : Fused.solve cfg 13 na_0_7_0_2 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_2
  exact Fused.empty _
theorem ansa_0_7_0_3 : Fused.solve cfg 13 na_0_7_0_3 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_3
  exact Fused.empty _
theorem ansa_0_7_0_4 : Fused.solve cfg 13 na_0_7_0_4 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_4
  exact Fused.empty _
theorem ansa_0_7_0_5 : Fused.solve cfg 13 na_0_7_0_5 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_5
  exact Fused.empty _
theorem ansa_0_7_0_6 : Fused.solve cfg 13 na_0_7_0_6 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_6
  exact Fused.empty _
theorem ansa_0_7_0_7 : Fused.solve cfg 13 na_0_7_0_7 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_7
  exact Fused.empty _
theorem ansa_0_7_0_8 : Fused.solve cfg 13 na_0_7_0_8 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_8
  exact Fused.empty _
theorem ansa_0_7_0_9 : Fused.solve cfg 13 na_0_7_0_9 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_9
  exact Fused.empty _
theorem ansa_0_7_0_10 : Fused.solve cfg 13 na_0_7_0_10 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_10
  exact Fused.empty _
theorem ansa_0_7_0_11 : Fused.solve cfg 13 na_0_7_0_11 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_11
  exact Fused.empty _
theorem ansa_0_7_0_12 : Fused.solve cfg 13 na_0_7_0_12 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_12
  exact Fused.empty _
theorem ansa_0_7_0_13 : Fused.solve cfg 13 na_0_7_0_13 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7_0_13
  exact Fused.empty _
theorem ansa_0_7_0 : Fused.solve cfg 14 na_0_7_0 = ⟨false,15⟩ := by
  apply Fused.step (c:=14) shapea_0_7_0
  refine Fused.plus (h:=1) (c:=13) ?_ ?_
  · exact ansa_0_7_0_0
  refine Fused.plus (h:=1) (c:=12) ?_ ?_
  · exact ansa_0_7_0_1
  refine Fused.plus (h:=1) (c:=11) ?_ ?_
  · exact ansa_0_7_0_2
  refine Fused.plus (h:=1) (c:=10) ?_ ?_
  · exact ansa_0_7_0_3
  refine Fused.plus (h:=1) (c:=9) ?_ ?_
  · exact ansa_0_7_0_4
  refine Fused.plus (h:=1) (c:=8) ?_ ?_
  · exact ansa_0_7_0_5
  refine Fused.plus (h:=1) (c:=7) ?_ ?_
  · exact ansa_0_7_0_6
  refine Fused.plus (h:=1) (c:=6) ?_ ?_
  · exact ansa_0_7_0_7
  refine Fused.plus (h:=1) (c:=5) ?_ ?_
  · exact ansa_0_7_0_8
  refine Fused.plus (h:=1) (c:=4) ?_ ?_
  · exact ansa_0_7_0_9
  refine Fused.plus (h:=1) (c:=3) ?_ ?_
  · exact ansa_0_7_0_10
  refine Fused.plus (h:=1) (c:=2) ?_ ?_
  · exact ansa_0_7_0_11
  refine Fused.plus (h:=1) (c:=1) ?_ ?_
  · exact ansa_0_7_0_12
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_0_7_0_13
  exact Fused.empty _
theorem ansa_0_7 : Fused.solve cfg 15 na_0_7 = ⟨false,16⟩ := by
  apply Fused.step (c:=15) shapea_0_7
  refine Fused.plus (h:=15) (c:=0) ?_ ?_
  · exact ansa_0_7_0
  exact Fused.empty _
theorem ansa_0_8 : Fused.solve cfg 15 na_0_8 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_8
  exact Fused.empty _
theorem ansa_0_9 : Fused.solve cfg 15 na_0_9 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_9
  exact Fused.empty _
theorem ansa_0_10 : Fused.solve cfg 15 na_0_10 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_10
  exact Fused.empty _
theorem ansa_0_11 : Fused.solve cfg 15 na_0_11 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_11
  exact Fused.empty _
theorem ansa_0_12 : Fused.solve cfg 15 na_0_12 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_12
  exact Fused.empty _
theorem ansa_0_13 : Fused.solve cfg 15 na_0_13 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_13
  exact Fused.empty _
theorem ansa_0_14 : Fused.solve cfg 15 na_0_14 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_14
  exact Fused.empty _
theorem ansa_0_15 : Fused.solve cfg 15 na_0_15 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_15
  exact Fused.empty _
theorem ansa_0 : Fused.solve cfg 16 na_0 = ⟨false,32⟩ := by
  apply Fused.step (c:=31) shapea_0
  refine Fused.plus (h:=1) (c:=30) ?_ ?_
  · exact ansa_0_0
  refine Fused.plus (h:=1) (c:=29) ?_ ?_
  · exact ansa_0_1
  refine Fused.plus (h:=1) (c:=28) ?_ ?_
  · exact ansa_0_2
  refine Fused.plus (h:=1) (c:=27) ?_ ?_
  · exact ansa_0_3
  refine Fused.plus (h:=1) (c:=26) ?_ ?_
  · exact ansa_0_4
  refine Fused.plus (h:=1) (c:=25) ?_ ?_
  · exact ansa_0_5
  refine Fused.plus (h:=1) (c:=24) ?_ ?_
  · exact ansa_0_6
  refine Fused.plus (h:=16) (c:=8) ?_ ?_
  · exact ansa_0_7
  refine Fused.plus (h:=1) (c:=7) ?_ ?_
  · exact ansa_0_8
  refine Fused.plus (h:=1) (c:=6) ?_ ?_
  · exact ansa_0_9
  refine Fused.plus (h:=1) (c:=5) ?_ ?_
  · exact ansa_0_10
  refine Fused.plus (h:=1) (c:=4) ?_ ?_
  · exact ansa_0_11
  refine Fused.plus (h:=1) (c:=3) ?_ ?_
  · exact ansa_0_12
  refine Fused.plus (h:=1) (c:=2) ?_ ?_
  · exact ansa_0_13
  refine Fused.plus (h:=1) (c:=1) ?_ ?_
  · exact ansa_0_14
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_0_15
  exact Fused.empty _
theorem ansa_1_0 : Fused.solve cfg 15 na_1_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_0
  exact Fused.empty _
theorem ansa_1_1 : Fused.solve cfg 15 na_1_1 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_1
  exact Fused.empty _
theorem ansa_1_2 : Fused.solve cfg 15 na_1_2 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_2
  exact Fused.empty _
theorem ansa_1_3 : Fused.solve cfg 15 na_1_3 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_3
  exact Fused.empty _
theorem ansa_1_4 : Fused.solve cfg 15 na_1_4 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_4
  exact Fused.empty _
theorem ansa_1_5 : Fused.solve cfg 15 na_1_5 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_5
  exact Fused.empty _
theorem ansa_1_6 : Fused.solve cfg 15 na_1_6 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_6
  exact Fused.empty _
theorem ansa_1_7 : Fused.solve cfg 15 na_1_7 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_7
  exact Fused.empty _
theorem ansa_1_8 : Fused.solve cfg 15 na_1_8 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_8
  exact Fused.empty _
theorem ansa_1_9 : Fused.solve cfg 15 na_1_9 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_9
  exact Fused.empty _
theorem ansa_1_10 : Fused.solve cfg 15 na_1_10 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_10
  exact Fused.empty _
theorem ansa_1_11 : Fused.solve cfg 15 na_1_11 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_11
  exact Fused.empty _
theorem ansa_1_12 : Fused.solve cfg 15 na_1_12 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_12
  exact Fused.empty _
theorem ansa_1_13 : Fused.solve cfg 15 na_1_13 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_13
  exact Fused.empty _
theorem ansa_1_14 : Fused.solve cfg 15 na_1_14 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_14
  exact Fused.empty _
theorem ansa_1_15 : Fused.solve cfg 15 na_1_15 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_15
  exact Fused.empty _
theorem ansa_1 : Fused.solve cfg 16 na_1 = ⟨false,17⟩ := by
  apply Fused.step (c:=16) shapea_1
  refine Fused.plus (h:=1) (c:=15) ?_ ?_
  · exact ansa_1_0
  refine Fused.plus (h:=1) (c:=14) ?_ ?_
  · exact ansa_1_1
  refine Fused.plus (h:=1) (c:=13) ?_ ?_
  · exact ansa_1_2
  refine Fused.plus (h:=1) (c:=12) ?_ ?_
  · exact ansa_1_3
  refine Fused.plus (h:=1) (c:=11) ?_ ?_
  · exact ansa_1_4
  refine Fused.plus (h:=1) (c:=10) ?_ ?_
  · exact ansa_1_5
  refine Fused.plus (h:=1) (c:=9) ?_ ?_
  · exact ansa_1_6
  refine Fused.plus (h:=1) (c:=8) ?_ ?_
  · exact ansa_1_7
  refine Fused.plus (h:=1) (c:=7) ?_ ?_
  · exact ansa_1_8
  refine Fused.plus (h:=1) (c:=6) ?_ ?_
  · exact ansa_1_9
  refine Fused.plus (h:=1) (c:=5) ?_ ?_
  · exact ansa_1_10
  refine Fused.plus (h:=1) (c:=4) ?_ ?_
  · exact ansa_1_11
  refine Fused.plus (h:=1) (c:=3) ?_ ?_
  · exact ansa_1_12
  refine Fused.plus (h:=1) (c:=2) ?_ ?_
  · exact ansa_1_13
  refine Fused.plus (h:=1) (c:=1) ?_ ?_
  · exact ansa_1_14
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_1_15
  exact Fused.empty _
theorem ansa : Fused.solve cfg 17 na = ⟨false,50⟩ := by
  apply Fused.step (c:=49) shapea
  refine Fused.plus (h:=32) (c:=17) ?_ ?_
  · exact ansa_0
  refine Fused.plus (h:=17) (c:=0) ?_ ?_
  · exact ansa_1
  exact Fused.empty _
theorem ansb : Fused.solve cfg 16 nb = ⟨false,0⟩ := by
  apply Fused.step (c:=0) shapeb
  exact Fused.empty _
theorem rejected : evaluate proposal row 17 = ⟨false,50⟩ := Fused.result17 (pot:=proposal) (row:=row) (c:=50) (k:=0) (by decide +kernel) ansa ansb
#print axioms rejected
end Chess.Cpp.KernelBench.P17R4467
