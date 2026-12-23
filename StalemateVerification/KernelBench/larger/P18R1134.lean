import NodeProof
namespace Chess.Cpp.KernelBench.P18R1134
set_option maxRecDepth 200000
set_option maxHeartbeats 200000000

def row : Array Int := #[-1, -1, 6, -1, 14, 23, 13, 7, -1, -1, 10, -1, -1, -1, 30, 15, 0, 1, 8192, 274878169088, 0, 0, 0]
def digits : Kind → Nat
  | .rook => 0x100000000000000010000000000000001000000050000000100000000000000010000010101010104010100000001010000000000000000000000
  | .knight => 0x50000010001000000000100000001000000000004000000000001000000010000000001000100
  | .bishop => 0x1000000000000000001000000000000000001000000000000050001000000010000000001000100000000000004000000000000010001000000000100000001
  | .queen => 0x1000000000100000001000000010000000001000001000000050001000100010000000001010100010101010104010100000001010001000000000100000001
  | .king => 0x50000000000000000000001010100000000000104010000000000010001000000000000000000
  | .pawn => 0x50000000000000000000001000100000000000004000000000000000000000000000101000101
def proposal (_ : Array Int) : Potential :=
  ⟨10, fun k s => (digits k >>> (8 * index s)) % 256⟩

def cfg := fromInput row (proposal row)
def na : Node := root cfg white 9 9 0
theorem shapea : Fused.frontier cfg 18 na = some (1,[⟨(1,0),(0,2),.queen⟩,⟨(1,0),(2,2),.queen⟩,⟨(6,0),(7,2),.queen⟩,⟨(0,1),(0,2),.queen⟩,⟨(0,1),(0,3),.queen⟩,⟨(1,1),(1,2),.queen⟩,⟨(1,1),(1,3),.queen⟩,⟨(3,1),(3,2),.queen⟩,⟨(3,1),(3,3),.queen⟩,⟨(4,1),(4,2),.queen⟩,⟨(4,1),(4,3),.queen⟩,⟨(5,1),(5,2),.queen⟩,⟨(5,1),(5,3),.queen⟩,⟨(6,1),(6,2),.queen⟩,⟨(6,1),(6,3),.queen⟩]) := by decide +kernel
def na_0 : Node := child cfg na ⟨(1,0),(0,2),.queen⟩
theorem shapea_0 : Fused.frontier cfg 17 na_0 = some (1,[]) := by decide +kernel
def na_1 : Node := child cfg na ⟨(1,0),(2,2),.queen⟩
theorem shapea_1 : Fused.frontier cfg 17 na_1 = some (1,[⟨(6,6),(6,4),.queen⟩]) := by decide +kernel
def na_1_0 : Node := child cfg na_1 ⟨(6,6),(6,4),.queen⟩
theorem shapea_1_0 : Fused.frontier cfg 16 na_1_0 = some (1,[⟨(6,0),(7,2),.queen⟩,⟨(6,1),(6,3),.queen⟩]) := by decide +kernel
def na_1_0_0 : Node := child cfg na_1_0 ⟨(6,0),(7,2),.queen⟩
theorem shapea_1_0_0 : Fused.frontier cfg 15 na_1_0_0 = some (1,[]) := by decide +kernel
def na_1_0_1 : Node := child cfg na_1_0 ⟨(6,1),(6,3),.queen⟩
theorem shapea_1_0_1 : Fused.frontier cfg 15 na_1_0_1 = some (1,[]) := by decide +kernel
def na_2 : Node := child cfg na ⟨(6,0),(7,2),.queen⟩
theorem shapea_2 : Fused.frontier cfg 17 na_2 = some (1,[⟨(6,6),(6,4),.queen⟩]) := by decide +kernel
def na_2_0 : Node := child cfg na_2 ⟨(6,6),(6,4),.queen⟩
theorem shapea_2_0 : Fused.frontier cfg 16 na_2_0 = some (1,[⟨(1,0),(0,2),.queen⟩,⟨(1,0),(2,2),.queen⟩,⟨(0,1),(0,2),.queen⟩,⟨(0,1),(0,3),.queen⟩,⟨(1,1),(1,2),.queen⟩,⟨(1,1),(1,3),.queen⟩,⟨(3,1),(3,2),.queen⟩,⟨(3,1),(3,3),.queen⟩,⟨(4,1),(4,2),.queen⟩,⟨(4,1),(4,3),.queen⟩,⟨(5,1),(5,2),.queen⟩,⟨(5,1),(5,3),.queen⟩,⟨(6,1),(6,2),.queen⟩,⟨(6,1),(6,3),.queen⟩]) := by decide +kernel
def na_2_0_0 : Node := child cfg na_2_0 ⟨(1,0),(0,2),.queen⟩
theorem shapea_2_0_0 : Fused.frontier cfg 15 na_2_0_0 = some (1,[]) := by decide +kernel
def na_2_0_1 : Node := child cfg na_2_0 ⟨(1,0),(2,2),.queen⟩
theorem shapea_2_0_1 : Fused.frontier cfg 15 na_2_0_1 = some (1,[]) := by decide +kernel
def na_2_0_2 : Node := child cfg na_2_0 ⟨(0,1),(0,2),.queen⟩
theorem shapea_2_0_2 : Fused.frontier cfg 15 na_2_0_2 = some (1,[]) := by decide +kernel
def na_2_0_3 : Node := child cfg na_2_0 ⟨(0,1),(0,3),.queen⟩
theorem shapea_2_0_3 : Fused.frontier cfg 15 na_2_0_3 = some (1,[]) := by decide +kernel
def na_2_0_4 : Node := child cfg na_2_0 ⟨(1,1),(1,2),.queen⟩
theorem shapea_2_0_4 : Fused.frontier cfg 15 na_2_0_4 = some (1,[]) := by decide +kernel
def na_2_0_5 : Node := child cfg na_2_0 ⟨(1,1),(1,3),.queen⟩
theorem shapea_2_0_5 : Fused.frontier cfg 15 na_2_0_5 = some (1,[]) := by decide +kernel
def na_2_0_6 : Node := child cfg na_2_0 ⟨(3,1),(3,2),.queen⟩
theorem shapea_2_0_6 : Fused.frontier cfg 15 na_2_0_6 = some (1,[]) := by decide +kernel
def na_2_0_7 : Node := child cfg na_2_0 ⟨(3,1),(3,3),.queen⟩
theorem shapea_2_0_7 : Fused.frontier cfg 15 na_2_0_7 = some (1,[]) := by decide +kernel
def na_2_0_8 : Node := child cfg na_2_0 ⟨(4,1),(4,2),.queen⟩
theorem shapea_2_0_8 : Fused.frontier cfg 15 na_2_0_8 = some (1,[]) := by decide +kernel
def na_2_0_9 : Node := child cfg na_2_0 ⟨(4,1),(4,3),.queen⟩
theorem shapea_2_0_9 : Fused.frontier cfg 15 na_2_0_9 = some (1,[]) := by decide +kernel
def na_2_0_10 : Node := child cfg na_2_0 ⟨(5,1),(5,2),.queen⟩
theorem shapea_2_0_10 : Fused.frontier cfg 15 na_2_0_10 = some (1,[]) := by decide +kernel
def na_2_0_11 : Node := child cfg na_2_0 ⟨(5,1),(5,3),.queen⟩
theorem shapea_2_0_11 : Fused.frontier cfg 15 na_2_0_11 = some (1,[]) := by decide +kernel
def na_2_0_12 : Node := child cfg na_2_0 ⟨(6,1),(6,2),.queen⟩
theorem shapea_2_0_12 : Fused.frontier cfg 15 na_2_0_12 = some (1,[]) := by decide +kernel
def na_2_0_13 : Node := child cfg na_2_0 ⟨(6,1),(6,3),.queen⟩
theorem shapea_2_0_13 : Fused.frontier cfg 15 na_2_0_13 = some (1,[]) := by decide +kernel
def na_3 : Node := child cfg na ⟨(0,1),(0,2),.queen⟩
theorem shapea_3 : Fused.frontier cfg 17 na_3 = some (1,[]) := by decide +kernel
def na_4 : Node := child cfg na ⟨(0,1),(0,3),.queen⟩
theorem shapea_4 : Fused.frontier cfg 17 na_4 = some (1,[]) := by decide +kernel
def na_5 : Node := child cfg na ⟨(1,1),(1,2),.queen⟩
theorem shapea_5 : Fused.frontier cfg 17 na_5 = some (1,[]) := by decide +kernel
def na_6 : Node := child cfg na ⟨(1,1),(1,3),.queen⟩
theorem shapea_6 : Fused.frontier cfg 17 na_6 = some (1,[]) := by decide +kernel
def na_7 : Node := child cfg na ⟨(3,1),(3,2),.queen⟩
theorem shapea_7 : Fused.frontier cfg 17 na_7 = some (1,[]) := by decide +kernel
def na_8 : Node := child cfg na ⟨(3,1),(3,3),.queen⟩
theorem shapea_8 : Fused.frontier cfg 17 na_8 = some (1,[]) := by decide +kernel
def na_9 : Node := child cfg na ⟨(4,1),(4,2),.queen⟩
theorem shapea_9 : Fused.frontier cfg 17 na_9 = some (1,[]) := by decide +kernel
def na_10 : Node := child cfg na ⟨(4,1),(4,3),.queen⟩
theorem shapea_10 : Fused.frontier cfg 17 na_10 = some (1,[]) := by decide +kernel
def na_11 : Node := child cfg na ⟨(5,1),(5,2),.queen⟩
theorem shapea_11 : Fused.frontier cfg 17 na_11 = some (1,[]) := by decide +kernel
def na_12 : Node := child cfg na ⟨(5,1),(5,3),.queen⟩
theorem shapea_12 : Fused.frontier cfg 17 na_12 = some (1,[]) := by decide +kernel
def na_13 : Node := child cfg na ⟨(6,1),(6,2),.queen⟩
theorem shapea_13 : Fused.frontier cfg 17 na_13 = some (1,[]) := by decide +kernel
def na_14 : Node := child cfg na ⟨(6,1),(6,3),.queen⟩
theorem shapea_14 : Fused.frontier cfg 17 na_14 = some (1,[⟨(6,6),(6,4),.queen⟩]) := by decide +kernel
def na_14_0 : Node := child cfg na_14 ⟨(6,6),(6,4),.queen⟩
theorem shapea_14_0 : Fused.frontier cfg 16 na_14_0 = some (1,[⟨(1,0),(0,2),.queen⟩,⟨(1,0),(2,2),.queen⟩,⟨(5,0),(6,1),.queen⟩,⟨(5,0),(7,2),.queen⟩,⟨(6,0),(7,2),.queen⟩,⟨(0,1),(0,2),.queen⟩,⟨(0,1),(0,3),.queen⟩,⟨(1,1),(1,2),.queen⟩,⟨(1,1),(1,3),.queen⟩,⟨(3,1),(3,2),.queen⟩,⟨(3,1),(3,3),.queen⟩,⟨(4,1),(4,2),.queen⟩,⟨(4,1),(4,3),.queen⟩,⟨(5,1),(5,2),.queen⟩,⟨(5,1),(5,3),.queen⟩]) := by decide +kernel
def na_14_0_0 : Node := child cfg na_14_0 ⟨(1,0),(0,2),.queen⟩
theorem shapea_14_0_0 : Fused.frontier cfg 15 na_14_0_0 = some (1,[]) := by decide +kernel
def na_14_0_1 : Node := child cfg na_14_0 ⟨(1,0),(2,2),.queen⟩
theorem shapea_14_0_1 : Fused.frontier cfg 15 na_14_0_1 = some (1,[]) := by decide +kernel
def na_14_0_2 : Node := child cfg na_14_0 ⟨(5,0),(6,1),.queen⟩
theorem shapea_14_0_2 : Fused.frontier cfg 15 na_14_0_2 = some (1,[]) := by decide +kernel
def na_14_0_3 : Node := child cfg na_14_0 ⟨(5,0),(7,2),.queen⟩
theorem shapea_14_0_3 : Fused.frontier cfg 15 na_14_0_3 = some (1,[]) := by decide +kernel
def na_14_0_4 : Node := child cfg na_14_0 ⟨(6,0),(7,2),.queen⟩
theorem shapea_14_0_4 : Fused.frontier cfg 15 na_14_0_4 = some (1,[]) := by decide +kernel
def na_14_0_5 : Node := child cfg na_14_0 ⟨(0,1),(0,2),.queen⟩
theorem shapea_14_0_5 : Fused.frontier cfg 15 na_14_0_5 = some (1,[]) := by decide +kernel
def na_14_0_6 : Node := child cfg na_14_0 ⟨(0,1),(0,3),.queen⟩
theorem shapea_14_0_6 : Fused.frontier cfg 15 na_14_0_6 = some (1,[]) := by decide +kernel
def na_14_0_7 : Node := child cfg na_14_0 ⟨(1,1),(1,2),.queen⟩
theorem shapea_14_0_7 : Fused.frontier cfg 15 na_14_0_7 = some (1,[]) := by decide +kernel
def na_14_0_8 : Node := child cfg na_14_0 ⟨(1,1),(1,3),.queen⟩
theorem shapea_14_0_8 : Fused.frontier cfg 15 na_14_0_8 = some (1,[]) := by decide +kernel
def na_14_0_9 : Node := child cfg na_14_0 ⟨(3,1),(3,2),.queen⟩
theorem shapea_14_0_9 : Fused.frontier cfg 15 na_14_0_9 = some (1,[]) := by decide +kernel
def na_14_0_10 : Node := child cfg na_14_0 ⟨(3,1),(3,3),.queen⟩
theorem shapea_14_0_10 : Fused.frontier cfg 15 na_14_0_10 = some (1,[]) := by decide +kernel
def na_14_0_11 : Node := child cfg na_14_0 ⟨(4,1),(4,2),.queen⟩
theorem shapea_14_0_11 : Fused.frontier cfg 15 na_14_0_11 = some (1,[]) := by decide +kernel
def na_14_0_12 : Node := child cfg na_14_0 ⟨(4,1),(4,3),.queen⟩
theorem shapea_14_0_12 : Fused.frontier cfg 15 na_14_0_12 = some (1,[]) := by decide +kernel
def na_14_0_13 : Node := child cfg na_14_0 ⟨(5,1),(5,2),.queen⟩
theorem shapea_14_0_13 : Fused.frontier cfg 15 na_14_0_13 = some (1,[]) := by decide +kernel
def na_14_0_14 : Node := child cfg na_14_0 ⟨(5,1),(5,3),.queen⟩
theorem shapea_14_0_14 : Fused.frontier cfg 15 na_14_0_14 = some (1,[]) := by decide +kernel
theorem ansa_0 : Fused.solve cfg 17 na_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0
  exact Fused.empty _
theorem ansa_1_0_0 : Fused.solve cfg 15 na_1_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_0_0
  exact Fused.empty _
theorem ansa_1_0_1 : Fused.solve cfg 15 na_1_0_1 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_0_1
  exact Fused.empty _
theorem ansa_1_0 : Fused.solve cfg 16 na_1_0 = ⟨false,3⟩ := by
  apply Fused.step (c:=2) shapea_1_0
  refine Fused.plus (h:=1) (c:=1) ?_ ?_
  · exact ansa_1_0_0
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_1_0_1
  exact Fused.empty _
theorem ansa_1 : Fused.solve cfg 17 na_1 = ⟨false,4⟩ := by
  apply Fused.step (c:=3) shapea_1
  refine Fused.plus (h:=3) (c:=0) ?_ ?_
  · exact ansa_1_0
  exact Fused.empty _
theorem ansa_2_0_0 : Fused.solve cfg 15 na_2_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_0
  exact Fused.empty _
theorem ansa_2_0_1 : Fused.solve cfg 15 na_2_0_1 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_1
  exact Fused.empty _
theorem ansa_2_0_2 : Fused.solve cfg 15 na_2_0_2 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_2
  exact Fused.empty _
theorem ansa_2_0_3 : Fused.solve cfg 15 na_2_0_3 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_3
  exact Fused.empty _
theorem ansa_2_0_4 : Fused.solve cfg 15 na_2_0_4 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_4
  exact Fused.empty _
theorem ansa_2_0_5 : Fused.solve cfg 15 na_2_0_5 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_5
  exact Fused.empty _
theorem ansa_2_0_6 : Fused.solve cfg 15 na_2_0_6 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_6
  exact Fused.empty _
theorem ansa_2_0_7 : Fused.solve cfg 15 na_2_0_7 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_7
  exact Fused.empty _
theorem ansa_2_0_8 : Fused.solve cfg 15 na_2_0_8 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_8
  exact Fused.empty _
theorem ansa_2_0_9 : Fused.solve cfg 15 na_2_0_9 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_9
  exact Fused.empty _
theorem ansa_2_0_10 : Fused.solve cfg 15 na_2_0_10 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_10
  exact Fused.empty _
theorem ansa_2_0_11 : Fused.solve cfg 15 na_2_0_11 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_11
  exact Fused.empty _
theorem ansa_2_0_12 : Fused.solve cfg 15 na_2_0_12 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_12
  exact Fused.empty _
theorem ansa_2_0_13 : Fused.solve cfg 15 na_2_0_13 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0_13
  exact Fused.empty _
theorem ansa_2_0 : Fused.solve cfg 16 na_2_0 = ⟨false,15⟩ := by
  apply Fused.step (c:=14) shapea_2_0
  refine Fused.plus (h:=1) (c:=13) ?_ ?_
  · exact ansa_2_0_0
  refine Fused.plus (h:=1) (c:=12) ?_ ?_
  · exact ansa_2_0_1
  refine Fused.plus (h:=1) (c:=11) ?_ ?_
  · exact ansa_2_0_2
  refine Fused.plus (h:=1) (c:=10) ?_ ?_
  · exact ansa_2_0_3
  refine Fused.plus (h:=1) (c:=9) ?_ ?_
  · exact ansa_2_0_4
  refine Fused.plus (h:=1) (c:=8) ?_ ?_
  · exact ansa_2_0_5
  refine Fused.plus (h:=1) (c:=7) ?_ ?_
  · exact ansa_2_0_6
  refine Fused.plus (h:=1) (c:=6) ?_ ?_
  · exact ansa_2_0_7
  refine Fused.plus (h:=1) (c:=5) ?_ ?_
  · exact ansa_2_0_8
  refine Fused.plus (h:=1) (c:=4) ?_ ?_
  · exact ansa_2_0_9
  refine Fused.plus (h:=1) (c:=3) ?_ ?_
  · exact ansa_2_0_10
  refine Fused.plus (h:=1) (c:=2) ?_ ?_
  · exact ansa_2_0_11
  refine Fused.plus (h:=1) (c:=1) ?_ ?_
  · exact ansa_2_0_12
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_2_0_13
  exact Fused.empty _
theorem ansa_2 : Fused.solve cfg 17 na_2 = ⟨false,16⟩ := by
  apply Fused.step (c:=15) shapea_2
  refine Fused.plus (h:=15) (c:=0) ?_ ?_
  · exact ansa_2_0
  exact Fused.empty _
theorem ansa_3 : Fused.solve cfg 17 na_3 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_3
  exact Fused.empty _
theorem ansa_4 : Fused.solve cfg 17 na_4 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_4
  exact Fused.empty _
theorem ansa_5 : Fused.solve cfg 17 na_5 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_5
  exact Fused.empty _
theorem ansa_6 : Fused.solve cfg 17 na_6 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_6
  exact Fused.empty _
theorem ansa_7 : Fused.solve cfg 17 na_7 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_7
  exact Fused.empty _
theorem ansa_8 : Fused.solve cfg 17 na_8 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_8
  exact Fused.empty _
theorem ansa_9 : Fused.solve cfg 17 na_9 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_9
  exact Fused.empty _
theorem ansa_10 : Fused.solve cfg 17 na_10 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_10
  exact Fused.empty _
theorem ansa_11 : Fused.solve cfg 17 na_11 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_11
  exact Fused.empty _
theorem ansa_12 : Fused.solve cfg 17 na_12 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_12
  exact Fused.empty _
theorem ansa_13 : Fused.solve cfg 17 na_13 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_13
  exact Fused.empty _
theorem ansa_14_0_0 : Fused.solve cfg 15 na_14_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_0
  exact Fused.empty _
theorem ansa_14_0_1 : Fused.solve cfg 15 na_14_0_1 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_1
  exact Fused.empty _
theorem ansa_14_0_2 : Fused.solve cfg 15 na_14_0_2 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_2
  exact Fused.empty _
theorem ansa_14_0_3 : Fused.solve cfg 15 na_14_0_3 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_3
  exact Fused.empty _
theorem ansa_14_0_4 : Fused.solve cfg 15 na_14_0_4 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_4
  exact Fused.empty _
theorem ansa_14_0_5 : Fused.solve cfg 15 na_14_0_5 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_5
  exact Fused.empty _
theorem ansa_14_0_6 : Fused.solve cfg 15 na_14_0_6 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_6
  exact Fused.empty _
theorem ansa_14_0_7 : Fused.solve cfg 15 na_14_0_7 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_7
  exact Fused.empty _
theorem ansa_14_0_8 : Fused.solve cfg 15 na_14_0_8 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_8
  exact Fused.empty _
theorem ansa_14_0_9 : Fused.solve cfg 15 na_14_0_9 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_9
  exact Fused.empty _
theorem ansa_14_0_10 : Fused.solve cfg 15 na_14_0_10 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_10
  exact Fused.empty _
theorem ansa_14_0_11 : Fused.solve cfg 15 na_14_0_11 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_11
  exact Fused.empty _
theorem ansa_14_0_12 : Fused.solve cfg 15 na_14_0_12 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_12
  exact Fused.empty _
theorem ansa_14_0_13 : Fused.solve cfg 15 na_14_0_13 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_13
  exact Fused.empty _
theorem ansa_14_0_14 : Fused.solve cfg 15 na_14_0_14 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_14_0_14
  exact Fused.empty _
theorem ansa_14_0 : Fused.solve cfg 16 na_14_0 = ⟨false,16⟩ := by
  apply Fused.step (c:=15) shapea_14_0
  refine Fused.plus (h:=1) (c:=14) ?_ ?_
  · exact ansa_14_0_0
  refine Fused.plus (h:=1) (c:=13) ?_ ?_
  · exact ansa_14_0_1
  refine Fused.plus (h:=1) (c:=12) ?_ ?_
  · exact ansa_14_0_2
  refine Fused.plus (h:=1) (c:=11) ?_ ?_
  · exact ansa_14_0_3
  refine Fused.plus (h:=1) (c:=10) ?_ ?_
  · exact ansa_14_0_4
  refine Fused.plus (h:=1) (c:=9) ?_ ?_
  · exact ansa_14_0_5
  refine Fused.plus (h:=1) (c:=8) ?_ ?_
  · exact ansa_14_0_6
  refine Fused.plus (h:=1) (c:=7) ?_ ?_
  · exact ansa_14_0_7
  refine Fused.plus (h:=1) (c:=6) ?_ ?_
  · exact ansa_14_0_8
  refine Fused.plus (h:=1) (c:=5) ?_ ?_
  · exact ansa_14_0_9
  refine Fused.plus (h:=1) (c:=4) ?_ ?_
  · exact ansa_14_0_10
  refine Fused.plus (h:=1) (c:=3) ?_ ?_
  · exact ansa_14_0_11
  refine Fused.plus (h:=1) (c:=2) ?_ ?_
  · exact ansa_14_0_12
  refine Fused.plus (h:=1) (c:=1) ?_ ?_
  · exact ansa_14_0_13
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_14_0_14
  exact Fused.empty _
theorem ansa_14 : Fused.solve cfg 17 na_14 = ⟨false,17⟩ := by
  apply Fused.step (c:=16) shapea_14
  refine Fused.plus (h:=16) (c:=0) ?_ ?_
  · exact ansa_14_0
  exact Fused.empty _
theorem ansa : Fused.solve cfg 18 na = ⟨false,50⟩ := by
  apply Fused.step (c:=49) shapea
  refine Fused.plus (h:=1) (c:=48) ?_ ?_
  · exact ansa_0
  refine Fused.plus (h:=4) (c:=44) ?_ ?_
  · exact ansa_1
  refine Fused.plus (h:=16) (c:=28) ?_ ?_
  · exact ansa_2
  refine Fused.plus (h:=1) (c:=27) ?_ ?_
  · exact ansa_3
  refine Fused.plus (h:=1) (c:=26) ?_ ?_
  · exact ansa_4
  refine Fused.plus (h:=1) (c:=25) ?_ ?_
  · exact ansa_5
  refine Fused.plus (h:=1) (c:=24) ?_ ?_
  · exact ansa_6
  refine Fused.plus (h:=1) (c:=23) ?_ ?_
  · exact ansa_7
  refine Fused.plus (h:=1) (c:=22) ?_ ?_
  · exact ansa_8
  refine Fused.plus (h:=1) (c:=21) ?_ ?_
  · exact ansa_9
  refine Fused.plus (h:=1) (c:=20) ?_ ?_
  · exact ansa_10
  refine Fused.plus (h:=1) (c:=19) ?_ ?_
  · exact ansa_11
  refine Fused.plus (h:=1) (c:=18) ?_ ?_
  · exact ansa_12
  refine Fused.plus (h:=1) (c:=17) ?_ ?_
  · exact ansa_13
  refine Fused.plus (h:=17) (c:=0) ?_ ?_
  · exact ansa_14
  exact Fused.empty _
theorem rejected : evaluate proposal row 18 = ⟨false,50⟩ := Fused.result18 (pot:=proposal) (row:=row) (c:=50) (by decide +kernel) ansa
#print axioms rejected
end Chess.Cpp.KernelBench.P18R1134
