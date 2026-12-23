import NodeProof
namespace Chess.Cpp.KernelBench.P18R17252
set_option maxRecDepth 200000
set_option maxHeartbeats 200000000

def row : Array Int := #[23, 21, -1, -1, 22, 5, 6, 7, -1, -1, -1, -1, 12, 31, 14, 15, 0, 1, 2097152, 549756862464, 2, 1, 0]
def digits : Kind → Nat
  | .rook => 0x30001000000000003000100000000000300010000000005030001000000000503000100000000030803040303030300000000000000000000000000000000
  | .knight => 0x5000300010000000501000300010000000800040000000000000000000100000300000001000000
  | .bishop => 0x3000000000000030001010000000300010005010003000100000500030001000000000800040000000000000300010000000000000300010000
  | .queen => 0x30001000003000003000100030001010300010300010005030003000100000503030101000000030803040303030300000300010000000000000300010000
  | .king => 0x5000000000000000000010101000000000001040100000000000100010000000000000000000000
  | .pawn => 0x5000000000000000503010001000000000800040000000000000000000000000300000301010000
def proposal (_ : Array Int) : Potential :=
  ⟨22, fun k s => (digits k >>> (8 * index s)) % 256⟩

def cfg := fromInput row (proposal row)
def na : Node := root cfg white 9 9 0
theorem shapea : Fused.frontier cfg 18 na = some (1,[⟨(0,1),(0,2),.queen⟩,⟨(0,1),(0,3),.queen⟩,⟨(1,1),(1,2),.queen⟩,⟨(1,1),(1,3),.queen⟩,⟨(2,1),(2,2),.queen⟩,⟨(2,1),(2,3),.queen⟩,⟨(3,1),(3,2),.queen⟩,⟨(3,1),(3,3),.queen⟩]) := by decide +kernel
def na_0 : Node := child cfg na ⟨(0,1),(0,2),.queen⟩
theorem shapea_0 : Fused.frontier cfg 17 na_0 = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_0_0 : Node := child cfg na_0 ⟨(7,6),(7,4),.queen⟩
theorem shapea_0_0 : Fused.frontier cfg 16 na_0_0 = some (1,[]) := by decide +kernel
def na_1 : Node := child cfg na ⟨(0,1),(0,3),.queen⟩
theorem shapea_1 : Fused.frontier cfg 17 na_1 = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_1_0 : Node := child cfg na_1 ⟨(7,6),(7,4),.queen⟩
theorem shapea_1_0 : Fused.frontier cfg 16 na_1_0 = some (1,[⟨(0,0),(0,2),.queen⟩]) := by decide +kernel
def na_1_0_0 : Node := child cfg na_1_0 ⟨(0,0),(0,2),.queen⟩
theorem shapea_1_0_0 : Fused.frontier cfg 15 na_1_0_0 = some (1,[]) := by decide +kernel
def na_2 : Node := child cfg na ⟨(1,1),(1,2),.queen⟩
theorem shapea_2 : Fused.frontier cfg 17 na_2 = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_2_0 : Node := child cfg na_2 ⟨(7,6),(7,4),.queen⟩
theorem shapea_2_0 : Fused.frontier cfg 16 na_2_0 = some (1,[]) := by decide +kernel
def na_3 : Node := child cfg na ⟨(1,1),(1,3),.queen⟩
theorem shapea_3 : Fused.frontier cfg 17 na_3 = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_3_0 : Node := child cfg na_3 ⟨(7,6),(7,4),.queen⟩
theorem shapea_3_0 : Fused.frontier cfg 16 na_3_0 = some (1,[]) := by decide +kernel
def na_4 : Node := child cfg na ⟨(2,1),(2,2),.queen⟩
theorem shapea_4 : Fused.frontier cfg 17 na_4 = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_4_0 : Node := child cfg na_4 ⟨(7,6),(7,4),.queen⟩
theorem shapea_4_0 : Fused.frontier cfg 16 na_4_0 = some (1,[]) := by decide +kernel
def na_5 : Node := child cfg na ⟨(2,1),(2,3),.queen⟩
theorem shapea_5 : Fused.frontier cfg 17 na_5 = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_5_0 : Node := child cfg na_5 ⟨(7,6),(7,4),.queen⟩
theorem shapea_5_0 : Fused.frontier cfg 16 na_5_0 = some (1,[]) := by decide +kernel
def na_6 : Node := child cfg na ⟨(3,1),(3,2),.queen⟩
theorem shapea_6 : Fused.frontier cfg 17 na_6 = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_6_0 : Node := child cfg na_6 ⟨(7,6),(7,4),.queen⟩
theorem shapea_6_0 : Fused.frontier cfg 16 na_6_0 = some (1,[⟨(1,0),(3,1),.queen⟩]) := by decide +kernel
def na_6_0_0 : Node := child cfg na_6_0 ⟨(1,0),(3,1),.queen⟩
theorem shapea_6_0_0 : Fused.frontier cfg 15 na_6_0_0 = some (1,[]) := by decide +kernel
def na_7 : Node := child cfg na ⟨(3,1),(3,3),.queen⟩
theorem shapea_7 : Fused.frontier cfg 17 na_7 = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_7_0 : Node := child cfg na_7 ⟨(7,6),(7,4),.queen⟩
theorem shapea_7_0 : Fused.frontier cfg 16 na_7_0 = some (1,[⟨(1,0),(3,1),.queen⟩]) := by decide +kernel
def na_7_0_0 : Node := child cfg na_7_0 ⟨(1,0),(3,1),.queen⟩
theorem shapea_7_0_0 : Fused.frontier cfg 15 na_7_0_0 = some (1,[]) := by decide +kernel
theorem ansa_0_0 : Fused.solve cfg 16 na_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_0
  exact Fused.empty _
theorem ansa_0 : Fused.solve cfg 17 na_0 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_0
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_0_0
  exact Fused.empty _
theorem ansa_1_0_0 : Fused.solve cfg 15 na_1_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_1_0_0
  exact Fused.empty _
theorem ansa_1_0 : Fused.solve cfg 16 na_1_0 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_1_0
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_1_0_0
  exact Fused.empty _
theorem ansa_1 : Fused.solve cfg 17 na_1 = ⟨false,3⟩ := by
  apply Fused.step (c:=2) shapea_1
  refine Fused.plus (h:=2) (c:=0) ?_ ?_
  · exact ansa_1_0
  exact Fused.empty _
theorem ansa_2_0 : Fused.solve cfg 16 na_2_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_2_0
  exact Fused.empty _
theorem ansa_2 : Fused.solve cfg 17 na_2 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_2
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_2_0
  exact Fused.empty _
theorem ansa_3_0 : Fused.solve cfg 16 na_3_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_3_0
  exact Fused.empty _
theorem ansa_3 : Fused.solve cfg 17 na_3 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_3
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_3_0
  exact Fused.empty _
theorem ansa_4_0 : Fused.solve cfg 16 na_4_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_4_0
  exact Fused.empty _
theorem ansa_4 : Fused.solve cfg 17 na_4 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_4
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_4_0
  exact Fused.empty _
theorem ansa_5_0 : Fused.solve cfg 16 na_5_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_5_0
  exact Fused.empty _
theorem ansa_5 : Fused.solve cfg 17 na_5 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_5
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_5_0
  exact Fused.empty _
theorem ansa_6_0_0 : Fused.solve cfg 15 na_6_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_6_0_0
  exact Fused.empty _
theorem ansa_6_0 : Fused.solve cfg 16 na_6_0 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_6_0
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_6_0_0
  exact Fused.empty _
theorem ansa_6 : Fused.solve cfg 17 na_6 = ⟨false,3⟩ := by
  apply Fused.step (c:=2) shapea_6
  refine Fused.plus (h:=2) (c:=0) ?_ ?_
  · exact ansa_6_0
  exact Fused.empty _
theorem ansa_7_0_0 : Fused.solve cfg 15 na_7_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_7_0_0
  exact Fused.empty _
theorem ansa_7_0 : Fused.solve cfg 16 na_7_0 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_7_0
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_7_0_0
  exact Fused.empty _
theorem ansa_7 : Fused.solve cfg 17 na_7 = ⟨false,3⟩ := by
  apply Fused.step (c:=2) shapea_7
  refine Fused.plus (h:=2) (c:=0) ?_ ?_
  · exact ansa_7_0
  exact Fused.empty _
theorem ansa : Fused.solve cfg 18 na = ⟨false,20⟩ := by
  apply Fused.step (c:=19) shapea
  refine Fused.plus (h:=2) (c:=17) ?_ ?_
  · exact ansa_0
  refine Fused.plus (h:=3) (c:=14) ?_ ?_
  · exact ansa_1
  refine Fused.plus (h:=2) (c:=12) ?_ ?_
  · exact ansa_2
  refine Fused.plus (h:=2) (c:=10) ?_ ?_
  · exact ansa_3
  refine Fused.plus (h:=2) (c:=8) ?_ ?_
  · exact ansa_4
  refine Fused.plus (h:=2) (c:=6) ?_ ?_
  · exact ansa_5
  refine Fused.plus (h:=3) (c:=3) ?_ ?_
  · exact ansa_6
  refine Fused.plus (h:=3) (c:=0) ?_ ?_
  · exact ansa_7
  exact Fused.empty _
theorem rejected : evaluate proposal row 18 = ⟨false,20⟩ := Fused.result18 (pot:=proposal) (row:=row) (c:=20) (by decide +kernel) ansa
#print axioms rejected
end Chess.Cpp.KernelBench.P18R17252
