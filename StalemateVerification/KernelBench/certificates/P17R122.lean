import NodeProof
namespace Chess.Cpp.KernelBench.P17R122
set_option maxRecDepth 200000
set_option maxHeartbeats 200000000

def row : Array Int := #[-1, 21, 2, 7, 5, 14, 6, -1, -1, -1, -1, -1, 12, -1, 23, 15, 0, 2, 2101252, 2147483648, 1, 0, 1]
def digits : Kind → Nat
  | .rook => 0x5020502020202020502050202020202050205020202020205020502020202020a050505050505050a0505050505050500020200020202020202020202020303
  | .knight => 0x500020000000002050502020100000a040504020101000a0305000400010000050500020001000405010204010100
  | .bishop => 0x1050003050502000501050505020504010505050203040800050502050408000a050205040800040a0500040801050000050500010501050004050504010501
  | .queen => 0x5050503050503050504050505050505050505050505050805050504050508050a050505050805050a0505050805050500050500050504050404050505050505
  | .king => 0x5050000000000000a05020000000000050502010000000000020200000000000001010100000000
  | .pawn => 0x5000000000000000a000000000000000a0000000103010300030000000204020405050505050505
def proposal (_ : Array Int) : Potential :=
  ⟨19, fun k s => (digits k >>> (8 * index s)) % 256⟩

def cfg := fromInput row (proposal row)
def na : Node := root cfg black 8 9 0
theorem shapea : Fused.frontier cfg 17 na = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_0 : Node := child cfg na ⟨(7,6),(7,4),.queen⟩
theorem shapea_0 : Fused.frontier cfg 16 na_0 = some (1,[⟨(1,0),(0,2),.queen⟩,⟨(1,0),(2,2),.queen⟩,⟨(6,0),(5,2),.queen⟩,⟨(6,0),(7,2),.queen⟩,⟨(0,1),(0,2),.queen⟩,⟨(0,1),(0,3),.queen⟩,⟨(1,1),(1,2),.queen⟩,⟨(1,1),(1,3),.queen⟩,⟨(2,1),(2,2),.queen⟩,⟨(2,1),(2,3),.queen⟩,⟨(3,1),(3,2),.queen⟩,⟨(3,1),(3,3),.queen⟩,⟨(5,1),(5,2),.queen⟩,⟨(5,1),(5,3),.queen⟩]) := by decide +kernel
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
theorem shapea_0_7 : Fused.frontier cfg 15 na_0_7 = some (1,[]) := by decide +kernel
def na_0_8 : Node := child cfg na_0 ⟨(2,1),(2,2),.queen⟩
theorem shapea_0_8 : Fused.frontier cfg 15 na_0_8 = some (1,[]) := by decide +kernel
def na_0_9 : Node := child cfg na_0 ⟨(2,1),(2,3),.queen⟩
theorem shapea_0_9 : Fused.frontier cfg 15 na_0_9 = some (1,[⟨(7,4),(7,3),.queen⟩]) := by decide +kernel
def na_0_9_0 : Node := child cfg na_0_9 ⟨(7,4),(7,3),.queen⟩
theorem shapea_0_9_0 : Fused.frontier cfg 14 na_0_9_0 = some (1,[]) := by decide +kernel
def na_0_10 : Node := child cfg na_0 ⟨(3,1),(3,2),.queen⟩
theorem shapea_0_10 : Fused.frontier cfg 15 na_0_10 = some (1,[⟨(7,4),(7,3),.queen⟩]) := by decide +kernel
def na_0_10_0 : Node := child cfg na_0_10 ⟨(7,4),(7,3),.queen⟩
theorem shapea_0_10_0 : Fused.frontier cfg 14 na_0_10_0 = some (1,[⟨(1,0),(3,1),.queen⟩]) := by decide +kernel
def na_0_10_0_0 : Node := child cfg na_0_10_0 ⟨(1,0),(3,1),.queen⟩
theorem shapea_0_10_0_0 : Fused.frontier cfg 13 na_0_10_0_0 = some (1,[]) := by decide +kernel
def na_0_11 : Node := child cfg na_0 ⟨(3,1),(3,3),.queen⟩
theorem shapea_0_11 : Fused.frontier cfg 15 na_0_11 = some (1,[⟨(7,4),(7,3),.queen⟩]) := by decide +kernel
def na_0_11_0 : Node := child cfg na_0_11 ⟨(7,4),(7,3),.queen⟩
theorem shapea_0_11_0 : Fused.frontier cfg 14 na_0_11_0 = some (1,[]) := by decide +kernel
def na_0_12 : Node := child cfg na_0 ⟨(5,1),(5,2),.queen⟩
theorem shapea_0_12 : Fused.frontier cfg 15 na_0_12 = some (1,[]) := by decide +kernel
def na_0_13 : Node := child cfg na_0 ⟨(5,1),(5,3),.queen⟩
theorem shapea_0_13 : Fused.frontier cfg 15 na_0_13 = some (1,[]) := by decide +kernel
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
theorem ansa_0_7 : Fused.solve cfg 15 na_0_7 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_7
  exact Fused.empty _
theorem ansa_0_8 : Fused.solve cfg 15 na_0_8 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_8
  exact Fused.empty _
theorem ansa_0_9_0 : Fused.solve cfg 14 na_0_9_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_9_0
  exact Fused.empty _
theorem ansa_0_9 : Fused.solve cfg 15 na_0_9 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_0_9
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_0_9_0
  exact Fused.empty _
theorem ansa_0_10_0_0 : Fused.solve cfg 13 na_0_10_0_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_10_0_0
  exact Fused.empty _
theorem ansa_0_10_0 : Fused.solve cfg 14 na_0_10_0 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_0_10_0
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_0_10_0_0
  exact Fused.empty _
theorem ansa_0_10 : Fused.solve cfg 15 na_0_10 = ⟨false,3⟩ := by
  apply Fused.step (c:=2) shapea_0_10
  refine Fused.plus (h:=2) (c:=0) ?_ ?_
  · exact ansa_0_10_0
  exact Fused.empty _
theorem ansa_0_11_0 : Fused.solve cfg 14 na_0_11_0 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_11_0
  exact Fused.empty _
theorem ansa_0_11 : Fused.solve cfg 15 na_0_11 = ⟨false,2⟩ := by
  apply Fused.step (c:=1) shapea_0_11
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_0_11_0
  exact Fused.empty _
theorem ansa_0_12 : Fused.solve cfg 15 na_0_12 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_12
  exact Fused.empty _
theorem ansa_0_13 : Fused.solve cfg 15 na_0_13 = ⟨false,1⟩ := by
  apply Fused.step (c:=0) shapea_0_13
  exact Fused.empty _
theorem ansa_0 : Fused.solve cfg 16 na_0 = ⟨false,19⟩ := by
  apply Fused.step (c:=18) shapea_0
  refine Fused.plus (h:=1) (c:=17) ?_ ?_
  · exact ansa_0_0
  refine Fused.plus (h:=1) (c:=16) ?_ ?_
  · exact ansa_0_1
  refine Fused.plus (h:=1) (c:=15) ?_ ?_
  · exact ansa_0_2
  refine Fused.plus (h:=1) (c:=14) ?_ ?_
  · exact ansa_0_3
  refine Fused.plus (h:=1) (c:=13) ?_ ?_
  · exact ansa_0_4
  refine Fused.plus (h:=1) (c:=12) ?_ ?_
  · exact ansa_0_5
  refine Fused.plus (h:=1) (c:=11) ?_ ?_
  · exact ansa_0_6
  refine Fused.plus (h:=1) (c:=10) ?_ ?_
  · exact ansa_0_7
  refine Fused.plus (h:=1) (c:=9) ?_ ?_
  · exact ansa_0_8
  refine Fused.plus (h:=2) (c:=7) ?_ ?_
  · exact ansa_0_9
  refine Fused.plus (h:=3) (c:=4) ?_ ?_
  · exact ansa_0_10
  refine Fused.plus (h:=2) (c:=2) ?_ ?_
  · exact ansa_0_11
  refine Fused.plus (h:=1) (c:=1) ?_ ?_
  · exact ansa_0_12
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_0_13
  exact Fused.empty _
theorem ansa : Fused.solve cfg 17 na = ⟨false,20⟩ := by
  apply Fused.step (c:=19) shapea
  refine Fused.plus (h:=19) (c:=0) ?_ ?_
  · exact ansa_0
  exact Fused.empty _
theorem ansb : Fused.solve cfg 16 nb = ⟨false,0⟩ := by
  apply Fused.step (c:=0) shapeb
  exact Fused.empty _
theorem rejected : evaluate proposal row 17 = ⟨false,20⟩ := Fused.result17 (pot:=proposal) (row:=row) (c:=20) (k:=0) (by decide +kernel) ansa ansb
#print axioms rejected
end Chess.Cpp.KernelBench.P17R122
