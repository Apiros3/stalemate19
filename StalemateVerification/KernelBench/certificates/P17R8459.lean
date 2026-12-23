import NodeProof
namespace Chess.Cpp.KernelBench.P17R8459
set_option maxRecDepth 200000
set_option maxHeartbeats 200000000

def row : Array Int := #[-1, 18, -1, -1, 20, 5, -1, -1, 8, -1, 10, 11, 12, 22, 14, 31, 0, 3, 264192, 550829621248, 1, 1, 0]
def digits : Kind → Nat
  | .rook => 0x30000000000000003000000000000000300000000000003030000000000000005000000000000030803030303030300000000000000000000000000000000
  | .knight => 0x3000300000000000005000300000000000800000000000300000200000000000300030000000000
  | .bishop => 0x2000000000003000002000000030000000002000300000003000003000000000305030002000000000800000002000303000300000003000000000300040002
  | .queen => 0x2030000000003000203000000030202020302000300020003030003000202000305030002000200030803030303030303000300000003000303030303040303
  | .king => 0x3000000000000000005000000000000000000000000000300000000000000000000000000000000
  | .pawn => 0x3000000000000000305030000000000000800000002000302000200000003000303030303040303
def proposal (_ : Array Int) : Potential :=
  ⟨23, fun k s => (digits k >>> (8 * index s)) % 256⟩

def cfg := fromInput row (proposal row)
def na : Node := root cfg black 8 9 0
theorem shapea : Fused.frontier cfg 17 na = some (1,[⟨(7,6),(7,4),.queen⟩]) := by decide +kernel
def na_0 : Node := child cfg na ⟨(7,6),(7,4),.queen⟩
theorem shapea_0 : Fused.frontier cfg 16 na_0 = some (1,[⟨(1,0),(0,2),.queen⟩,⟨(1,0),(2,2),.queen⟩,⟨(6,0),(5,2),.queen⟩,⟨(6,0),(7,2),.queen⟩,⟨(1,1),(1,2),.queen⟩,⟨(1,1),(1,3),.queen⟩,⟨(7,1),(7,2),.queen⟩,⟨(7,1),(7,3),.queen⟩]) := by decide +kernel
def na_0_0 : Node := child cfg na_0 ⟨(1,0),(0,2),.queen⟩
theorem shapea_0_0 : Fused.frontier cfg 15 na_0_0 = some (1,[]) := by decide +kernel
def na_0_1 : Node := child cfg na_0 ⟨(1,0),(2,2),.queen⟩
theorem shapea_0_1 : Fused.frontier cfg 15 na_0_1 = some (1,[]) := by decide +kernel
def na_0_2 : Node := child cfg na_0 ⟨(6,0),(5,2),.queen⟩
theorem shapea_0_2 : Fused.frontier cfg 15 na_0_2 = some (1,[]) := by decide +kernel
def na_0_3 : Node := child cfg na_0 ⟨(6,0),(7,2),.queen⟩
theorem shapea_0_3 : Fused.frontier cfg 15 na_0_3 = some (1,[]) := by decide +kernel
def na_0_4 : Node := child cfg na_0 ⟨(1,1),(1,2),.queen⟩
theorem shapea_0_4 : Fused.frontier cfg 15 na_0_4 = some (1,[]) := by decide +kernel
def na_0_5 : Node := child cfg na_0 ⟨(1,1),(1,3),.queen⟩
theorem shapea_0_5 : Fused.frontier cfg 15 na_0_5 = some (1,[]) := by decide +kernel
def na_0_6 : Node := child cfg na_0 ⟨(7,1),(7,2),.queen⟩
theorem shapea_0_6 : Fused.frontier cfg 15 na_0_6 = some (1,[]) := by decide +kernel
def na_0_7 : Node := child cfg na_0 ⟨(7,1),(7,3),.queen⟩
theorem shapea_0_7 : Fused.frontier cfg 15 na_0_7 = some (1,[]) := by decide +kernel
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
theorem ansa_0 : Fused.solve cfg 16 na_0 = ⟨false,9⟩ := by
  apply Fused.step (c:=8) shapea_0
  refine Fused.plus (h:=1) (c:=7) ?_ ?_
  · exact ansa_0_0
  refine Fused.plus (h:=1) (c:=6) ?_ ?_
  · exact ansa_0_1
  refine Fused.plus (h:=1) (c:=5) ?_ ?_
  · exact ansa_0_2
  refine Fused.plus (h:=1) (c:=4) ?_ ?_
  · exact ansa_0_3
  refine Fused.plus (h:=1) (c:=3) ?_ ?_
  · exact ansa_0_4
  refine Fused.plus (h:=1) (c:=2) ?_ ?_
  · exact ansa_0_5
  refine Fused.plus (h:=1) (c:=1) ?_ ?_
  · exact ansa_0_6
  refine Fused.plus (h:=1) (c:=0) ?_ ?_
  · exact ansa_0_7
  exact Fused.empty _
theorem ansa : Fused.solve cfg 17 na = ⟨false,10⟩ := by
  apply Fused.step (c:=9) shapea
  refine Fused.plus (h:=9) (c:=0) ?_ ?_
  · exact ansa_0
  exact Fused.empty _
theorem ansb : Fused.solve cfg 16 nb = ⟨false,0⟩ := by
  apply Fused.step (c:=0) shapeb
  exact Fused.empty _
theorem rejected : evaluate proposal row 17 = ⟨false,10⟩ := Fused.result17 (pot:=proposal) (row:=row) (c:=10) (k:=0) (by decide +kernel) ansa ansb
#print axioms rejected
end Chess.Cpp.KernelBench.P17R8459
