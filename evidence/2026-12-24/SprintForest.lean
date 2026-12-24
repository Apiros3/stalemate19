import Stalemate.Certificate.Assembly
import SprintNode_0
import SprintNode_1
import SprintNode_2
import SprintNode_3
import SprintNode_4
import SprintNode_5
import SprintNode_6
import SprintNode_7
import SprintNode_8
import SprintNode_9
import SprintNode_10
import SprintNode_11
import SprintNode_12
import SprintNode_13
import SprintNode_14
import SprintNode_15
import SprintNode_16
import SprintNode_17
import SprintNode_18
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintForest
theorem from0 : rangeOK (child []) 0 1=true :=
  single (p:=[]) (i:=0) SprintNode_0.checked
theorem from1 : rangeOK (child []) 1 1=true :=
  single (p:=[]) (i:=1) SprintNode_1.checked
theorem from2 : rangeOK (child []) 2 1=true :=
  single (p:=[]) (i:=2) SprintNode_2.checked
theorem from3 : rangeOK (child []) 3 1=true :=
  single (p:=[]) (i:=3) SprintNode_3.checked
theorem from4 : rangeOK (child []) 4 1=true :=
  single (p:=[]) (i:=4) SprintNode_4.checked
theorem from5 : rangeOK (child []) 5 1=true :=
  single (p:=[]) (i:=5) SprintNode_5.checked
theorem from6 : rangeOK (child []) 6 1=true :=
  single (p:=[]) (i:=6) SprintNode_6.checked
theorem from7 : rangeOK (child []) 7 1=true :=
  single (p:=[]) (i:=7) SprintNode_7.checked
theorem from8 : rangeOK (child []) 8 1=true :=
  single (p:=[]) (i:=8) SprintNode_8.checked
theorem from9 : rangeOK (child []) 9 1=true :=
  single (p:=[]) (i:=9) SprintNode_9.checked
theorem from10 : rangeOK (child []) 10 1=true :=
  single (p:=[]) (i:=10) SprintNode_10.checked
theorem from11 : rangeOK (child []) 11 1=true :=
  single (p:=[]) (i:=11) SprintNode_11.checked
theorem from12 : rangeOK (child []) 12 1=true :=
  single (p:=[]) (i:=12) SprintNode_12.checked
theorem from13 : rangeOK (child []) 13 1=true :=
  single (p:=[]) (i:=13) SprintNode_13.checked
theorem from14 : rangeOK (child []) 14 1=true :=
  single (p:=[]) (i:=14) SprintNode_14.checked
theorem from15 : rangeOK (child []) 15 1=true :=
  single (p:=[]) (i:=15) SprintNode_15.checked
theorem from16 : rangeOK (child []) 16 1=true :=
  single (p:=[]) (i:=16) SprintNode_16.checked
theorem from17 : rangeOK (child []) 17 1=true :=
  single (p:=[]) (i:=17) SprintNode_17.checked
theorem from18 : rangeOK (child []) 18 1=true :=
  single (p:=[]) (i:=18) SprintNode_18.checked
theorem join0_2 : rangeOK (child []) 0 2=true :=
  rangeJoin (f:=child []) (base:=0) (i:=1) (j:=1) from0 from1
theorem join2_2 : rangeOK (child []) 2 2=true :=
  rangeJoin (f:=child []) (base:=2) (i:=1) (j:=1) from2 from3
theorem join4_2 : rangeOK (child []) 4 2=true :=
  rangeJoin (f:=child []) (base:=4) (i:=1) (j:=1) from4 from5
theorem join6_2 : rangeOK (child []) 6 2=true :=
  rangeJoin (f:=child []) (base:=6) (i:=1) (j:=1) from6 from7
theorem join8_2 : rangeOK (child []) 8 2=true :=
  rangeJoin (f:=child []) (base:=8) (i:=1) (j:=1) from8 from9
theorem join10_2 : rangeOK (child []) 10 2=true :=
  rangeJoin (f:=child []) (base:=10) (i:=1) (j:=1) from10 from11
theorem join12_2 : rangeOK (child []) 12 2=true :=
  rangeJoin (f:=child []) (base:=12) (i:=1) (j:=1) from12 from13
theorem join14_2 : rangeOK (child []) 14 2=true :=
  rangeJoin (f:=child []) (base:=14) (i:=1) (j:=1) from14 from15
theorem join16_2 : rangeOK (child []) 16 2=true :=
  rangeJoin (f:=child []) (base:=16) (i:=1) (j:=1) from16 from17
theorem join0_4 : rangeOK (child []) 0 4=true :=
  rangeJoin (f:=child []) (base:=0) (i:=2) (j:=2) join0_2 join2_2
theorem join4_4 : rangeOK (child []) 4 4=true :=
  rangeJoin (f:=child []) (base:=4) (i:=2) (j:=2) join4_2 join6_2
theorem join8_4 : rangeOK (child []) 8 4=true :=
  rangeJoin (f:=child []) (base:=8) (i:=2) (j:=2) join8_2 join10_2
theorem join12_4 : rangeOK (child []) 12 4=true :=
  rangeJoin (f:=child []) (base:=12) (i:=2) (j:=2) join12_2 join14_2
theorem join16_3 : rangeOK (child []) 16 3=true :=
  rangeJoin (f:=child []) (base:=16) (i:=2) (j:=1) join16_2 from18
theorem join0_8 : rangeOK (child []) 0 8=true :=
  rangeJoin (f:=child []) (base:=0) (i:=4) (j:=4) join0_4 join4_4
theorem join8_8 : rangeOK (child []) 8 8=true :=
  rangeJoin (f:=child []) (base:=8) (i:=4) (j:=4) join8_4 join12_4
theorem join0_16 : rangeOK (child []) 0 16=true :=
  rangeJoin (f:=child []) (base:=0) (i:=8) (j:=8) join0_8 join8_8
theorem join0_19 : rangeOK (child []) 0 19=true :=
  rangeJoin (f:=child []) (base:=0) (i:=16) (j:=3) join0_16 join16_3
theorem checked : LeastStalemate 19 := Sprint.Cert.finish join0_19
#check checked
#print axioms checked
end SprintForest
