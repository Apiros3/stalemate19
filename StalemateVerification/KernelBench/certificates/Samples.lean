import P17R8
import P17R41
import P17R384
import P17R4012
import P17R3975
import P17R8459
import P17R122
import P18R57
import P18R608
import P18R770
import P18R634
import P18R53325
import P18R1204
import P18R17252
import KernelBundle
namespace Chess.Cpp.KernelBench
set_option maxHeartbeats 10000000

def sample17 : List (Entry 17) := [
  ⟨P17R8.row,P17R8.proposal,by decide +kernel,P17R8.rejected⟩,
  ⟨P17R41.row,P17R41.proposal,by decide +kernel,P17R41.rejected⟩,
  ⟨P17R384.row,P17R384.proposal,by decide +kernel,P17R384.rejected⟩,
  ⟨P17R4012.row,P17R4012.proposal,by decide +kernel,P17R4012.rejected⟩,
  ⟨P17R3975.row,P17R3975.proposal,by decide +kernel,P17R3975.rejected⟩,
  ⟨P17R8459.row,P17R8459.proposal,by decide +kernel,(bad_of_count P17R8459.rejected)⟩,
  ⟨P17R122.row,P17R122.proposal,by decide +kernel,(bad_of_count P17R122.rejected)⟩]

theorem complete17 (hash : Node → Nat) :
    negative 17 (sample17.map Entry.row) (prices sample17) hash=true :=
  checked sample17 hash
#print axioms complete17


def sample18 : List (Entry 18) := [
  ⟨P18R57.row,P18R57.proposal,by decide +kernel,P18R57.rejected⟩,
  ⟨P18R608.row,P18R608.proposal,by decide +kernel,P18R608.rejected⟩,
  ⟨P18R770.row,P18R770.proposal,by decide +kernel,P18R770.rejected⟩,
  ⟨P18R634.row,P18R634.proposal,by decide +kernel,P18R634.rejected⟩,
  ⟨P18R53325.row,P18R53325.proposal,by decide +kernel,P18R53325.rejected⟩,
  ⟨P18R1204.row,P18R1204.proposal,by decide +kernel,P18R1204.rejected⟩,
  ⟨P18R17252.row,P18R17252.proposal,by decide +kernel,(bad_of_count P18R17252.rejected)⟩]

theorem complete18 (hash : Node → Nat) :
    negative 18 (sample18.map Entry.row) (prices sample18) hash=true :=
  checked sample18 hash
#print axioms complete18

end Chess.Cpp.KernelBench
