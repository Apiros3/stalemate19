import CppCheckedData
import CppSetup

/-! Static fields of the 19-ply comparison. Values are literal digits
    packed in C++ order with square a1 as the low digit. -/
namespace Chess.Cpp.PriceExample
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
open Kind
def input : Array Int := #[23, -1, -1, 15, 22, 5, 6, 7, -1, -1, -1, -1, 12, 21, 14, 31, 0, 1, 2097152, 549756862464, 0, 0, 0]

def valueBits : Kind → Nat
  | rook => 0x1000001000001000a0100000100024c249000000000000
  | knight => 0xa08200040040004000000040000200
  | bishop => 0x1200008a40040008200004000008200000040
  | queen => 0x1000001001201008a4104000920024c249008200000040
  | king => 0xa0000000920000c200008200000000
  | pawn => 0xa00000008200004000000000000240
def values (k : Kind) (s : Sq) := (valueBits k >>> (3*index s))%8
def config := fromInput input ⟨9,values⟩
def deathBits : Nat := 0xc78f1e3c78f1e3c78f1e3c78f1e3038f1e3c78f1e3c6071e3c78f1e3c78c0e30204081c78f1810204081c78f1e30000000c78f1e3c600063
def surface : Surface := ⟨fun s => (20576:Nat).testBit (index s), fun s => (deathBits >>> (7*index s))%128⟩
def bids : Bids := ⟨fun g => if g.opt = [(4,2)] then 4 else 5, [], fun _ => 0⟩

theorem walls : wallCheck config surface darkStart 9=true := by decide +kernel
#print axioms walls
theorem funding : endpoints config bids=true := by decide +kernel
#print axioms funding

open Kind
def destCheck (k : Kind) (t : Sq) :=
  let v := Routes.reward config.pot.val k t
  decide (v ≤ 1) || squares.all fun s =>
    !Routes.shape k s t || !permit surface k s t ||
    decide (v ≤ config.pot.val k s + toll surface k ⟨s,t,queen⟩)

theorem focus : (Routes.kinds.all fun k => squares.all fun t =>
    decide (Routes.reward config.pot.val k t ≤ 1 ∨ t=(4,2) ∨ t=(7,4)))=true := by decide +kernel
#print axioms focus
theorem rook0 : destCheck rook (4,2)=true := by decide +kernel
#print axioms rook0
theorem rook1 : destCheck rook (7,4)=true := by decide +kernel
#print axioms rook1
theorem knight0 : destCheck knight (4,2)=true := by decide +kernel
#print axioms knight0
theorem knight1 : destCheck knight (7,4)=true := by decide +kernel
#print axioms knight1
theorem bishop0 : destCheck bishop (4,2)=true := by decide +kernel
#print axioms bishop0
theorem bishop1 : destCheck bishop (7,4)=true := by decide +kernel
#print axioms bishop1
theorem queen0 : destCheck queen (4,2)=true := by decide +kernel
#print axioms queen0
theorem queen1 : destCheck queen (7,4)=true := by decide +kernel
#print axioms queen1
theorem king0 : destCheck king (4,2)=true := by decide +kernel
#print axioms king0
theorem king1 : destCheck king (7,4)=true := by decide +kernel
#print axioms king1
theorem pawn0 : destCheck pawn (4,2)=true := by decide +kernel
#print axioms pawn0
theorem pawn1 : destCheck pawn (7,4)=true := by decide +kernel
#print axioms pawn1

theorem edges : edgeCheck config surface=true := by
  apply (Bool.and_eq_true ..).mpr
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro k hk
  apply List.all_eq_true.mpr
  intro t ht
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp focus k hk) t ht)
  rcases h with small|rfl|rfl
  · exact (Bool.or_eq_true ..).mpr (.inl (decide_eq_true small))
  · change destCheck k (4,2)=true
    cases k with
    | pawn => exact pawn0
    | knight => exact knight0
    | bishop => exact bishop0
    | rook => exact rook0
    | queen => exact queen0
    | king => exact king0
  · change destCheck k (7,4)=true
    cases k with
    | pawn => exact pawn1
    | knight => exact knight1
    | bishop => exact bishop1
    | rook => exact rook1
    | queen => exact queen1
    | king => exact king1

def certifiedPrices : Tariffs config surface :=
  fromAudit (b:=bids) ((Bool.and_eq_true ..).mpr ⟨funding,edges⟩)
#print axioms certifiedPrices
end Chess.Cpp.PriceExample
