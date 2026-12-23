import CppCheckedData
import CppSetup

/-! Static fields of the 18-ply comparison, archive row 608. Values are literal digits
    packed in C++ order with square a1 as the low digit. -/
namespace Chess.Cpp.NegativePrice
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
open Kind
def input : Array Int := #[21, 11, 4, 5, 12, 14, 6, 7, -1, -1, -1, -1, -1, 13, 23, 15, 0, 0, 2099200, 2147483648, 1, 0, 0]

def valueBits : Kind → Nat
  | rook => 0xa00000a00000000049000000
  | knight => 0xa00000a00000000000000000
  | bishop => 0xa00000b40000a00000000000000000
  | queen => 0xa00000b40000a00000000049000000
  | king => 0xa00000000000000000000000
  | pawn => 0xa00000a00000000000000000
def values (k : Kind) (s : Sq) := (valueBits k >>> (3*index s))%8
def config := fromInput input ⟨16,values⟩
def deathBits : Nat := 0xc78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1800000000c78f1e3c78f1e3
def surface : Surface := ⟨fun s => (41024:Nat).testBit (index s), fun s => (deathBits >>> (7*index s))%128⟩
def bids : Bids := ⟨fun g => if g.kind=some rook then 1 else 5, [((6,1),7)], fun _ => 5⟩
theorem walls : wallCheck config surface start 9=true := by decide +kernel
#print axioms walls
theorem funding : endpoints config bids=true := by decide +kernel
#print axioms funding

def destCheck (k : Kind) (t : Sq) :=
  let v := Routes.reward config.pot.val k t
  decide (v ≤ 1) || squares.all fun s =>
    !Routes.shape k s t || !permit surface k s t ||
    decide (v ≤ config.pot.val k s + toll surface k ⟨s,t,queen⟩)

theorem focus : (Routes.kinds.all fun k => squares.all fun t =>
    decide (Routes.reward config.pot.val k t ≤ 1 ∨ t=(7,2) ∨ t=(7,3) ∨ t=(6,3) ∨ t=(7,4)))=true := by decide +kernel
#print axioms focus
theorem rook0 : destCheck rook (7,2)=true := by decide +kernel
theorem rook1 : destCheck rook (7,3)=true := by decide +kernel
theorem rook2 : destCheck rook (6,3)=true := by decide +kernel
theorem rook3 : destCheck rook (7,4)=true := by decide +kernel
theorem knight0 : destCheck knight (7,2)=true := by decide +kernel
theorem knight1 : destCheck knight (7,3)=true := by decide +kernel
theorem knight2 : destCheck knight (6,3)=true := by decide +kernel
theorem knight3 : destCheck knight (7,4)=true := by decide +kernel
theorem bishop0 : destCheck bishop (7,2)=true := by decide +kernel
theorem bishop1 : destCheck bishop (7,3)=true := by decide +kernel
theorem bishop2 : destCheck bishop (6,3)=true := by decide +kernel
theorem bishop3 : destCheck bishop (7,4)=true := by decide +kernel
theorem queen0 : destCheck queen (7,2)=true := by decide +kernel
theorem queen1 : destCheck queen (7,3)=true := by decide +kernel
theorem queen2 : destCheck queen (6,3)=true := by decide +kernel
theorem queen3 : destCheck queen (7,4)=true := by decide +kernel
theorem king0 : destCheck king (7,2)=true := by decide +kernel
theorem king1 : destCheck king (7,3)=true := by decide +kernel
theorem king2 : destCheck king (6,3)=true := by decide +kernel
theorem king3 : destCheck king (7,4)=true := by decide +kernel
theorem pawn0 : destCheck pawn (7,2)=true := by decide +kernel
theorem pawn1 : destCheck pawn (7,3)=true := by decide +kernel
theorem pawn2 : destCheck pawn (6,3)=true := by decide +kernel
theorem pawn3 : destCheck pawn (7,4)=true := by decide +kernel

theorem edges : edgeCheck config surface=true := by
  apply (Bool.and_eq_true ..).mpr
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro k hk
  apply List.all_eq_true.mpr
  intro t ht
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp focus k hk) t ht)
  rcases h with small|rfl|rfl|rfl|rfl
  · exact (Bool.or_eq_true ..).mpr (.inl (decide_eq_true small))
  · change destCheck k (7,2)=true
    cases k with
    | rook => exact rook0
    | knight => exact knight0
    | bishop => exact bishop0
    | queen => exact queen0
    | king => exact king0
    | pawn => exact pawn0
  · change destCheck k (7,3)=true
    cases k with
    | rook => exact rook1
    | knight => exact knight1
    | bishop => exact bishop1
    | queen => exact queen1
    | king => exact king1
    | pawn => exact pawn1
  · change destCheck k (6,3)=true
    cases k with
    | rook => exact rook2
    | knight => exact knight2
    | bishop => exact bishop2
    | queen => exact queen2
    | king => exact king2
    | pawn => exact pawn2
  · change destCheck k (7,4)=true
    cases k with
    | rook => exact rook3
    | knight => exact knight3
    | bishop => exact bishop3
    | queen => exact queen3
    | king => exact king3
    | pawn => exact pawn3

def certifiedPrices : Tariffs config surface :=
  fromAudit (b:=bids) ((Bool.and_eq_true ..).mpr ⟨funding,edges⟩)
#print axioms certifiedPrices

theorem rejected : (evaluate (fun _ => config.pot) input 18).found=false := by decide +kernel
#print axioms rejected
end Chess.Cpp.NegativePrice
