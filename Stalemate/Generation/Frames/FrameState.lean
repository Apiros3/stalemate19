import Stalemate.Generation.Frames.FrameLayout
import Stalemate.Generation.Fees.CostPrice
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
open BitSearch.Fast
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

structure Budget where
  ps : Pawns
  cap : Int
  tax : Int
  own : Int
  ownLow : Int
  h : Nat
  w : Nat
  d : Nat
  price : Nat
  plain : Bool

def taxed := boardMask (squares.filter fun s => decide (costly s))
def low : BitSearch.U := 0xffffffffffff

@[noinline] def prepare (b : Seed) : Budget :=
  let ps := encodePawns b.k b.slots
  ⟨ps,BitSearch.pop (ps.caps &&& low),BitSearch.pop (ps.caps &&& taxed),
   BitSearch.pop ps.own,BitSearch.pop (ps.own &&& low),b.run.s.h,b.remain,b.run.s.d,
    cachedTotal b,decide (b.slotsToFill=[])⟩

def needBits (y : Budget) (z : Officer) := (z.asks &&& (~~~y.ps.taken)) ||| y.ps.own
def occupiedBits (y : Budget) (z : Officer) := z.frozen ||| y.ps.taken
def room (y : Budget) (z : Officer) : Int := min z.amount y.w
def size (y : Budget) (z : Officer) : Int := BitSearch.pop (needBits y z)
def saved (y : Budget) (z : Officer) :=
  min y.cap ((BitSearch.pop (needBits y z &&& y.ps.caps) : Int) + y.w - size y z)

def common (y : Budget) :=
  decide ((y.h:Int) + y.d + y.cap - y.w ≤ 9 ∧
    (y.price:Int) + y.cap + y.tax ≤ 9 + 2*y.w ∧ y.ownLow ≤ y.w)

def localCuts (y : Budget) (z : Officer) :=
  decide (z.home ≤ min 7 (y.w:Int) ∧ z.frozen &&& y.ps.taken = 0 ∧
    (y.h:Int) + z.amount - room y z < 9 ∧ size y z ≤ room y z+1 ∧
    (y.h:Int) + z.amount + y.d + y.cap - y.w - saved y z ≤ 9)

def finalCuts (y : Budget) (z : Officer) :=
  decide (y.own ≤ y.w ∧ size y z ≤ room y z ∧
    (y.h:Int) + z.amount - room y z < 9 ∧
    (y.h:Int) + z.amount + y.d + y.cap - y.w - saved y z ≤ 9 ∧
    (y.price:Int) + y.cap + y.tax ≤ 9 + 2*saved y z)

theorem bit_clear {u : BitSearch.U} {s : Sq} (hs : s∈squares) :
    bit (~~~u) (index s)=true ↔ ¬bit u (index s)=true := by
  have lt : index s<64 := by have := (mem_squares _).mp hs;unfold index;omega
  rw [bit_not _ lt,Bool.not_eq_true',Bool.eq_false_iff]

theorem need_eq (b : Seed) : Rep (needBits (prepare b) (encoded b)) b.req := by
  intro s hs
  rw [needBits,bit_or,Bool.or_eq_true,bit_and,Bool.and_eq_true,bit_clear hs,asks_eq b s hs]
  change _ ∧ ¬bit (encodePawns b.k b.slots).taken (index s)=true ∨
    bit (encodePawns b.k b.slots).own (index s)=true ↔ _
  rw [taken_eq b hs,own_eq b hs];rfl

theorem occupied_eq (b : Seed) : Rep (occupiedBits (prepare b) (encoded b)) b.occ := by
  intro s hs
  rw [occupiedBits,bit_or,Bool.or_eq_true,frozen_eq b s hs]
  change _ ∨ bit (encodePawns b.k b.slots).taken (index s)=true ↔ _
  rw [taken_eq b hs];rfl

def readWord (p : Chess.Generator.Cpp.Mask) (d : DecidablePred p)
    (word : BitSearch.U) (valid : Rep word p) : DecidablePred p := fun s =>
  if hs : inside s=true then
    let h := valid _ ((mem_squares _).mpr (of_decide_eq_true hs))
    if mark : bit word (index s)=true then .isTrue (h.mp mark)
    else .isFalse (mt h.mpr mark)
  else d s

def packed (b : Seed) (y : Budget) (z : Officer) (hy : y=prepare b) (hz : z=encoded b) : Run :=
  ⟨b.run.s,
    readWord b.occ b.decOcc (occupiedBits y z) (by rw [hy,hz];exact occupied_eq b),
    readWord b.req b.decReq (needBits y z) (by rw [hy,hz];exact need_eq b),
    readWord b.maybe b.decMaybe z.ignored (by rw [hz];exact ignored_eq b),
    readWord b.caps b.decCaps y.ps.caps (by rw [hy];exact fun _ hs => caps_eq b hs)⟩

theorem packed_eq (b : Seed) (y : Budget) (z : Officer) (hy : y=prepare b) (hz : z=encoded b) :
    packed b y z hy hz=b.run := by
  have same (p : Chess.Generator.Cpp.Mask) (d : DecidablePred p) (u : BitSearch.U) (v : Rep u p) :
      readWord p d u v=d := by funext s; exact Subsingleton.elim _ _
  unfold packed
  rw [same,same,same,same]
  rfl

#print axioms packed_eq
end Chess.Generator.Scan.Rapid
