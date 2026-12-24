import Stalemate.Bitboard.Board.LineCore
namespace BitSearch.Fast.Site
open BitSearch.Correct
variable {b : Board} {c : Nat} {m : Move}

def roy (i : Nat) := decide (i=4 ∨ i=20)
def light (i : Nat) := decide (i<16)
def dark (i : Nat) := decide (16≤i ∧ i<32)
def hit (b : Board) (m : Move) :=
  if m.cap<32 then (line b).remove m.cap else line b
def next (b : Board) (m : Move) := (hit b m).shift m.id m.dst
def last (b : Board) (m : Move) :=
  if m.castle<32 then (next b m).shift m.castle (rookTo m.dst) else next b m

structure Safe (b : Board) (m : Move) (c : Nat) : Prop where
  len : b.idx.size=144
  side : c=0 ∨ c=1
  mover : m.id<32
  color : m.id<16 ↔ c=0
  src : b.pos m.id<64
  dest : m.dst<64
  taken : m.cap<32 → b.pos m.cap<64 ∧ m.cap≠m.id ∧ roy m.cap=false ∧ (c=0 → 16≤m.cap)
  free : (hit b m).who m.dst=32
  promo : m.pr<6 → b.kind m.id=5 ∧ m.pr≠4
  fort : m.castle<32 → m.cap=32 ∧ m.id=kingId c ∧
    (∃ j, (j=0 ∨ j=1) ∧ m.castle=rookId c j) ∧
    b.pos m.castle<64 ∧ rookTo m.dst<64 ∧
    rookTo m.dst≠m.dst ∧ b.who (rookTo m.dst)=32

variable (h : Safe b m c)
include h
theorem Safe.rook (r : m.castle<32) :
    m.id ≠ m.castle ∧ (m.id<16 ↔ m.castle<16) ∧ roy m.castle=false := by
  obtain ⟨_,eq,⟨j,jj,e⟩,_,_,_,_⟩ := h.fort r
  rw [eq,e];rcases h.side with a|a <;> rw [a] <;> rcases jj with rfl|rfl <;> decide

theorem Safe.hitPos : (hit b m).pos m.id=b.pos m.id := by
  unfold hit
  split
  · next taken =>
    simp [Line.remove,line,(h.taken taken).2.1]
  · rfl

theorem Safe.rookPos (r : m.castle<32) : (next b m).pos m.castle=b.pos m.castle := by
  have d := (h.rook r).1
  simp [next,hit,(h.fort r).1,Line.shift,Line.put,Line.remove,d,line]

theorem Safe.hitValid (k : OK (line b)) : OK (hit b m) := by
  unfold hit
  split
  · next cap => exact k.remove cap (h.taken cap).1
  · exact k

theorem Safe.nextValid (k : OK (line b)) : OK (next b m) :=
  (h.hitValid k).shift h.mover (h.hitPos.symm ▸ h.src) h.dest h.free

theorem Safe.rookFree (r : m.castle<32) : (next b m).who (rookTo m.dst)=32 := by
  obtain ⟨e,_,_,_,_,ne,empty⟩ := h.fort r
  simp [next,hit,e,Line.shift,Line.put,Line.remove,line,Ne.symm ne,empty]

theorem Safe.lastValid (k : OK (line b)) : OK (last b m) := by
  unfold last
  split
  · next r =>
    obtain ⟨_,_,_,live,on,_,_⟩ := h.fort r
    exact (h.nextValid k).shift r (by rw [h.rookPos r];exact live) on (h.rookFree r)
  · exact h.nextValid k

def shifted (b : Board) (m : Move) (f : Nat → Bool) (x : Bool) (s : Nat) :=
  let y := if m.cap<32 then flip x f m.cap (sq (b.pos m.cap)) s else x
  let z := flip y f m.id (sq (b.pos m.id) ||| sq m.dst) s
  if m.castle<32 then flip z f m.castle (sq (b.pos m.castle) ||| sq (rookTo m.dst)) s else z

theorem Safe.updated (k : OK (line b)) (f : Nat → Bool) (off : f 32=false) (s : Nat) :
    f ((last b m).who s) = shifted b m f (f (b.who s)) s := by
  have cap : bitAt (hit b m) f s =
      if m.cap<32 then flip (f (b.who s)) f m.cap (sq (b.pos m.cap)) s else f (b.who s) := by
    unfold hit
    split
    · next ok => exact remove_bit k ok (h.taken ok).1 f off s
    · rfl
  have moving := shift_bit (h.hitValid k) h.mover (by rw [h.hitPos];exact h.src)
    h.dest h.free f off s
  rw [h.hitPos,cap] at moving
  change bitAt (last b m) f s = _
  unfold last shifted
  split
  · next r =>
    obtain ⟨_,_,_,live,on,_,_⟩ := h.fort r
    rw [shift_bit (h.nextValid k) r (by rw [h.rookPos r];exact live) on (h.rookFree r) f off s,
      h.rookPos r]
    unfold next
    rw [moving]
  · exact moving

#print axioms Safe.lastValid
#print axioms Safe.updated
end BitSearch.Fast.Site
