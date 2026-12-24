import Stalemate.Bitboard.Refinement.GeometryRule
/-! The two inverse maps carried in the board bytes. Removing a live
    identity or moving it to an empty square preserves both directions.
    Bitboard updates can be handled uniformly for any group of identities. -/
namespace BitSearch.Fast.Site
structure Line where
  who : Nat → Nat
  pos : Nat → Nat

structure OK (v : Line) : Prop where
  small : ∀ i, i<32 → v.pos i≤64
  back : ∀ i, i<32 → v.pos i<64 → v.who (v.pos i)=i
  there : ∀ s, s<64 → v.who s<32 → v.pos (v.who s)=s
  exactEmpty : ∀ s, s<64 → v.who s≤32

def line (b : Board) : Line := ⟨b.who,b.pos⟩
def Line.remove (v : Line) (i : Nat) : Line :=
  ⟨fun s => if v.pos i=s then 32 else v.who s,
   fun j => if i=j then 64 else v.pos j⟩
def Line.put (v : Line) (i t : Nat) : Line :=
  ⟨fun s => if t=s then i else v.who s,
   fun j => if i=j then t else v.pos j⟩
def Line.shift (v : Line) (i t : Nat) := (v.remove i).put i t

variable {v : Line} {i j t s : Nat}

theorem OK.apart (h : OK v) (hi : i<32) (hj : j<32)
    (live : v.pos i<64) (ne : i≠j) : v.pos i≠v.pos j := by
  intro e
  apply ne
  rw [←h.back i hi live,e,h.back j hj (e ▸ live)]

theorem OK.vacant (h : OK v) (hi : i<32) (ht : t<64) (emp : v.who t=32) :
    v.pos i≠t := by
  intro e
  have w := h.back i hi (e.symm ▸ ht)
  rw [e,emp] at w
  omega

theorem OK.remove (h : OK v) (hi : i<32) (live : v.pos i<64) :
    OK (v.remove i) := by
  constructor
  · intro j hj
    simp only [Line.remove]
    split
    · omega
    · exact h.small _ hj
  · intro j hj on
    simp only [Line.remove] at on ⊢
    split at on
    · omega
    · next ne =>
      rw [if_neg ne,if_neg (h.apart hi hj live ne)]
      exact h.back _ hj on
  · intro a ha on
    simp only [Line.remove] at on ⊢
    split at on
    · omega
    · next ne =>
      have bound := h.there a ha on
      have diff : i≠v.who a := by intro eq; rw [eq] at ne; contradiction
      rw [if_neg ne,if_neg diff,bound]
  · intro a ha
    simp only [Line.remove]
    split
    · omega
    · exact h.exactEmpty _ ha

theorem OK.put (h : OK v) (hi : i<32) (gone : v.pos i=64) (ht : t<64) (emp : v.who t=32) :
    OK (v.put i t) := by
  constructor
  · intro j hj
    simp only [Line.put]
    split
    · omega
    · exact h.small _ hj
  · intro j hj on
    simp only [Line.put] at on ⊢
    split at on
    · next eq => simp [eq]
    · next ne =>
      rw [if_neg ne,if_neg (h.vacant hj ht emp).symm]
      exact h.back _ hj on
  · intro a ha on
    simp only [Line.put] at on ⊢
    split at on
    · next eq => simp [eq]
    · next ne =>
      have bound := h.there a ha on
      have diff : i≠v.who a := by intro eq; rw [eq,bound] at gone;omega
      rw [if_neg ne,if_neg diff,bound]
  · intro a ha
    simp only [Line.put]
    split
    · omega
    · exact h.exactEmpty _ ha

theorem OK.shift (h : OK v) (hi : i<32) (live : v.pos i<64) (ht : t<64) (emp : v.who t=32) :
    OK (v.shift i t) :=
  (h.remove hi live).put hi (by simp [Line.remove]) ht (by simp [Line.remove,emp])

def bitAt (v : Line) (f : Nat → Bool) (s : Nat) := f (v.who s)
def flip (x : Bool) (f : Nat → Bool) (i : Nat) (mask : U) (s : Nat) :=
  if f i then x ^^ bit mask s else x

theorem remove_bit (h : OK v) (hi : i<32) (live : v.pos i<64)
    (f : Nat → Bool) (off : f 32=false) (s : Nat) :
    bitAt (v.remove i) f s = flip (bitAt v f s) f i (sq (v.pos i)) s := by
  by_cases atS : v.pos i=s
  · subst s; simp [bitAt,Line.remove,flip,bit_sq live,off,h.back i hi live]
  · simp [bitAt,Line.remove,flip,bit_sq live,atS]

theorem shift_bit (h : OK v) (hi : i<32) (live : v.pos i<64)
    (ht : t<64) (emp : v.who t=32) (f : Nat → Bool) (off : f 32=false) (s : Nat) :
    bitAt (v.shift i t) f s = flip (bitAt v f s) f i (sq (v.pos i) ||| sq t) s := by
  by_cases dest : t=s
  · subst s
    simp [bitAt,Line.shift,Line.remove,Line.put,flip,bit_or,bit_sq ht,bit_sq live,emp,off]
  · simp only [Line.shift,bitAt,Line.put,if_neg dest]
    simpa [flip,bit_or,bit_sq ht,dest,bitAt] using remove_bit h hi live f off s

#print axioms OK.shift
#print axioms shift_bit
end BitSearch.Fast.Site
