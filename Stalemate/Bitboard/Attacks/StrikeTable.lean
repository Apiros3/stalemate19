import Stalemate.Bitboard.Attacks.StrikeRows
namespace BitSearch.Fast.Site.Table.Look
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {a t x y i : Nat}
def Good (v : Tables) := ready v.snd.snd
def get (i a t : Nat) (v : Tables) := readBit v.snd.snd i a t
def offer (a t i : Nat) := decide (a≠t) && legal a t i

theorem cell_bit (v : Tables) (h : Good v) (hi : i<9) (ha : a<64) (t : Nat)
    (hx : x<64) (hy : y<64) :
    Good (cell x y v) ∧ get i a t (cell x y v) =
      (get i a t v || (decide (y=t) && (decide (x=a) && offer a t i))) := by
  unfold cell
  split
  · next same =>
    have eq := beq_iff_eq.mp same
    by_cases dest : y=t
    · by_cases src : x=a
      · simp [offer,src,dest,show a=t by omega,h]
      · simp [src,h]
    · simp [dest,h]
  · next diff =>
    have w := second_bit _ h hi ha t hx hy
    have goal : ready (second x y v.snd.snd) ∧ readBit (second x y v.snd.snd) i a t =
        (readBit v.snd.snd i a t || (decide (y=t) && (decide (x=a) && offer a t i))) := by
      refine ⟨w.1,?_⟩;rw [w.2]
      by_cases dest : y=t
      · by_cases src : x=a
        · have ne : a≠t := by intro eq;apply diff;exact beq_iff_eq.mpr (by omega)
          simp [offer,src,dest,ne,w.1]
        · simp [src,w.1]
      · simp [dest,w.1]
    dsimp only
    split <;> exact goal

theorem band_bit (v : Tables) (h : Good v) (hi : i<9) (ha : a<64) (ht : t<64)
    (hx : x<64) :
    Good (band x v) ∧ get i a t (band x v) =
      (get i a t v || (decide (x=a) && offer a t i)) := by
  have e := collect Good (get i a t) (cell x) (List.range 64) t (decide (x=a) && offer a t i)
    (fun y hy z hz => cell_bit z hz hi ha t hx (List.mem_range.mp hy)) v h
  rw [decide_eq_true (List.mem_range.mpr ht),Bool.true_and] at e
  exact e

theorem base (hi : i<9) (ha : a<64) (t : Nat) : get i a t seed = false := by
  unfold get readBit seed
  dsimp only
  split
  · rw [getElem!_pos _ _ (by rw [Array.size_replicate];omega),Array.getElem_replicate,bit_z]
  · rw [getElem!_pos _ _ (by rw [Array.size_replicate];omega),Array.getElem_replicate,bit_z]

theorem everything (hi : i<9) (ha : a<64) (ht : t<64) : get i a t built = offer a t i := by
  rw [built_eq]
  have h : Good seed := by simp [Good,ready,seed]
  have e := (collect Good (get i a t) band (List.range 64) a (offer a t i)
    (fun x hx z hz => band_bit z hz hi ha ht (List.mem_range.mp hx)) seed h).2
  rw [decide_eq_true (List.mem_range.mpr ha),Bool.true_and,base hi ha,Bool.false_or] at e
  exact e

theorem moves (hi : i<7) (ha : a<64) (ht : t<64) :
    bit geometry.go[i*64+a]! t=offer a t i := by
  have h := everything (show i<9 by omega) ha ht
  rw [get,readBit,if_pos hi] at h
  rw [link,(finish_projection built).2.1];exact h

theorem takes (hi : i<2) (ha : a<64) (ht : t<64) :
    bit geometry.take[i*64+a]! t=offer a t (7+i) := by
  have h := everything (show 7+i<9 by omega) ha ht
  rw [get,readBit,if_neg (by omega : ¬7+i<7),Nat.add_sub_cancel_left] at h
  rw [link,(finish_projection built).2.2];exact h

def Blank (a t : Nat) (v : Tables) := 64*a+t<v.fst.size → v.fst[64*a+t]! = 0

theorem blank (ha : a<64) (ht : t<64) (skip : ¬(a≠t ∧ aligned a t=true)) :
    geometry.between[a*64+t]! = 0 := by
  rw [link,(finish_projection built).1,Nat.mul_comm a]
  suffices Blank a t built from this (by rw [size];omega)
  rw [built_eq]
  apply invariant (Blank a t) band _ seed
  · intro h
    rw [getElem!_pos seed.fst (64*a+t) h]
    simp [seed]
  intro x _ z hz
  apply invariant (Blank a t) (cell x) _ _ hz
  intro y hy v hv
  intro idx;rw [fixed_size] at idx
  have keep := hv idx
  unfold cell
  split
  · exact keep
  · next ne =>
    dsimp only
    split
    · next yes =>
      have different : 64*x+y≠64*a+t := by
        intro eq
        have bound := List.mem_range.mp hy
        have ex : x=a := by omega
        have ey : y=t := by omega
        exact skip ⟨by simpa [ex,ey] using ne,by simpa [ex,ey] using yes⟩
      rw [read idx,if_neg different,keep]
    · exact keep

#print axioms moves
#print axioms takes
#print axioms blank
end BitSearch.Fast.Site.Table.Look
