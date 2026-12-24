import Stalemate.Bitboard.Geometry.GeoRule
namespace BitSearch.Fast.Site
open BitSearch.Correct
def view (b : Board) (k : Nat) :=
  match k with
  | 0 => b.ro
  | 1 => b.kn
  | 2 => b.bi
  | 3 => b.qu
  | 4 => b.ki
  | _ => b.pa

def tag (b : Board) (k i : Nat) := decide (i<32 ∧ b.kind i=k)

structure Rich (b : Board) (c : Nat) : Prop extends Whole b c where
  smallKind : ∀ i, i<32 → b.kind i<6
  rook : ∀ d j, (d=0 ∨ d=1) → (j=0 ∨ j=1) → b.kind (rookId d j)=0
  layer : ∀ k, k<6 → ∀ s, s<64 → bit (view b k) s=tag b k (b.who s)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
private theorem init_kind :
   ∀ i ∈ List.range 32, init.kind i<6 := by
  rw [literal_eq];decide +kernel
private theorem init_layers :
   ∀ k ∈ List.range 6, ∀ s ∈ List.range 64, bit (view init k) s=tag init k (init.who s) := by
  rw [literal_eq];decide +kernel

theorem initial_all (c : Nat) : Rich init c := by
  refine ⟨initial c, fun i hi => init_kind i (List.mem_range.mpr hi),?_,
    fun k hk s hs => init_layers k (List.mem_range.mpr hk) s (List.mem_range.mpr hs)⟩
  intro d j hd hj
  rw [literal_eq]
  rcases hd with rfl|rfl <;> rcases hj with rfl|rfl <;> decide +kernel

theorem toggle_kind (u : Board) (i k : Nat) (x : U) (hi : i<6) (hk : k<6) :
    view (u.toggle i x) k = if i=k then view u k ^^^ x else view u k := by
  rcases i with _|_|_|_|_|_|i
  all_goals first | omega | (rcases k with _|_|_|_|_|_|j <;> first | rfl | omega)

theorem view_base (b : Board) (k : Nat) (x : ByteArray) (w bl : U) (f ep : Nat) :
    view {b with idx := x, w := w, b := bl, flags := f, ep := ep} k=view b k := by
  unfold view; split <;> rfl

#print axioms initial_all
#print axioms toggle_kind
end BitSearch.Fast.Site
