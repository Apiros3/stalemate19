import Stalemate.Bitboard.Geometry.GeoFold
namespace BitSearch.Fast.Site.Table
set_option maxHeartbeats 600000
variable {i t a b c α j u : Nat} {z : A} {law : Prop} {r : Pair}

structure Holds (i t : Nat) (law : Prop) (z : A) : Prop where
  idx : i<z.size
  test : bit z[i]! t=true → law

theorem read (hi : i<z.size) (j : Nat) (x : U) :
    (z.set! j x)[i]! = if j=i then x else z[i]! := by
  rw [getElem!_pos (z.set! j x) i (by simpa [Array.set!] using hi),getElem!_pos z i hi]
  exact Array.getElem_setIfInBounds (xs:=z) (i:=j) (a:=x) hi

theorem Holds.widen (h : Holds i t law z) (hu : u<64) (j : Nat) (flag : Bool)
    (give : j=i → u=t → flag=true → law) :
    Holds i t law (if flag then z.set! j (z[j]! ||| sq u) else z) := by
  split
  · next enabled =>
    refine ⟨by simpa [Array.set!] using h.idx,?_⟩
    rw [read h.idx]
    split
    · next eq =>
      subst j
      rw [bit_or,bit_sq hu,Bool.or_eq_true,decide_eq_true_eq]
      exact fun h' => h'.elim h.test fun ok => give rfl ok enabled
    · exact h.test
  · exact h

theorem Holds.initial (hi : i<j) :
    Holds i t law (Array.replicate j 0) := by
  refine ⟨by simpa using hi,?_⟩
  rw [getElem!_pos _ _ (by simpa using hi),Array.getElem_replicate,bit_z]
  intro; contradiction

structure Track (a t c : Nat) (v : Pair) : Prop where
  goes : Holds ((5+c)*64+a) t (push a t c=true) v.fst
  takes : Holds (64*c+a) t (hit a t c=true) v.snd

theorem Track.manStep (h : Track a t c r) (hα : α<64) (hu : u<64) (k : Nat) (hk : k<5) :
    Track a t c ⟨man α u k r.fst,r.snd⟩ := by
  refine ⟨?_,h.takes⟩
  unfold man;dsimp only
  apply h.goes.widen hu
  intro eq;omega

theorem Track.pawnStep (h : Track a t c r) (ha : a<64) (hα : α<64) (hu : u<64) (k : Nat) :
    Track a t c (pawn α u k r) := by
  constructor
  · apply h.goes.widen hu ( (5+k)*64+α) (push α u k)
    intro eq dest flag
    have x : k=c := by omega
    have y : α=a := by omega
    rwa [x,y,dest] at flag
  · apply h.takes.widen hu (64*k+α) (hit α u k)
    intro eq dest flag
    have x : k=c := by omega
    have y : α=a := by omega
    rwa [x,y,dest] at flag

theorem Track.secondStep (h : Track a t c r) (ha : a<64) (hα : α<64) (hu : u<64) :
    Track a t c (second α u r) := by
  unfold second
  rw [accum _ _ (soldier_eq α u),accum _ _ (officer_eq α u)]
  refine invariant (Track a t c) (pawn α u) _ _ ?_ (fun k _ _ ok => ok.pawnStep ha hα hu k)
  exact invariant (fun z => Track a t c ⟨z,r.snd⟩) (man α u) _ r.fst h
    (fun k hk _ ok => ok.manStep hα hu k (List.mem_range.mp hk))

theorem Track.cellStep {v : Tables} (h : Track a t c v.snd.snd) (ha : a<64) (hα : α<64) (hu : u<64) :
    Track a t c (cell α u v).snd.snd := by
  unfold cell
  split
  · exact h
  · dsimp only
    split <;> exact h.secondStep ha hα hu

theorem tracked (ha : a<64) (hc : c=0 ∨ c=1) (t : Nat) : Track a t c built.snd.snd := by
  have init : Track a t c seed.snd.snd :=
    ⟨Holds.initial (j:=448) (by omega),Holds.initial (j:=128) (by omega)⟩
  rw [built_eq]
  apply invariant (fun z : Tables => Track a t c z.snd.snd) band _ seed init
  intro x hx z ok
  apply invariant (fun z : Tables => Track a t c z.snd.snd) (cell x) _ _ ok
  intro y hy v hv
  exact Track.cellStep hv ha (List.mem_range.mp hx) (List.mem_range.mp hy)

#print axioms tracked
end BitSearch.Fast.Site.Table
