import Stalemate.Bitboard.Geometry.GeoTrack
namespace BitSearch.Fast.Site.Table
set_option maxHeartbeats 550000
variable {a t x y : Nat} {z : Tables}

theorem fixed_size (a t : Nat) (z : Tables) : (cell a t z).fst.size=z.fst.size := by
  unfold cell
  split
  · rfl
  · dsimp only; split <;> simp [Array.set!]

theorem size : built.fst.size=4096 := by
  rw [built_eq]
  apply invariant (fun z : Tables => z.fst.size=4096) band _ seed (by simp [seed])
  intro x _ z ok
  apply invariant (fun z : Tables => z.fst.size=4096) (cell x) _ z ok
  exact fun _ _ v hv => (fixed_size _ _ v).trans hv

def Written (a t : Nat) (z : Tables) :=
  64*a+t<z.fst.size → z.fst[64*a+t]! = (rays a t).snd

theorem hit_ray (ne : a≠t) (al : aligned a t=true) (z : Tables) :
    Written a t (cell a t z) := by
  intro idx; rw [fixed_size] at idx
  rw [cell,if_neg (by simpa using ne : ¬(a==t)=true)]
  dsimp only;rw [if_pos al];dsimp only;rw [read idx,if_pos rfl]

theorem preserve_ray (ht : t<64) (hy : y<64) (ne : x≠a ∨ y≠t) (h : Written a t z) :
    Written a t (cell x y z) := by
  intro idx;rw [fixed_size] at idx
  have keep := h idx
  unfold cell
  split
  · exact keep
  · dsimp only
    split
    · dsimp only;rw [read idx,if_neg (by omega : 64*x+y≠64*a+t),keep]
    · exact keep

theorem written (ha : a<64) (ht : t<64) (ne : a≠t) (al : aligned a t=true) :
    built.fst[64*a+t]! = (rays a t).snd := by
  have idx : 64*a+t<built.fst.size := by rw [size];omega
  suffices Written a t built from this idx
  rw [built_eq]
  apply encounter (Written a t) band _ _ (List.mem_range.mpr ha)
  intro x _ v step
  by_cases eq : x=a
  · subst x
    apply encounter (Written a t) (cell a) _ _ (List.mem_range.mpr ht)
    intro y hy w change
    by_cases same : y=t
    · subst y;exact hit_ray ne al w
    · exact preserve_ray ht (List.mem_range.mp hy) (.inr same) (change.resolve_left same)
  · apply invariant (Written a t) (cell x) _ _ (step.resolve_left eq)
    intro y hy w hw
    exact preserve_ray ht (List.mem_range.mp hy) (.inl eq) hw

theorem finish_projection (v : Tables) :
    (finish v).between=v.fst ∧ (finish v).go=v.snd.snd.fst ∧ (finish v).take=v.snd.snd.snd := by
  rcases v with ⟨_,_,_,_⟩
  exact ⟨rfl,rfl,rfl⟩

theorem between (ha : a<64) (ht : t<64) (ne : a≠t) (al : aligned a t=true) :
    geometry.between[a*64+t]! = (rays a t).snd := by
  rw [link,(finish_projection built).1,Nat.mul_comm a]
  exact written ha ht ne al

theorem possible {c : Nat} (ha : a<64) (hc : c=0 ∨ c=1)
    (p : bit geometry.go[(5+c)*64+a]! t=true ∨ bit geometry.take[c*64+a]! t=true) :
    push a t c=true ∨ hit a t c=true := by
  rw [link,(finish_projection built).2.1,(finish_projection built).2.2,Nat.mul_comm c] at p
  have h := tracked ha hc t
  exact p.imp h.goes.test h.takes.test

#print axioms between
#print axioms possible
end BitSearch.Fast.Site.Table
