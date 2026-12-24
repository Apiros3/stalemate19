import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Endpoint.EndpointPawn

/-! Geometric relaxation for partially placed friendly men.
    The screen is the open king-to-man ray plus one step beyond the
    possible pinned man. Only locations of already placed friends matter. -/
namespace Chess.Endpoint
open Kind

def Partial (p : Pos) (occ : Sq → Prop) := ∀ x, occ x → Friendly p x

def Near (s t : Sq) : Prop :=
  (s.1 ≤ t.1+1 ∧ t.1 ≤ s.1+1) ∧ (s.2 ≤ t.2+1 ∧ t.2 ≤ s.2+1)

def Screen (occ : Sq → Prop) (k s : Sq) : Prop :=
  (∀ v ∈ squares, between s k v = true → ¬occ v) ∧
  ∃ u ∈ squares, Near s u ∧ between u k s = true ∧ ¬occ u

private def toward (s a : Nat) := if s<a then s+1 else if a<s then s-1 else s

private theorem toward_step (s a : Nat) :
    (s≤toward s a + 1 ∧ toward s a ≤ s+1) ∧
    (s<a → toward s a = s+1) ∧
    (a<s → toward s a + 1 = s) ∧
    (s=a → toward s a = s) ∧
    (s<8 → a<8 → toward s a <8) := by
  unfold toward
  split
  · arith
  · split <;> arith

private theorem nearer {s a k : Sq} (seg : between a k s = true)
    (hs : s ∈ squares) (ha : a ∈ squares) :
    ∃ u ∈ squares, Near s u ∧ between u k s = true ∧
      (u=a ∨ (between a k u = true ∧ u ≠ s)) := by
  let u := (toward s.1 a.1,toward s.2 a.2)
  obtain ⟨hx,hy⟩ := (mem_squares _).mp hs
  obtain ⟨ax,ay⟩ := (mem_squares _).mp ha
  obtain ⟨xn,xl,xr,xe,xv⟩ := toward_step s.1 a.1
  obtain ⟨yn,yl,yr,ye,yv⟩ := toward_step s.2 a.2
  refine ⟨u,(mem_squares _).mpr ⟨xv hx ax,yv hy ay⟩,⟨xn,yn⟩,?_,?_⟩
  · simp only [between,mid,decide_eq_true_eq,u] at seg ⊢
    rcases seg with g|g|g|g
    · left; arith
    · right; left; arith
    · right; right; left; arith
    · right; right; right; arith
  · by_cases eq : u=a
    · exact .inl eq
    right
    have diff : ¬(u.1=a.1 ∧ u.2=a.2) := fun h => eq (Prod.ext h.1 h.2)
    constructor
    · simp only [between,mid,decide_eq_true_eq,u] at seg diff ⊢
      rcases seg with g|g|g|g
      · left; arith
      · right; left; arith
      · right; right; left; arith
      · right; right; right; arith
    · intro same
      have x := congrArg Prod.fst same
      have y := congrArg Prod.snd same
      simp only [between,mid,decide_eq_true_eq,u] at seg x y
      rcases seg with g|g|g|g <;> arith

private theorem inside_screen {s a k v : Sq} (seg : between a k s = true)
    (line : between s k v = true) : between a k v = true ∧ v ≠ s := by
  have ne : v ≠ s := by
    intro eq
    subst v
    simp only [between,mid,decide_eq_true_eq] at line
    arith
  refine ⟨?_,ne⟩
  simp only [between,mid,decide_eq_true_eq] at seg line ⊢
  rcases seg with g|g|g|g
  · left; rcases line with h|h|h|h <;> arith
  · right; left; rcases line with h|h|h|h <;> arith
  · right; right; left; rcases line with h|h|h|h <;> arith
  · right; right; right; rcases line with h|h|h|h <;> arith

theorem Terminal.screen {p : Pos} (h : Terminal p) {occ : Sq → Prop} (part : Partial p occ)
    {s a : Sq} (hs : s ∈ squares) (pin : AbsolutePin p s a) :
    Screen occ (p.royal white) s := by
  rw [←h.whiteTurn]
  have free : ∀ u ∈ squares, between a (p.royal p.turn) u = true → u ≠ s → ¬occ u := by
    intro u hu line ne occupied
    obtain ⟨k,atU⟩ := part _ occupied
    rw [pin.2.2.2 u hu line ne] at atU
    contradiction
  constructor
  · intro v hv line
    obtain ⟨inter,ne⟩ := inside_screen pin.2.2.1 line
    exact free v hv inter ne
  · obtain ⟨u,hu,adj,line,rel⟩ := nearer pin.2.2.1 hs pin.1
    refine ⟨u,hu,adj,line,?_⟩
    rcases rel with rfl|⟨seg,ne⟩
    · intro occupied
      obtain ⟨_,atU⟩ := part _ occupied
      obtain ⟨d,z,man,enemy,_⟩ := pin.2.1
      rw [atU] at man
      exact enemy ((Prod.mk.inj (Option.some.inj man)).1.symm.trans h.whiteTurn.symm)
    · exact free u hu seg ne

/-- The abstract pin test is monotone under deletion of already placed men. -/
theorem Screen.subset {P Q : Sq → Prop} {k s : Sq} (h : Screen P k s)
    (sub : ∀ v, Q v → P v) : Screen Q k s := by
  obtain ⟨f,u,mem,near,line,out⟩ := h
  exact ⟨fun v hv seg occ => f v hv seg (sub v occ),u,mem,near,line,fun occ => out (sub u occ)⟩

#print axioms Terminal.screen
end Chess.Endpoint
