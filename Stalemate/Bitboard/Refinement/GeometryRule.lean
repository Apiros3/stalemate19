import Stalemate.Bitboard.Refinement.LayoutStart
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 650000

/-- What a successful call to the original filter guarantees about the
    board. There are no clocks, node counts or cache fields in this relation. -/
def Transition (r : Config) (b : Board) (c : Nat) (m : Move) (u : Board) :=
  (u=b.make m 0 ∨ (c=0 ∧ u=b.make m 1)) ∧
  (c=1 → m.cap<32 → r.tar[m.cap]! = 64)

theorem attempt_board {opt : Run} {x y : Frame} {m : Move} {ex sp : Nat}
    (hc : x.c=0 ∨ x.c=1) (ok : attempt opt x ex sp m=some y) :
    Transition opt.r x.b x.c m y.b := by
  let P := fun z : Option Frame => ∀ u, z=some u →
    u.b=x.b.make m 0 ∨ (x.c=0 ∧ u.b=x.b.make m 1)
  have e : P (attempt opt x ex sp m) := by
    rw [attempt,choose_natural opt x ex sp m none some P]
    have yes (pay : Nat) (h : pay=0 ∨ (x.c=0 ∧ pay=1))
        (c w a d : Nat) (p : Bool) (dom t : Int) :
        P (some ⟨x.b.make m pay,c,w,a,d,p,dom,t⟩)=True := by
      rcases h with rfl|⟨c0,rfl⟩
      · simp [P]
      · simp [P,c0]
    have zero := yes 0 (.inl rfl)
    have no : P none=True := by simp [P]
    rcases hc with w|b
    · have one := yes 1 (.inr ⟨w,rfl⟩)
      cases x
      simp only at one zero w
      simp only [choose,Id.run,Id.bind_eq,Id.pure_eq,zero,one,no,w,ite_self,
        beq_self_eq_true,if_true]
    · cases x
      simp only at zero b
      simp only [choose,Id.run,Id.bind_eq,Id.pure_eq,zero,no,b,ite_self,
        show (1==0)=false by decide,Bool.false_eq_true,if_false]
  refine ⟨e _ ok,?_⟩
  intro black cap
  by_cases tag : opt.r.tar[m.cap]! = 64
  · exact tag
  cases x
  simp only at black
  simp only [attempt,choose,Id.run,Id.bind_eq,Id.pure_eq,black,show (1==0)=false by decide,
    Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq,cap,bne_iff_ne,tag,
    not_false_eq_true,true_and,if_true] at ok
  rw [if_pos tag] at ok
  contradiction

/-- The same board invariant can serve all rows, including promotion
    variants. All calls have the same geometry. -/
structure GeometryRule (g : Geo) (P : Board → Nat → Prop) : Prop where
  initial : ∀ c, (c=0 ∨ c=1) → P init c
  layout : ∀ b c, (c=0 ∨ c=1) → P b c →
    ∀ r : Config, r.g=g → (∀ i, i<16 → r.tar[i]! ≠ 64 → b.pos i<64) → Layout r b c
  preserve : ∀ b c, (c=0 ∨ c=1) → P b c → ∀ m, Issued g b c m → ∀ pay : Nat,
    (pay=0 ∨ (c=0 ∧ pay=1)) →
    P (b.make m pay) (1-c) ∧
      (∀ i, i<16 → b.pos i<64 → (c=1 → m.cap≠i) → (b.make m pay).pos i<64)

theorem row_preserved {g : Geo} {P : Board → Nat → Prop} (law : GeometryRule g P)
    (r : Config) (geo : r.g=g) : Preservation r := by
  refine ⟨P,law.initial,?_⟩
  intro memo limit x color parent px m hm ex sp y ok
  obtain ⟨made,targets⟩ := attempt_board color ok
  have turn := (turn_next ok).1
  have live (i : Nat) (hi : i<16) (tag : r.tar[i]! ≠ 64) (black : x.c=1) : m.cap≠i := by
    intro e
    subst i
    exact tag (targets black (by omega))
  obtain ⟨pay,allowed,board⟩ : ∃ pay : Nat, (pay=0 ∨ x.c=0 ∧ pay=1) ∧ y.b=x.b.make m pay := by
    rcases made with h|⟨w,h⟩
    · exact ⟨0,.inl rfl,h⟩
    · exact ⟨1,.inr ⟨w,rfl⟩,h⟩
  rw [geo] at hm
  obtain ⟨child,stable⟩ := law.preserve x.b _ color px m hm pay allowed
  rw [board,turn]
  exact ⟨law.layout _ _ (by omega) child r geo (fun i hi tag =>
    stable i hi (parent.white.alive i hi tag) (live i hi tag)),child⟩

theorem setup_fields {g : Geo} {P : Board → Nat → Prop} (law : GeometryRule g P)
    {n : Nat} (b : Chess.Verification.Batch n) (encode : Row → Row) :
    Fields b (fun x => setup g (encode x)) := by
  intro x _ y _
  have geo := (Load.summary g (encode y) (Load.head g (encode y))).2.2.2.2.1
  rw [←Load.split_eq] at geo
  have stable := row_preserved law _ geo
  exact ⟨rowMask_setup _ _,runs stable _ _,fun _ => runs stable _ _⟩

#print axioms setup_fields

/-- The common geometry condition suffices for Fast.go on every variant.
    Model representation and coverage are the preceding independent criteria. -/
theorem minimum_setup {g : Geo} {P : Board → Nat → Prop} (law : GeometryRule g P)
    (odd : Chess.Verification.Batch 17) (even : Chess.Verification.Batch 18)
    (encodeA encodeB : Row → Row)
    (ga : Chess.Post.Configured odd) (gb : Chess.Post.Configured even)
    (ra : Representation odd (fun x => setup g (encodeA x)))
    (rb : Representation even (fun x => setup g (encodeB x)))
    (ca : fastCheck odd (fun x => setup g (encodeA x)) = true)
    (cb : fastCheck even (fun x => setup g (encodeB x)) = true) :
    Chess.LeastStalemate 19 :=
  fast_minimum odd even _ _ ga gb ra rb (setup_fields law _ _) (setup_fields law _ _) ca cb

#print axioms minimum_setup
end BitSearch.Fast
