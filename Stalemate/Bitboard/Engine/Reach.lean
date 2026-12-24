import Stalemate.Bitboard.Engine.BitBasics
import Stalemate.Bitboard.Cache.MaskLimit

namespace BitSearch.Fast

theorem reachMore (r : Config) (b : Board) (q sp : Nat) (p : Bool)
    (fuel more : Nat) (x : U) (h : clear fuel x = 0) :
    reachSome r b q sp p fuel x = reachSome r b q sp p (more+fuel) x := by
  induction fuel generalizing x with
  | zero =>
    rw [clear] at h
    subst x
    cases more <;> rfl
  | succ n ih =>
    rw [clear] at h
    rw [reachSome]
    conv => rhs; rw [Nat.add_succ,reachSome]
    simp only [ih (eraseLow x) h]

theorem reach16 (r : Config) (b : Board) (q sp : Nat) (p : Bool)
    (h : r.missing.toNat < 65536) :
    reachSome r b q sp p 16 r.missing = reachable r b q sp p :=
  (reachMore r b q sp p 16 48 r.missing (clear16 h)).trans (reach64 r b q sp p)

def masks (r : Config) (b : Board) (sp : Nat) (p : Bool) (req : U) : U := Id.run do
  let mut must : U := 0
  for q in Mask.mk req do
    if !reachable r b q sp p then must := must ||| sq q
  return must

def stepMask (r : Config) (b : Board) (sp : Nat) (p : Bool) (q : Nat) (w : U) :=
  if reachable r b q sp p then w else w ||| sq q

theorem must_eq (r : Config) (b : Board) (sp : Nat) (p : Bool)
    (h : r.missing.toNat < 65536) (req : U) :
    mustMove r b sp p 64 req 0 = masks r b sp p req := by
  have loop (n : Nat) (x w : U) :
      mustMove r b sp p n x w = walk (stepMask r b sp p) n x w := by
    induction n generalizing x w with
    | zero => rfl
    | succ m ih =>
      rw [mustMove,walk_succ]
      simp only [stepMask,reach16 r b _ sp p h,ih]
  rw [loop]
  have one (q : Nat) (v : U) :
      (pure (.yield (stepMask r b sp p q v)) : Id (ForInStep U)) =
      (if !reachable r b q sp p then pure (.yield (v ||| sq q)) else pure (.yield v)) := by
    unfold stepMask
    cases reachable r b q sp p <;> rfl
  simp only [walk,masks,Id.run,pure_bind,bind_pure,one]
  rfl

#print axioms must_eq
end BitSearch.Fast
