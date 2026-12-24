import Stalemate.Bitboard.Engine.StreamingSearch
namespace BitSearch.Fast
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem byte_eq (b : ByteArray) (s : Nat) : b.get! s = b[s]! := by
  cases b with
  | mk data =>
    rw [ByteArray.get!]
    by_cases h : s < data.size
    · rw [getElem!_pos data s h,getElem!_pos (ByteArray.mk data) s (show s< (ByteArray.mk data).size from h)]
      rfl
    · rw [getElem!_neg data s h,getElem!_neg (ByteArray.mk data) s (show ¬s< (ByteArray.mk data).size from h)]

def walk {α : Type} (stepper : Nat → α → α) (fuel : Nat) (bits : U) (init : α) : α :=
  (foldBits (m:=Id) (fun i v => pure (.yield (stepper i v))) fuel bits init).run

theorem walk_succ {α : Type} (f : Nat → α → α) (n : Nat) (x : U) (init : α) :
    walk f (n+1) x init = if x==0 then init else
      walk f n (eraseLow x) (f (lsb x) init) := by
  unfold walk
  rw [foldBits]
  split <;> rfl

theorem walk_zero {α : Type} (f : Nat → α → α) (x : U) (init : α) :
    walk f 0 x init=init := by rfl

abbrev Hit := MProd (Option Bool) PUnit
def emptyHit : Hit := ⟨none,PUnit.unit⟩

def testSq (r : Config) (b : Board) (q sp : Nat) (p : Bool) (i : Nat) :=
  let s := b.pos i
  let k := b.kind i
  distance r.g k s q ≤ sp || (k == 5 && (sp ≥ 7-rank s ||
    (q+8==s && b.ep==q) || (sp != 0 && rank s==1 && q==s+8))) ||
    (p && i==(if r.cm==1 then 7 else 0))

def can (r : Config) (b : Board) (q sp : Nat) (p : Bool) (i : Nat) (_ : Hit) :
    Id (ForInStep Hit) :=
  if b.pos i==64 then .yield emptyHit else
  if testSq r b q sp p i then .done ⟨some true,PUnit.unit⟩ else .yield emptyHit

def compute (r : Config) (b : Board) (q sp : Nat) (p : Bool) (fuel : Nat) (x : U) :=
  match (foldBits (can r b q sp p) fuel x emptyHit).fst with
  | none => false
  | some a => a

def resultFlag (ans : Bool) : Hit :=
  if ans then ⟨some true,PUnit.unit⟩ else emptyHit

theorem reachable_loop (r : Config) (b : Board) (q sp : Nat) (p : Bool) (fuel : Nat) (x : U) :
    foldBits (can r b q sp p) fuel x emptyHit = resultFlag (reachSome r b q sp p fuel x) := by
  induction fuel generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [foldBits,reachSome]
    by_cases z : (x==0) = true
    · rw [if_pos z,if_pos z]; rfl
    rw [if_neg z,if_neg z]
    simp only [byte_eq]
    change _ = resultFlag (if b.pos (lsb x) != 64 && testSq r b q sp p (lsb x) then true
      else reachSome r b q sp p n (eraseLow x))
    by_cases a : (b.pos (lsb x) == 64) = true
    · rw [show can r b q sp p (lsb x) emptyHit = .yield emptyHit from if_pos a]
      rw [if_neg (by simp [beq_iff_eq.mp a])]
      exact ih (eraseLow x)
    by_cases good : testSq r b q sp p (lsb x) = true
    · rw [show can r b q sp p (lsb x) emptyHit = .done ⟨some true,PUnit.unit⟩ from by
          unfold can; rw [if_neg a,if_pos good]]
      rw [if_pos (by simpa [good,bne] using a)]
      rfl
    rw [show can r b q sp p (lsb x) emptyHit = .yield emptyHit from by
        unfold can; rw [if_neg a,if_neg good]]
    rw [if_neg (by simp [good])]
    exact ih (eraseLow x)

theorem reach64 (r : Config) (b : Board) (q sp : Nat) (p : Bool) :
    reachSome r b q sp p 64 r.missing = reachable r b q sp p := by
  have e : reachable r b q sp p = compute r b q sp p 64 r.missing := by
    simp only [compute,reachable,can,Id.run,pure_bind,bind_pure,emptyHit,testSq]
    rfl
  rw [e,compute,reachable_loop]
  cases reachSome r b q sp p 64 r.missing <;> rfl

#print axioms reach64

end BitSearch.Fast
