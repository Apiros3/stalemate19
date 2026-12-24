import Stalemate.Constructive.Range
import Stalemate.Generation.Setup.SetupRow
/-! Pointwise description of the 16 × 64 target-price array. -/
namespace BitSearch.Fast.Load
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def promoting (g : Geo) (z k s : Nat) := Id.run do
  let mut d := 99
  for a in [56:64] do d := min d (distance g 5 s a + distance g k a z)
  return d

def price (g : Geo) (x : Int) (z k s : Nat) :=
  if z<64 then
    if x<64 then distance g k s z else promoting g z k s
  else 0

def bill (g : Geo) (x : Int) (z k s : Nat) (b : ByteArray) : Id (ForInStep ByteArray) :=
  if z<64 then
    if x<64 then .yield (b.push (distance g k s z).toUInt8)
    else .yield (b.push (promoting g z k s).toUInt8)
  else .yield (b.push 0)

theorem charges_for (g : Geo) (x : Int) (z k : Nat) (b : ByteArray) :
    charges g x z k b=forIn (m:=Id) [:64] b (bill g x z k) := by rfl

theorem charges_eq (g : Geo) (x : Int) (z k : Nat) (b : ByteArray) :
    charges g x z k b=
      (List.range' 0 64).foldl (fun a s => a.push (price g x z k s).toUInt8) b := by
  have eq : bill g x z k = fun s b => ForInStep.yield (b.push (price g x z k s).toUInt8) := by
    funext s c
    unfold bill price
    split
    · split <;> rfl
    · rfl
  rw [charges_for,Std.Range.finite_forIn_eq_forIn_range',eq,List.forIn_yield_eq_foldl]
  rfl

theorem grow (a : ByteArray) (x : UInt8) : (a.push x).size=a.size+1 := by
  cases a; simp [ByteArray.size,ByteArray.push]

theorem push_at {i : Nat} {a : ByteArray} (x : UInt8) (h : i ≤ a.size) :
    (a.push x)[i]! = if i<a.size then a[i]! else x := by
  rw [getElem!_pos (a.push x) i (by rw [grow]; omega),←BitSearch.Fast.byte_eq]
  cases a with
  | mk xs =>
    change (xs.push x)[i]'_ = if i<xs.size then xs[i]! else x
    rw [Array.getElem_push]
    by_cases low : i<xs.size
    · rw [if_pos low,dif_pos low,getElem!_pos xs i low]
    · rw [if_neg low,dif_neg low]

def Full (g : Geo) (xs : Array Int) (n : Nat) (a : ByteArray) : Prop :=
  a.size=n ∧ ∀ i, i<n → a[i]! =
    (price g xs[4+i/64]! (place xs (i/64)) (piece xs (i/64)) (i%64)).toUInt8

theorem single {g : Geo} {xs : Array Int} {i j : Nat} {b : ByteArray}
    (ok : Full g xs (64*i+j) b) (lt : j<64) :
    Full g xs (64*i+(j+1)) (b.push (price g xs[4+i]! (place xs i) (piece xs i) j).toUInt8) := by
  obtain ⟨size,prices⟩ := ok
  refine ⟨by rw [grow,size,Nat.add_assoc],?_⟩
  intro k hk
  rw [push_at _ (by omega)]
  split
  · next h => exact prices k (by omega)
  · next h => rw [show k/64=i by omega,show k%64=j by omega]

theorem one_target {g : Geo} {xs : Array Int} {i : Nat} {b : ByteArray}
    (ok : Full g xs (64*i) b) :
    Full g xs (64*(i+1)) (charges g xs[4+i]! (place xs i) (piece xs i) b) := by
  have general (j l : Nat) (a : ByteArray) (h : Full g xs (64*i+j) a) (eq : j+l=64) :
      Full g xs (64*(i+1)) ((List.range' j l).foldl
        (fun c s => c.push (price g xs[4+i]! (place xs i) (piece xs i) s).toUInt8) a) := by
    induction l generalizing j a with
    | zero =>
      rw [List.range'_zero,List.foldl_nil,show 64*(i+1)=64*i+j by omega]
      exact h
    | succ l ih =>
      rw [List.range'_succ,List.foldl_cons]
      exact ih (j+1) _ (single h (by omega)) (by omega)
  rw [charges_eq]
  exact general 0 _ b ok rfl

theorem charge_at (g : Geo) (xs : Array Int) {i j : Nat} (hi : i<16) (hj : j<64) :
    (BitSearch.setup g xs).prices[64*i+j]! =
      (price g xs[4+i]! (place xs i) (piece xs i) j).toUInt8 := by
  have general (i l : Nat) (h : Data) (ok : Full g xs (64*i) h.snd.snd.snd.fst)
      (lim : i+l=16) : Full g xs (64*16)
        ((List.range' i l).foldl (fun v j => push g xs j v) h).snd.snd.snd.fst := by
    induction l generalizing i h with
    | zero =>
      simp only [Nat.add_zero] at lim
      subst i; exact ok
    | succ l ih =>
      rw [List.range'_succ,List.foldl_cons]
      apply ih (i+1) _ _ (by omega)
      rw [(appended g xs i h).2.2.2]
      exact one_target ok
  have full := general 0 16 blank ⟨rfl,fun _ lt => by contradiction⟩ rfl
  rw [←head_eq] at full
  rw [split_eq,(summary _ _ _).2.2.2.1,full.2 _ (by omega),show (64*i+j)/64=i by omega,
    show (64*i+j)%64=j by omega]

#print axioms charge_at
end BitSearch.Fast.Load
