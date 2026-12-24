import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Geometry.GeoRule
namespace BitSearch.Fast.Site.Table.Look
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
variable {a t x y i j k u : Nat} {v : Pair} {z : A}

def manTest (x y k : Nat) :=
  let f := xdist x y
  let r := ydist x y
  match k with
  | 0 => f*r==0
  | 1 => f*r==2
  | 2 => f==r
  | 3 => f*r==0 || f==r
  | _ => max f r==1

def legal (x y k : Nat) :=
  if k<5 then manTest x y k
  else if k<7 then push x y (k-5) else hit x y (k-7)

def readBit (v : Pair) (i a t : Nat) :=
  if i<7 then bit v.fst[i*64+a]! t else bit v.snd[(i-7)*64+a]! t

def ready (v : Pair) := v.fst.size=448 ∧ v.snd.size=128

def adjust (z : A) (j x y : Nat) (ok : Bool) :=
  if ok then z.set! (j*64+x) (z[j*64+x]! ||| sq y) else z
def write (v : Pair) (j x y : Nat) (ok : Bool) : Pair :=
  if j<7 then ⟨adjust v.fst j x y ok,v.snd⟩
  else ⟨v.fst,adjust v.snd (j-7) x y ok⟩

theorem preserve (h : ready v) (j x y : Nat) (ok : Bool) : ready (write v j x y ok) := by
  unfold ready at *
  unfold write
  split <;> cases ok <;> simp [adjust,Array.set!,h.1,h.2]

theorem adjust_bit (a t i j : Nat) (ok : Bool) (ha : a<64) (hx : x<64) (hy : y<64)
    (idx : i*64+a<z.size) :
    bit (adjust z j x y ok)[i*64+a]! t =
      (bit z[i*64+a]! t || (decide (j=i ∧ x=a ∧ y=t) && ok)) := by
  unfold adjust
  split
  · next on =>
    rw [read idx]
    split
    · next eq =>
      have ji : j=i := by arith
      have xa : x=a := by arith
      simp [ji,xa,bit_or,bit_sq hy,on]
    · next ne =>
      have neg : ¬(j=i ∧ x=a ∧ y=t) := by arith
      simp [neg]
  · next off => simp [off]

theorem write_bit (h : ready v) (i j : Nat) (hi : i<9) (ha : a<64)
    (hx : x<64) (hy : y<64) (ok : Bool) (t : Nat) :
    readBit (write v j x y ok) i a t =
      (readBit v i a t || (decide (j=i ∧ x=a ∧ y=t) && ok)) := by
  unfold readBit write
  by_cases fi : i<7
  · by_cases fj : j<7
    · simp only [if_pos fi,if_pos fj]
      exact adjust_bit _ _ _ _ _ ha hx hy (by rw [h.1];arith)
    · simp [fi,fj,show j≠i by arith]
  · by_cases fj : j<7
    · simp [fi,fj,show j≠i by arith]
    · simp only [if_neg fi,if_neg fj]
      rw [adjust_bit _ _ _ _ _ ha hx hy (by rw [h.2];arith)];simp only [show (j-7=i-7)=(j=i) by apply propext;arith]

theorem man_write (v : Pair) (x y j : Nat) (hj : j<5) :
    (⟨man x y j v.fst,v.snd⟩:Pair)=write v j x y (legal x y j) := by
  rw [write,if_pos (by arith : j<7),legal,if_pos hj];rfl

theorem pawn_write (v : Pair) (x y j : Nat) (hj : j<2) :
    pawn x y j v=write (write v (5+j) x y (legal x y (5+j))) (7+j) x y (legal x y (7+j)) := by
  rcases (show j=0 ∨ j=1 by arith) with rfl|rfl <;> rfl

theorem second_writes (v : Pair) (x y : Nat) :
    second x y v=([0,1,2,3,4,5,7,6,8]:List Nat).foldl
      (fun w j => write w j x y (legal x y j)) v := by
  unfold second
  rw [accum _ _ (soldier_eq x y),accum _ _ (officer_eq x y)]
  rw [show List.range 5=[0,1,2,3,4] from rfl,show List.range 2=[0,1] from rfl]
  simp only [List.foldl_cons,List.foldl_nil,pawn_write _ _ _ 1 (by decide),pawn_write _ _ _ 0 (by decide)]
  rfl

theorem collect {α : Type} (P : α → Prop) (R : α → Bool)
    (f : Nat → α → α) (I : List Nat) (k : Nat) (b : Bool)
    (rule : ∀ j∈I, ∀ v, P v → P (f j v) ∧ R (f j v) = (R v || (decide (j=k) && b)))
    (v : α) (pv : P v) :
    P (I.foldl (fun w j => f j w) v) ∧
      R (I.foldl (fun w j => f j w) v) = (R v || (decide (k∈I) && b)) := by
  induction I generalizing v with
  | nil => simp [pv]
  | cons j I ih =>
    obtain ⟨ok,eq⟩ := rule _ List.mem_cons_self _ pv
    obtain ⟨p,q⟩ := ih (fun _ h => rule _ (List.mem_cons_of_mem _ h)) (f j v) ok
    refine ⟨p,?_⟩
    rw [List.foldl_cons,q,eq];simp only [List.mem_cons,eq_comm (a:=k) (b:=j)]
    cases b <;> simp [Bool.or_assoc]

theorem second_bit (v : Pair) (h : ready v) (hi : i<9) (ha : a<64) (t : Nat)
    (hx : x<64) (hy : y<64) :
    ready (second x y v) ∧ readBit (second x y v) i a t =
      (readBit v i a t || (decide (x=a ∧ y=t) && legal a t i)) := by
  rw [second_writes]
  have hit : i∈([0,1,2,3,4,5,7,6,8]:List Nat) := by simp;arith
  have e := collect ready (fun w => readBit w i a t)
    (fun j w => write w j x y (legal x y j)) i
    (decide (x=a ∧ y=t) && legal a t i)
    (I:=[0,1,2,3,4,5,7,6,8])
  rw [←show (decide (i∈([0,1,2,3,4,5,7,6,8]:List Nat)) &&
             (decide (x=a ∧ y=t) && legal a t i)) = (decide (x=a ∧ y=t) && legal a t i)
           by simp [hit]]
  refine e ?_ v h
  intro j _ w hw
  refine ⟨preserve hw _ _ _ _,?_⟩
  rw [write_bit hw _ _ hi ha hx hy]
  by_cases cond : j=i ∧ x=a ∧ y=t
  · obtain ⟨rfl,rfl,rfl⟩ := cond;simp
  · by_cases eq : j=i
    · have neq : ¬(x=a ∧ y=t) := fun z => cond ⟨eq,z⟩
      simp [cond,neq]
    · simp [eq]

#print axioms second_bit
end BitSearch.Fast.Site.Table.Look
