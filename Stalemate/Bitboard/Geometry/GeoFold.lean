import Stalemate.Constructive.Range
import Stalemate.Bitboard.Geometry.GeoDecomp
namespace BitSearch.Fast.Site.Table
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
variable {n : Nat} {α : Type}

theorem accum (f : Nat → α → Id (ForInStep α)) (p : Nat → α → α)
    (e : ∀ i z, f i z=.yield (p i z)) (z : α) (n : Nat) :
    Id.run (forIn [:n] z f) = (List.range n).foldl (fun x a => p a x) z := by
  rw [Std.Range.finite_forIn_eq_forIn_range',List.range_eq_range']
  change Id.run (forIn (List.range' 0 ((n-0+1-1)/1)) z f) = _
  simp only [Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  generalize List.range' 0 n=l
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => rw [List.forIn_cons,e,List.foldl_cons]; exact ih _

theorem invariant (P : α → Prop) (p : Nat → α → α) (xs : List Nat) (z : α)
    (base : P z) (step : ∀ i, i∈xs → ∀ r, P r → P (p i r)) :
    P (xs.foldl (fun x a => p a x) z) := by
  induction xs generalizing z with
  | nil => exact base
  | cons i xs ih =>
    exact ih _ (step i List.mem_cons_self _ base) fun j hj => step j (List.mem_cons_of_mem _ hj)

theorem encounter (P : α → Prop) (p : Nat → α → α) (xs : List Nat) (z : α)
    (hit : n ∈ xs) (step : ∀ i, i∈xs → ∀ r, (i=n ∨ P r) → P (p i r)) :
    P (xs.foldl (fun x a => p a x) z) := by
  induction xs generalizing z with
  | nil => contradiction
  | cons i xs ih =>
    rcases List.mem_cons.mp hit with eq|mem
    · exact invariant P p xs (p i z) (step i List.mem_cons_self _ (.inl eq.symm))
        fun j hj r ok => step j (List.mem_cons_of_mem _ hj) _ (.inr ok)
    · exact ih _ mem fun j hj => step j (List.mem_cons_of_mem _ hj)

def man (a b k : Nat) (go : A) :=
  let x := xdist a b
  let y := ydist a b
  let ok := match k with
    | 0 => x*y==0
    | 1 => x*y==2
    | 2 => x==y
    | 3 => x*y==0 || x==y
    | _ => max x y==1
  if ok then go.set! (k*64+a) (go[k*64+a]! ||| sq b) else go

theorem officer_eq (a b k : Nat) (go : A) : officer a b k go=.yield (man a b k go) := by
  simp only [officer,man,Id.pure_eq]
  exact (apply_ite ForInStep.yield _ _ _).symm

def pawn (a b c : Nat) (p : Pair) : Pair :=
  let i := (5+c)*64+a
  let j := 64*c+a
  ⟨if push a b c then p.fst.set! i (p.fst[i]! ||| sq b) else p.fst,
   if hit a b c then p.snd.set! j (p.snd[j]! ||| sq b) else p.snd⟩

theorem soldier_eq (a b c : Nat) (z : Pair) : soldier a b c z=.yield (pawn a b c z) := by
  simp only [soldier,pawn,Id.pure_eq,Id.bind_eq]
  split <;> split <;> rfl

def cell (a b : Nat) (z : Tables) : Tables :=
  if a==b then z else
  let r := second a b z.snd.snd
  if aligned a b then
    ⟨z.fst.set! (64*a+b) (rays a b).snd,z.snd.fst.set! (64*a+b) (rays a b).fst,r⟩
  else ⟨z.fst,z.snd.fst,r⟩

theorem cell_eq (a b : Nat) (z : Tables) : job a b z=.yield (cell a b z) := by
  rw [apart,sep,cell]
  split
  · rfl
  · generalize second a b z.snd.snd=h
    cases h
    unfold finishCell;dsimp only
    split
    · generalize rays a b=r;cases r;rfl
    · rfl

def band (a : Nat) (z : Tables) :=
  (List.range 64).foldl (fun r b => cell a b r) z

theorem band_eq (a : Nat) (z : Tables) : strip a z=.yield (band a z) := by
  have h := accum (job a) (cell a) (cell_eq a) z 64
  rw [←show Id.run (forIn [:64] z (job a))=band a z from h]
  simp only [strip,Id.run,Id.bind_eq]
  generalize forIn [:64] z (job a)=x
  cases x <;> rfl

theorem built_eq : built=(List.range 64).foldl (fun r a => band a r) seed :=
  accum strip band band_eq seed 64

#print axioms built_eq
end BitSearch.Fast.Site.Table
