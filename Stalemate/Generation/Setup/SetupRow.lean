import Stalemate.Constructive.Range
import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Refinement.MaskDescribe
/-! Direct projection of the setup loop for its 16 target slots. -/
namespace BitSearch.Fast
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Load

abbrev Data := MProd U (MProd (Array Nat) (MProd U (MProd ByteArray (Array Nat))))
abbrev tar (v : Data) := v.snd.snd.snd.snd
abbrev miss (v : Data) := v.snd.snd.fst

def head (g : Geo) (xs : Array Int) : Data := Id.run do
  let mut tar := #[]
  let mut kind := #[]
  let mut miss : U := 0
  let mut home : U := 0
  let mut prices := ByteArray.empty
  for i in [:16] do
    let x := xs[4+i]!
    let z := if x<0 then 64 else x.toNat%64
    let k := if x≥64 then x.toNat/64-1 else tp i
    tar := tar.push z
    kind := kind.push k
    if z == 64 then miss := miss ||| sq i else home := home ||| sq z
    for s in [:64] do
      let mut d := 0
      if z < 64 then
        if x<64 then d := distance g k s z
        else
          d := 99
          for a in [56:64] do d := min d (distance g 5 s a + distance g k a z)
      prices := prices.push d.toUInt8
  return ⟨home,kind,miss,prices,tar⟩

def finish (g : Geo) (xs : Array Int) (home : U) (kind : Array Nat) (miss : U) (prices : ByteArray) (tar : Array Nat) : Config := Id.run do
  let king := tar[4]!
  let pins := xs[22]!.toNat.toUInt64
  let mut block := xs[23]!.toNat.toUInt64
  if block == 0 && pins == 0 then
    for i in [8:16] do
      let p := tar[i]!
      if p == 64 || kind[i]! != 5 || (home &&& sq (p+8)) != 0 then continue
      let ray := g.beyond[king*64+p]!
      if file king != file p && (ray &&& (~~~home)) != 0 && (g.between[king*64+p]! &&& home) == 0 then
        let d := max ((file king:Int)-file p).natAbs ((rank king:Int)-rank p).natAbs
        let z := (p:Int) + ((p:Int)-king) / d
        if (home &&& sq z.toNat) == 0 then continue
      block := block ||| sq (p+8)
  let mut groups : Array Group := #[]
  for i in Mask.mk block do groups := groups.push ⟨sq i,6⟩
  for i in Mask.mk pins do
    let mut ray := g.beyond[king*64+i]!
    for q in Mask.mk (ray &&& home) do
      ray := ray &&& (~~~(sq q ||| g.beyond[king*64+q]!))
    if ray &&& block != 0 then continue
    groups := groups.push ⟨ray,if file king == file i || rank king == rank i then 0 else 2⟩
  return ⟨g,tar,kind,prices,xs[20]!.toNat,xs[21]!-xs[26]!,miss,home,block,groups,
    xs[27]!, xs.extract 28 412⟩

def merge (g : Geo) (xs : Array Int) (h : Data) :=
  match h with
  | ⟨home,kind,missing,prices,ts⟩ => finish g xs home kind missing prices ts

theorem split_eq (g : Geo) (xs : Array Int) : setup g xs=merge g xs (head g xs) := by
  rfl

theorem summary (g : Geo) (xs : Array Int) (h : Data) :
    (merge g xs h).missing=miss h ∧ (merge g xs h).tar=tar h ∧
    (merge g xs h).kind=h.snd.fst ∧ (merge g xs h).prices=h.snd.snd.snd.fst ∧
    (merge g xs h).g=g ∧ (merge g xs h).cm=xs[20]!.toNat ∧
    (merge g xs h).extra=xs[21]!-xs[26]! ∧ (merge g xs h).base=xs[27]! := by
  obtain ⟨home,k,m,p,t⟩ := h
  unfold merge; dsimp only
  unfold finish
  simp only [Id.run]
  split <;> repeat' first | constructor | rfl

def place (xs : Array Int) (i : Nat) :=
  if xs[4+i]! < 0 then 64 else xs[4+i]!.toNat%64

def piece (xs : Array Int) (i : Nat) :=
  if xs[4+i]! ≥ 64 then xs[4+i]!.toNat/64-1 else tp i

def charges (g : Geo) (x : Int) (z k : Nat) (base : ByteArray) := Id.run do
  let mut prices := base
  for s in [:64] do
    let mut d := 0
    if z < 64 then
      if x<64 then d := distance g k s z
      else
        d := 99
        for a in [56:64] do d := min d (distance g 5 s a + distance g k a z)
    prices := prices.push d.toUInt8
  return prices

def push (g : Geo) (xs : Array Int) (i : Nat) (h : Data) : Data :=
  let z := place xs i
  let k := piece xs i
  let kind := h.snd.fst.push k
  let add := charges g xs[4+i]! z k h.snd.snd.snd.fst
  let ts := (tar h).push z
  if z==64 then ⟨h.fst,kind,miss h ||| sq i,add,ts⟩
  else ⟨h.fst ||| sq z,kind,miss h,add,ts⟩

def pulse (g : Geo) (xs : Array Int) (i : Nat) (h : Data) : Id (ForInStep Data) :=
  let z := place xs i
  let k := piece xs i
  let kind := h.snd.fst.push k
  let add := charges g xs[4+i]! z k h.snd.snd.snd.fst
  let ts := (tar h).push z
  if z==64 then .yield ⟨h.fst,kind,miss h ||| sq i,add,ts⟩
  else .yield ⟨h.fst ||| sq z,kind,miss h,add,ts⟩

def blank : Data := ⟨0,#[],0,ByteArray.empty,#[]⟩

theorem pulse_eq (g : Geo) (xs : Array Int) :
    head g xs=forIn (m:=Id) [:16] blank (pulse g xs) := by
  rfl

theorem head_eq (g : Geo) (xs : Array Int) :
    head g xs=(List.range' 0 16).foldl (fun h i => push g xs i h) blank := by
  have e : pulse g xs=(fun i h => ForInStep.yield (push g xs i h)) := by
    funext i h
    unfold pulse push
    dsimp only
    split <;> rfl
  rw [pulse_eq,Std.Range.finite_forIn_eq_forIn_range',e,List.forIn_yield_eq_foldl]
  rfl

theorem appended (g : Geo) (xs : Array Int) (i : Nat) (h : Data) :
    tar (push g xs i h)=(tar h).push (place xs i) ∧
    (push g xs i h).snd.fst=h.snd.fst.push (piece xs i) ∧
    miss (push g xs i h)=(if place xs i=64 then miss h ||| sq i else miss h) ∧
    (push g xs i h).snd.snd.snd.fst=charges g xs[4+i]! (place xs i) (piece xs i) h.snd.snd.snd.fst := by
  unfold push
  dsimp only
  simp only [beq_iff_eq]
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

structure Kept (xs : Array Int) (n : Nat) (h : Data) : Prop where
  size : (tar h).size=n
  kinds : h.snd.fst.size=n
  prices : ∀ j, j<n → (tar h)[j]! = place xs j ∧ h.snd.fst[j]! = piece xs j
  bound : (miss h).toNat < 2^16
  flags : ∀ j, bit (miss h) j=true ↔ j<n ∧ place xs j=64

theorem at_push {xs : Array Nat} {i j : Nat} (size : xs.size=i) (mem : j<i+1) (x : Nat) :
    (xs.push x)[j]! = if j<i then xs[j]! else x := by
  rw [getElem!_pos (xs.push x) j (by simp [size,mem]),Array.getElem_push]
  by_cases lt : j<i
  · rw [if_pos lt,dif_pos (by arith),getElem!_pos xs j (by arith)]
  · rw [if_neg lt,dif_neg (by arith)]

theorem Kept.next {xs : Array Int} {n : Nat} {h : Data} (k : Kept xs n h)
    (g : Geo) (lt : n<16) : Kept xs (n+1) (push g xs n h) := by
  obtain ⟨t,z,m,_⟩ := appended g xs n h
  constructor
  · simp [t,k.size]
  · rw [z,Array.size_push,k.kinds]
  · intro j hj
    rw [t,z,at_push k.size hj,at_push k.kinds hj]
    by_cases prev : j<n
    · simpa [prev] using k.prices j prev
    · simp [prev,show j=n by arith]
  · rw [m]
    split
    · rw [UInt64.toNat_or,sq_nat _ (by arith)]
      exact Nat.or_lt_two_pow k.bound (Nat.pow_lt_pow_of_lt (by decide) lt)
    · exact k.bound
  · intro j
    rw [m]
    split
    · next gone =>
      rw [bit_or,Bool.or_eq_true,k.flags,bit_sq (by arith),decide_eq_true_eq]
      by_cases e : j=n
      · simp [e,gone]
      · arith
    · next live =>
      rw [k.flags]
      by_cases e : j=n
      · simp [e,live]
      · arith

theorem maintained (g : Geo) (xs : Array Int) : Kept xs 16 (head g xs) := by
  have general (l i : Nat) (h : Data) (k : Kept xs i h) (lim : i+l=16) :
      Kept xs 16 ((List.range' i l).foldl (fun h j => push g xs j h) h) := by
    induction l generalizing i h with
    | zero => simp only [Nat.add_zero] at lim; subst i; exact k
    | succ l ih =>
      rw [List.range'_succ,List.foldl_cons]
      exact ih (i+1) _ (k.next g (by arith)) (by arith)
  rw [head_eq]
  apply general _ _ _ _ rfl
  refine ⟨rfl,rfl,fun _ bad => by contradiction,by decide,?_⟩
  intro j
  simp [blank,miss,bit_z]

end Load

theorem rowMask_setup (g : Geo) (xs : Array Int) : RowMask (setup g xs) := by
  have ok := Load.maintained g xs
  have h := Load.summary g xs (Load.head g xs)
  rw [Load.split_eq]
  constructor
  · rw [h.1]; exact ok.bound
  · intro i _
    rw [h.1,h.2.1,ok.flags]
    exact and_congr_right fun lt => by rw [(ok.prices i lt).1]

#print axioms rowMask_setup
end BitSearch.Fast
