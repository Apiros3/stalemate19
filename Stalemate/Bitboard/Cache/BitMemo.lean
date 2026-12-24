import Stalemate.Constructive.Range
import Stalemate.Bitboard.Model.BitSearch

/-! Exact cache reads and writes for BitSearch.visit. No property of the
hash function is used beyond the slot mask. -/
namespace BitSearch.Memo

abbrev LoopState := MProd (Option Bool) PUnit

def initial : LoopState := ⟨none,PUnit.unit⟩

def body (x y : ByteArray) (i : Nat) (_ : LoopState) : Id (ForInStep LoopState) :=
  if x[i]! != y[i]! then .done ⟨some false,PUnit.unit⟩ else .yield initial

def compareList (x y : ByteArray) (l : List Nat) : Bool :=
  match (forIn l initial (body x y)).1 with
  | none => true
  | some b => b

private theorem list_ok (x y : ByteArray) (l : List Nat) :
    compareList x y l = true ↔ ∀ i ∈ l, x[i]! = y[i]! := by
  induction l with
  | nil => simp [compareList,initial]
  | cons i is ih =>
    unfold compareList at ih ⊢
    rw [List.forIn_cons]
    by_cases e : x[i]! = y[i]! <;> simp [body,e,ih]

theorem same_iff (x y : ByteArray) :
    samePosition x y = true ↔ ∀ i, 64 ≤ i → i < 144 → x[i]! = y[i]! := by
  rw [show samePosition x y = compareList x y (List.range' 64 80) from ?_,list_ok]
  · simp only [List.mem_range'_1, Nat.reduceAdd, and_imp]
  · unfold samePosition
    rw [Std.Range.finite_forIn_eq_forIn_range']
    rfl

structure Frame where
  b : Board
  w : Nat
  a : Nat
  pending : Bool
  dom : Nat
  slack : Nat

def Frame.ep (f : Frame) := if f.b.ep == 64 then 0 else f.b.ep

def Frame.flags (f : Frame) :=
  (f.slack <<< 24) ||| (f.dom <<< 20) ||| (f.w <<< 16) ||| (f.a <<< 12) |||
    (f.pending.toNat <<< 10) ||| (f.b.flags <<< 6) ||| f.ep

def Frame.entry (f : Frame) : Entry := ⟨f.b.idx,f.flags⟩

def Frame.fits (f : Frame) : Prop :=
  f.dom < 16 ∧ f.w < 16 ∧ f.a < 16 ∧ f.b.flags < 16 ∧ f.ep < 64

private theorem join (a i b : Nat) (h : b < 2^i) :
    (a <<< i ||| b) = 2^i*a+b := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm,Nat.two_pow_add_eq_or_of_lt h]

theorem flags_eq {f : Frame} (ok : f.fits) :
    f.flags = 16777216*f.slack + (1048576*f.dom + (65536*f.w + (4096*f.a +
       (1024*f.pending.toNat + (64*f.b.flags + f.ep))))) := by
  obtain ⟨d,w,a,b,e⟩ := ok
  have pending := f.pending.toNat_le
  simp only [Frame.flags,Nat.or_assoc]
  rw [join _ 6 _ e,join _ 10 _ (by omega),join _ 12 _ (by omega),
      join _ 16 _ (by omega),join _ 20 _ (by omega),join _ 24 _ (by omega)]

def hashWord (g : Geo) (b : Board) : UInt32 := Id.run do
  let mut z : UInt32 := 0
  for i in [:32] do z := z ^^^ g.crc[65*i+b.pos i]!
  return z

def slot (g : Geo) (b : Board) := (hashWord g b &&& 32767).toNat

theorem slot_lt (g : Geo) (b : Board) : slot g b < 32768 := by
  rw [slot, UInt32.toNat_and]
  exact Nat.lt_succ_of_le Nat.and_le_right

def access (g : Geo) (f : Frame) (count : Nat) (t : Cache) :=
  visit g f.b f.w f.a f.pending f.dom f.slack count t

def suits (e : Entry) (f : Frame) := e.flags == f.flags && samePosition e.bytes f.b.idx

theorem access_eq (g : Geo) (f : Frame) (count : Nat) (t : Cache) :
    access g f count t =
      if t[slot g f.b]!.any (fun e => suits e f) then
        ⟨3,count,t⟩
      else ⟨0,count,t.set! (slot g f.b) (some f.entry)⟩ := by
  let i := slot g f.b
  let miss : BitSearch.Acc := ⟨0,count,t.set! i (some f.entry)⟩
  change (match t[i]! with
    | some e => if suits e f then (⟨3,count,t⟩ : BitSearch.Acc) else miss
    | _ => miss) = _
  cases h : t[slot g f.b]! <;> simp [i,h,miss]

def Same (x y : Frame) : Prop :=
  x.flags = y.flags ∧ ∀ i, 64 ≤ i → i < 144 → x.b.idx[i]! = y.b.idx[i]!

theorem suits_iff (x y : Frame) : suits x.entry y=true ↔ Same x y := by
  simp only [suits, Frame.entry, Bool.and_eq_true, beq_iff_eq, same_iff, Same]

variable {x y : Frame} {i : Nat}

theorem Same.pos (h : Same x y) (hi : i < 32) : x.b.pos i = y.b.pos i := by
  rw [Board.pos, Board.pos, h.2 (64+i) (by omega) (by omega)]

theorem Same.kind (h : Same x y) (hi : i < 32) : x.b.kind i = y.b.kind i := by
  rw [Board.kind, Board.kind, h.2 (96+i) (by omega) (by omega)]

theorem Same.paid (h : Same x y) (hi : i < 16) : x.b.paid i = y.b.paid i := by
  rw [Board.paid, Board.paid, h.2 (128+i) (by omega) (by omega)]

theorem Same.digits (h : Same x y) (hx : x.fits) (hy : y.fits) :
    x.w=y.w ∧ x.a=y.a ∧ x.pending=y.pending ∧ x.dom=y.dom ∧ x.slack=y.slack ∧
    x.b.flags=y.b.flags ∧ x.ep=y.ep := by
  have eq := h.1
  rw [flags_eq hx, flags_eq hy] at eq
  have p := x.pending.toNat_le
  have q := y.pending.toNat_le
  have test : ∀ b c : Bool, b.toNat=c.toNat → b=c := by decide
  unfold Frame.fits at hx hy
  exact ⟨by omega,by omega,test _ _ (by omega),by omega,by omega,by omega,by omega⟩

theorem Same.ep (h : Same x y) (hx : x.fits) (hy : y.fits)
    (ex : x.b.ep ≠ 0) (ey : y.b.ep ≠ 0) : x.b.ep = y.b.ep := by
  have eq := (h.digits hx hy).2.2.2.2.2.2
  simp only [Frame.ep,beq_iff_eq] at eq
  split at eq <;> split at eq <;> omega

/-- Table entries represent previously admitted frames, with arbitrary
    collisions allowed. History can retain evicted entries. -/
structure Stored (P : Frame → Prop) (t : Cache) : Prop where
  size : t.size=32768
  valid : ∀ i e, i < t.size → t[i]! = some e → ∃ f, P f ∧ e=f.entry

variable {g : Geo} {t : Cache} {count : Nat} {P Q : Frame → Prop}

theorem empty (P : Frame → Prop) : Stored P (Array.replicate 32768 none) := by
  refine ⟨Array.size_replicate,?_⟩
  intro i e hi h
  rw [getElem!_pos (Array.replicate 32768 (none : Option Entry)) i hi, Array.getElem_replicate] at h
  exact (Option.noConfusion h)

theorem Stored.mono (s : Stored P t) (h : ∀ f, P f → Q f) : Stored Q t := by
  refine ⟨s.size,?_⟩
  intro i e hi he
  obtain ⟨f,hf,eq⟩ := s.valid i e hi he
  exact ⟨f,h f hf,eq⟩

theorem Stored.write (s : Stored P t) (f : Frame) (i : Nat) (ok : P f) :
    Stored P (t.set! i (some f.entry)) := by
  rw [Array.set!_eq_setIfInBounds]
  refine ⟨by rw [Array.size_setIfInBounds,s.size],?_⟩
  intro j e hj he
  have lt : j < t.size := by simpa using hj
  rw [getElem!_pos (t.setIfInBounds i (some f.entry)) j hj,Array.getElem_setIfInBounds lt] at he
  split at he
  · exact ⟨f,ok,(Option.some.inj he).symm⟩
  · exact s.valid j e lt ((getElem!_pos t j lt).trans he)

theorem Stored.preserved (s : Stored P t) (ok : P x) :
    Stored P (access g x count t).tab := by
  rw [access_eq]
  split
  · exact s
  · exact s.write x _ ok

theorem Stored.history (s : Stored P t) (x : Frame) :
    Stored (fun y => y=x ∨ P y) (access g x count t).tab :=
  (s.mono (fun _ p => Or.inr p)).preserved (.inl rfl)

theorem Stored.hit (s : Stored P t) (hit : (access g x count t).status=3) :
    (access g x count t).tab=t ∧ (access g x count t).count=count ∧
    ∃ y, P y ∧ t[slot g x.b]! = some y.entry ∧ Same y x := by
  rw [access_eq] at hit ⊢
  have lt : slot g x.b < t.size := s.size.symm ▸ slot_lt g x.b
  split at hit
  · rename_i accepted
    rw [if_pos accepted]
    refine ⟨rfl,rfl,?_⟩
    cases a : t[slot g x.b]! with
    | none => simp [a] at accepted
    | some e =>
      obtain ⟨y,py,rfl⟩ := s.valid _ e lt a
      refine ⟨y,py,rfl,(suits_iff y x).mp ?_⟩
      simpa [a] using accepted
  · contradiction

theorem miss (h : (access g x count t).status ≠ 3) :
    access g x count t = ⟨0,count,t.set! (slot g x.b) (some x.entry)⟩ := by
  rw [access_eq] at h ⊢
  split
  · rename_i yes
    exact (h (by rw [if_pos yes])).elim
  · rfl

#print axioms same_iff
#print axioms Same.digits
#print axioms Stored.history
#print axioms Stored.hit
end BitSearch.Memo
