import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Travel.PointBarrier
import Stalemate.Bounds.Travel.PawnWalls

/-! Simultaneous terminal bonuses on an arbitrary subset of b3, c3, e3
    and g3. Each such file has a permanent friendly pawn on rank two.
    When the d2 pawn is also permanent the d8 queen starts at zero. -/
namespace Chess.Routes
open Kind Ledger

def wallMask (xs : List Nat) (d : Bool) (s : Sq) : Bool :=
  decide (s.2=1 ∧ (s.1 ∈ xs ∨ d=true ∧ s.1=3))

def wallFee (xs : List Nat) (s : Sq) : Nat :=
  if 2 ≤ s.2 ∨ (s.2=1 ∧ s.1 ∈ xs) then 1 else 0

def wallFree (xs : List Nat) (d : Bool) (k : Kind) (s : Sq) : Prop :=
  match k with
  | pawn | king => 4 ≤ s.2
  | knight => 5 ≤ s.2
  | rook => s.2=0 ∨ (s.1 ∉ xs ∧ s.2≠2)
  | bishop => s.2=7 ∧ (s.1=2 ∨ s.1=5)
  | queen => d=true ∧ s=(3,7)
instance (xs d k s) : Decidable (wallFree xs d k s) := by
  unfold wallFree; cases k <;> infer_instance

def wallBarrier (xs : List Nat) (d : Bool) (k : Kind) (s : Sq) : Nat :=
  if s.2=2 ∧ s.1 ∈ xs then 2 else if wallFree xs d k s then 0 else 1

variable {xs : List Nat} {d : Bool} {s t : Sq} {k : Kind}

private theorem noProm (src : wallFree xs d k s)
    (step : shape k s t=true) : promotes black k t=false := by
  by_cases e : k=pawn
  · subst k
    simp only [wallFree] at src
    simp only [shape,black,nextRank,home,front,Bool.false_eq_true,if_false,promotes,back,
      Bool.not_false,if_true,decide_eq_false_iff_not,ne_eq,true_and] at step ⊢
    split at step <;> simp at step <;> arith
  · simp [promotes,e]

private theorem clearAt {x : Nat} (hx : x<8) (select : x ∈ xs ∨ d=true ∧ x=3)
    (slider : k=rook ∨ k=bishop ∨ k=queen)
    (permit : bypass (wallMask xs d) k s t=true) :
    t≠(x,1) ∧ between s t (x,1)=false := by
  simp only [bypass,if_pos slider,Bool.and_eq_true,Bool.not_eq_true'] at permit
  have marked : wallMask xs d (x,1)=true := by simp [wallMask,select]
  refine ⟨fun e => by rw [e,marked] at permit; simp at permit,?_⟩
  have pass := List.all_eq_true.mp permit.2 (x,1) ((mem_squares _).mpr ⟨hx,by simp⟩)
  simpa [marked] using pass

private theorem avoidTarget (eligible : ∀ x ∈ xs, supported x)
    (src : wallFree xs d k s) (step : shape k s t=true) (ht : t ∈ squares)
    (permit : bypass (wallMask xs d) k s t=true) :
    ¬ (t.2=2 ∧ t.1 ∈ xs) := by
  rintro ⟨rank,mem⟩
  have good := eligible t.1 mem
  unfold supported at good
  cases k with
  | rook =>
    have no := (clearAt ((mem_squares t).mp ht).1 (.inl mem) (.inl rfl) permit).2
    simp [shape,orth] at step
    simp [between,mid] at no
    simp only [wallFree] at src
    rcases src with initial|⟨away,off⟩
    · arith
    · have eq : s.1=t.1 := by arith
      exact away (eq.symm ▸ mem)
  | queen =>
    obtain ⟨_,e⟩ := src
    subst s
    simp [shape,diag,orth] at step; arith
  | pawn | knight | bishop | king =>
    simp [wallFree,shape,nextRank,black,home,front,one,two,near,diag] at src step
    first | arith | (split at step <;> arith) | (rcases step with ordinary|⟨_,a|b⟩ <;> simp_all <;> arith)

private theorem staysFree (src : wallFree xs d k s) (step : shape k s t=true)
    (ht : t ∈ squares) (permit : bypass (wallMask xs d) k s t=true)
    (low : ¬(2 ≤ t.2 ∨ (t.2=1 ∧ t.1 ∈ xs))) : wallFree xs d k t := by
  have bound := (mem_squares t).mp ht
  cases k with
  | rook =>
    simp only [wallFree]
    by_cases rank : t.2=0
    · exact .inl rank
    · exact .inr ⟨fun a => low (.inr ⟨by arith,a⟩),by arith⟩
  | queen =>
    obtain ⟨bonus,e⟩ := src
    subst s
    have off := clearAt (x:=3) (by decide) (.inr ⟨bonus,rfl⟩) (.inr (.inr rfl)) permit
    simp [shape,orth,diag] at step
    have x : t.1=3 := by arith
    have rank : t.2=0 := by
      apply Decidable.byContradiction; intro h
      exact off.1 (Prod.ext x (by arith))
    have no := off.2
    simp [between,mid,x,rank] at no
  | pawn | knight | bishop | king =>
    simp [wallFree,shape,nextRank,black,home,front,one,two,near,diag] at src step ⊢
    first | arith | (split at step <;> arith) | (rcases step with ordinary|⟨_,a|b⟩ <;> simp_all <;> arith)

private theorem wallBound (xs : List Nat) (d : Bool) (s : Sq) (k : Kind) :
    wallBarrier xs d k s ≤ 1 + wallFee xs s := by
  unfold wallBarrier wallFee
  split <;> split <;> (try split) <;> arith

theorem wall_bellman (eligible : ∀ x ∈ xs, supported x) (src : shape k s t=true)
    (ht : t ∈ squares) (permit : bypass (wallMask xs d) k s t=true) :
    reward (wallBarrier xs d) k t ≤ wallBarrier xs d k s + wallFee xs t := by
  by_cases free : wallFree xs d k s
  · have notHit := avoidTarget eligible free src ht permit
    unfold reward
    rw [if_neg (show ¬promotes black k t=true by simp [noProm free src])]
    by_cases low : 2 ≤ t.2 ∨ (t.2=1 ∧ t.1 ∈ xs)
    · simp [wallBarrier,notHit,wallFee,low]; split <;> arith
    · simp [wallBarrier,notHit,staysFree free src ht permit low]
  · have pay : 1 ≤ wallBarrier xs d k s := by simp [wallBarrier,free]; split <;> decide
    have cap (z : Kind) : wallBarrier xs d z t ≤ wallBarrier xs d k s + wallFee xs t := by
      have b := wallBound xs d t z
      arith
    unfold reward
    split
    · exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨cap knight,cap bishop⟩,
          Nat.max_le.mpr ⟨cap queen,cap rook⟩⟩
    · exact cap k

theorem wall_check (eligible : ∀ x ∈ xs, supported x) :
    checkWith (wallBarrier xs d) (wallFee xs) (fun _ _ _ => 0) (bypass (wallMask xs d))=true := by
  apply (Bool.and_eq_true ..).mpr
  constructor
  · apply List.all_eq_true.mpr
    intro sh _
    apply decide_eq_true
    have bad3 : 3 ∉ xs := fun h => (by have e := eligible 3 h; unfold supported at e; arith)
    have bad5 : 5 ∉ xs := fun h => (by have e := eligible 5 h; unfold supported at e; arith)
    cases sh <;> simp [transit,black,back,wallBarrier,wallFree,bad3,bad5]
  · apply List.all_eq_true.mpr
    intro k _
    apply List.all_eq_true.mpr
    intro t ht
    apply (Bool.or_eq_true ..).mpr
    right; apply List.all_eq_true.mpr
    intro s _
    by_cases step : shape k s t=true
    · by_cases perm : bypass (wallMask xs d) k s t=true
      · simpa [step,perm] using wall_bellman eligible step ht perm
      · simp [perm]
    · simp [step]

theorem wall_opening (xs : List Nat) (d : Bool) : openingCheck (wallBarrier xs d) = true := by
  simp [openingCheck,openingPairs,files,List.range_succ,wallBarrier,wallFree]

theorem wall_price {p : Pos} {k : Kind} {m : Move} {l : Labels}
    (eligible : ∀ x ∈ xs, supported x)
    (held : Held (wallMask xs d) (after p k m)) (good : Valid 5 p.board l)
    (ok : allowed p k m=true) (turn : p.turn=black) :
    wallBarrier xs d (bornKind p k m) m.dst ≤ wallBarrier xs d k m.src + wallFee xs m.dst ∧
    (isCastle k m=true →
      wallBarrier xs d rook (transit black (short m)) ≤ wallBarrier xs d rook (corner black (short m))) :=
  priceWith (wall_check eligible) ok turn (bypassed ok turn good held)

#print axioms wall_price
#print axioms wall_opening
end Chess.Routes
