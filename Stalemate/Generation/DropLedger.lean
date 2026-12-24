import Stalemate.Generation.Keys.KeyFronts
/-!
A victim charge for the pawn enumeration dynamic program, including
the supplementary f3/f4 discount. The capture price is bounded by the
victim's actual travel. A surviving white pawn carries the lower bound
from the price table, while a black piece carries its own travel.
-/
namespace Chess.Generator
open Kind Ledger PawnPath

def cheap (allowF : Bool) (x r : Nat) : Bool :=
  [16,19,23,24,25,27,30,31].contains (8*r+x) ||
    (allowF && [21,29].contains (8*r+x))

def landing (allowF : Bool) (x r : Nat) : Nat :=
  if r≥6 then 0 else if r≤3 ∧ cheap allowF x r = false then 2 else 1

def drop (allowF : Bool) (f : Nat) (s : Sq) : Nat :=
  table (landing allowF) f s.2 s.1

private theorem checked : (squares.all fun s =>
    [pawn,knight,bishop,rook,queen,king].all fun z =>
      decide (2 ≤ s.2 → landing true s.1 s.2 ≤ defenderPrice s z)) = true := by
  decide +kernel

theorem capture_price {s : Sq} (inside : s ∈ squares) (low : 2 ≤ s.2) (z : Kind) :
    landing true s.1 s.2 ≤ defenderPrice s z := by
  have list := List.all_eq_true.mp checked s inside
  exact (of_decide_eq_true (List.all_eq_true.mp list z (by cases z <;> decide))) low

def val (s : Sq) (u : Option Man) (l : Label) : Int :=
  match u with
  | none => 0
  | some (true,pawn) => drop true l.origin.1 s
  | some (true,_) => 0
  | some (false,_) => l.paid

def sum (b : Board) (l : Labels) :=
  (squares.map (fun a => val a (b a) (l a))).sum

/- The following three delta lemmas specialize the ledger identities
   to this potential. Castling's second write costs zero. -/
theorem erase_sum (b : Board) (l : Labels) {s : Sq}
    (hs : s ∈ squares) :
    sum (fun a => if a=s then none else b a) l =
      sum b l - val s (b s) (l s) := by
  unfold sum
  have h := replace_sum (f:=fun a => val a (b a) (l a))
    (g:=fun a => val a (if a=s then none else b a) (l a))
    squares_once hs (by intro a ne; simp only [if_neg ne])
  simpa only [ite_true,show val s none (l s) = 0 from rfl,Int.add_zero] using h

theorem jump_sum (b : Board) (l : Labels)
    {s t : Sq} (u : Man) (pay offer : Nat) (hs : s ∈ squares) (ht : t ∈ squares)
    (ne : s ≠ t) :
    sum (shift b s t u) (write l s t pay offer) =
      sum b l - val s (b s) (l s) -
      val t (b t) (l t) + val t (some u) ((l s).add pay offer) := by
  let b' : Board := fun a => if a=s then none else b a
  have move := replace_sum (f:=fun a => val a (b' a) (l a))
    (g:=fun a => val a (shift b s t u a) (write l s t pay offer a))
    squares_once ht (by intro a d; simp only [b',shift,write,if_neg d])
  have wiped : (squares.map (fun a => val a (b' a) (l a))).sum =
      sum b l - val s (b s) (l s) := erase_sum b l hs
  rw [wiped] at move
  simpa only [b',write,shift,ite_true,if_neg (Ne.symm ne)] using move

theorem rook_delta {p : Pos} {m : Move} {k : Kind} (ok : allowed p k m = true)
    (cs : isCastle k m = true) 
    (l : Labels) :
    let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
    let s := corner p.turn (short m)
    let t := transit p.turn (short m)
    sum (shift b s t (p.turn,rook)) (write l s t 0 0) = sum b l := by
  obtain ⟨_,start_,end_,cornerAt,clearT⟩ := castle_info ok cs
  intro b s t
  have hs : s ∈ squares := by unfold s; cases p.turn <;> cases short m <;> decide
  have ht : t ∈ squares := by unfold t; cases p.turn <;> cases short m <;> decide
  have st : s ≠ t := by unfold s t; cases short m <;> simp [corner,transit]
  have untouched (x : Sq) (h : x=s ∨ x=t) : b x = p.board x := by
    have e : x ≠ m.src := by rw [start_]; rcases h with rfl|rfl <;> simp [s,t,transit,corner] <;> split <;> decide
    have f : x ≠ m.dst := by
      rw [end_]; rcases h with rfl|rfl <;> simp [s,t,transit,corner] <;> split <;> decide
    simp [b,shift,e,f]
  have i : b s = some (p.turn,rook) := (untouched s (.inl rfl)).trans cornerAt
  have j : b t = none := (untouched t (.inr rfl)).trans clearT
  rw [jump_sum _ _ _ _ _ hs ht st,i,j]
  have eq : val t (some (p.turn,rook)) ((l s).add 0 0) =
      val s (some (p.turn,rook)) (l s) := by
    cases p.turn <;> simp [val,Label.add,zone,s,t,corner,transit]
  rw [eq]
  simp [val]
theorem master_change (roof : Nat) {p : Pos} {k : Kind} {m : Move}
    (l : Labels) (ok : allowed p k m = true) :
    let v := victim p k m
    sum (after p k m).board (record roof p l k m) =
    sum p.board l - val m.src (some (p.turn,k)) (l m.src)
      - val v (p.board v) (l v)
      + val m.dst (some (p.turn,bornKind p k m))
        ((l m.src).add 1 (mark roof p.board v)) := by
  have h := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at h
  have src := h.1.1.1.1.2
  have hs := (mem_squares _).mpr h.1.1.1.1.1.1
  have ht := (mem_squares _).mpr h.1.1.1.1.1.2
  have ne : m.src ≠ m.dst := by
    intro eq; have land := h.1.1.1.2; simp [canLand,←eq,src] at land
  let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
  let u := write l m.src m.dst 1 (fee roof p k m)
  have reg := jump_sum p.board l (p.turn,bornKind p k m) 1 (fee roof p k m) hs ht ne
  change sum b u = _ at reg
  rw [src,payment] at reg
  intro v
  by_cases ep : takeEP p k m = true
  · obtain ⟨hk,empty,_,hv,ns,nt,_⟩ := ep_facts ok ep
    have noc : isCastle k m = false := by simp [isCastle,hk]
    simp only [after,record,noc,ep,if_true,Bool.false_eq_true,if_false]
    change sum (fun a => if a=(m.dst.1,m.src.2) then none else b a) u = _
    rw [erase_sum _ _ hv,reg,empty]
    have ee : v=(m.dst.1,m.src.2) := if_pos ep
    have bu : b (m.dst.1,m.src.2) = p.board (m.dst.1,m.src.2) := by simp [b,shift,ns,nt]
    have uu : u (m.dst.1,m.src.2) = l (m.dst.1,m.src.2) := by simp [u,write,nt]
    rw [bu,uu,←ee]
    have zero : val m.dst none (l m.dst) = 0 := rfl
    rw [zero]
    unfold v; omega
  · have actual : sum (after p k m).board (record roof p l k m) = sum b u := by
      simp only [after,record,if_neg ep]
      by_cases cs : isCastle k m = true
      · simp only [cs,if_true]; exact rook_delta ok cs u
      · simp only [if_neg cs]; rfl
    have eq : v=m.dst := if_neg ep
    rw [actual,eq]
    simpa only [victim,if_neg ep] using reg


theorem val_nonneg (s : Sq) (u : Option Man) (l : Label) : 0 ≤ val s u l := by
  unfold val; split <;> omega

theorem rise {f x r : Nat} (low : 1 ≤ r) :
    table (landing true) f (r+1) x ≤ table (landing true) f r x := by
  cases r with
  | zero => omega
  | succ k =>
    rw [table]
    exact Nat.min_le_left _ _

theorem diagonal {f x y r : Nat} (low : 1 ≤ r) (inside : x < 8)
    (diag : x+1=y ∨ y+1=x) :
    table (landing true) f (r+1) y ≤ table (landing true) f r x + landing true y (r+1) := by
  cases r with
  | zero => omega
  | succ k =>
    rw [table]
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    rcases diag with e|e
    · refine Nat.le_trans (Nat.min_le_left _ _) ?_
      rw [if_pos (show 0<y by omega),show y-1=x by omega]
      exact Nat.le_refl _
    · refine Nat.le_trans (Nat.min_le_right _ _) ?_
      rw [if_pos (show y<7 by omega),e]
      exact Nat.le_refl _

#print axioms capture_price
end Chess.Generator
