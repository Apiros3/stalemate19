import Stalemate.Generation.Placement.EndSubsets
import Stalemate.Bounds.Travel.BlackMoves
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint

/- The C++ mid&~cheap test still charges two at f3, f4 even in the
supplemental run. A castle assigns the one unit to the rook, not to the
king. All black kings on rank eight may therefore cost zero. -/
def points (k : Kind) (s : Sq) : Nat :=
  if 2 ≤ s.2 ∧ s.2 ≤ 5 then landing false s.1 s.2 else
  if (s.2=7 ∧ (k=king ∨ k=baseKind s.1)) ∨ (s.2=6 ∧ k=pawn) then 0 else 1

def extra (p : Pos) (k : Kind) (m : Move) : Int :=
  if isCastle k m then (if p.turn then 0 else 1) else 0

set_option maxHeartbeats 0 in
private theorem edges : (Routes.kinds.all fun k => squares.all fun t =>
    decide (Routes.reward points k t ≤ 1) || squares.all fun s =>
      !(Routes.shape k s t) || decide (Routes.reward points k t ≤ points k s + 1)) = true := by
  decide +kernel

theorem charge {p : Pos} {k : Kind} {m : Move}
    (ok : allowed p k m=true) (turn : p.turn=black) :
    (points (bornKind p k m) m.dst : Int) + extra p k m ≤ (points k m.src : Int) + 1 := by
  by_cases cs : isCastle k m = true
  · obtain ⟨hk,src,dst,_⟩ := castle_info ok cs
    rw [extra,if_pos cs,hk,bornKind,src,dst,turn]
    cases short m <;> cases m.promote <;> decide
  rw [extra,if_neg cs, Int.add_zero]
  have geom := Routes.shape_of_move ok turn
  have rew := Routes.reward_of_move points ok turn
  simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
  have src := (mem_squares m.src).mpr ok.1.1.1.1.1.1
  have dst := (mem_squares m.dst).mpr ok.1.1.1.1.1.2
  have mem : k ∈ Routes.kinds := by cases k <;> decide
  have byKind := List.all_eq_true.mp edges k mem
  have byTarget := List.all_eq_true.mp byKind m.dst dst
  rcases (Bool.or_eq_true ..).mp byTarget with free|later
  · have c := of_decide_eq_true free; omega
  · have checkedEdge := List.all_eq_true.mp later m.src src
    simp only [geom,Bool.not_true,Bool.false_or,decide_eq_true_eq] at checkedEdge
    omega

private theorem checked : (squares.all fun s =>
    [pawn,knight,bishop,rook,queen,king].all fun z =>
      decide (2 ≤ s.2 → landing true s.1 s.2 ≤ points z s)) = true := by
  decide +kernel

theorem capture_price {s : Sq} (inside : s ∈ squares) (low : 2 ≤ s.2) (z : Kind) :
    landing true s.1 s.2 ≤ points z s := by
  have list := List.all_eq_true.mp checked s inside
  exact (of_decide_eq_true (List.all_eq_true.mp list z (by cases z <;> decide))) low

def val (s : Sq) (u : Option Man) (l : Label) : Int :=
  match u with
  | none => 0
  | some (true,pawn) => drop true l.origin.1 s
  | some (true,_) => 0
  | some (false,z) => points z s

def sum (b : Board) (l : Labels) :=
  (squares.map (fun a => val a (b a) (l a))).sum

/- The following three delta lemmas specialize the ledger identities
   to this potential. A black castle charges one for the rook. -/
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
    sum (shift b s t (p.turn,rook)) (write l s t 0 0) = sum b l + extra p k m := by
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
      val s (some (p.turn,rook)) (l s) + extra p k m := by
    rw [extra,if_pos cs]
    cases turn : p.turn <;> cases side : short m <;>
      simp [val,Label.add,s,t,turn,side,corner,transit,points,back,baseKind]
  rw [eq]
  simp only [show val t none (l t) = 0 from rfl]; omega
theorem master_change (roof : Nat) {p : Pos} {k : Kind} {m : Move}
    (l : Labels) (ok : allowed p k m = true) :
    let v := victim p k m
    sum (after p k m).board (record roof p l k m) =
    sum p.board l - val m.src (some (p.turn,k)) (l m.src)
      - val v (p.board v) (l v)
      + val m.dst (some (p.turn,bornKind p k m))
        ((l m.src).add 1 (mark roof p.board v)) + extra p k m := by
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
    simp only [extra,after,record,noc,ep,if_true,Bool.false_eq_true,if_false]
    change sum (fun a => if a=(m.dst.1,m.src.2) then none else b a) u = _
    rw [erase_sum _ _ hv,reg,empty]
    have ee : v=(m.dst.1,m.src.2) := if_pos ep
    have bu : b (m.dst.1,m.src.2) = p.board (m.dst.1,m.src.2) := by simp [b,shift,ns,nt]
    have uu : u (m.dst.1,m.src.2) = l (m.dst.1,m.src.2) := by simp [u,write,nt]
    rw [bu,uu,←ee]
    have zero : val m.dst none (l m.dst) = 0 := rfl
    rw [zero]
    unfold v; omega
  · have actual : sum (after p k m).board (record roof p l k m) = sum b u + extra p k m := by
      simp only [after,record,if_neg ep]
      by_cases cs : isCastle k m = true
      · simp only [cs,if_true]; exact rook_delta ok cs u
      · simp only [extra,if_neg cs,Int.add_zero]; rfl
    have eq : v=m.dst := if_neg ep
    rw [actual,eq]
    simpa only [victim,if_neg ep] using congrArg (· + extra p k m) reg


theorem val_nonneg (s : Sq) (u : Option Man) (l : Label) : 0 ≤ val s u l := by
  unfold val; split <;> omega


end Chess.Generator.Cpp
