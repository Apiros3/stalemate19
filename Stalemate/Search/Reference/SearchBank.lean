import Stalemate.Search.Reference.SearchCapture

/-! Accounting directly on the live board, including the second relocation
    on a castle and removal off the destination on an en passant capture. -/
namespace Chess.Cpp
open Ledger Kind Groups

abbrev Rate := Sq → Man → Label → Int

def unit (v : Rate) (s : Sq) (u : Option Man) (a : Label) :=
  match u with
  | none => (0:Int)
  | some t => v s t a

def stock (v : Rate) (b : Board) (l : Labels) : Int :=
  (squares.map fun s => unit v s (b s) (l s)).sum

theorem wipe (v : Rate) (b : Board) (l : Labels) {s : Sq} (hs : s ∈ squares) :
    stock v (fun a => if a=s then none else b a) l =
      stock v b l - unit v s (b s) (l s) := by
  have h := replace_sum (f:=fun a => unit v a (b a) (l a))
    (g:=fun a => unit v a (if a=s then none else b a) (l a))
    squares_once hs (by intro a ne; simp only [if_neg ne])
  simpa only [stock,ite_true,show unit v s none (l s) = 0 from rfl,Int.add_zero] using h

theorem relocate (v : Rate) (b : Board) (l : Labels)
    {s t : Sq} (u : Man) (amount gift : Nat) (hs : s ∈ squares) (ht : t ∈ squares)
    (ne : s ≠ t) :
    stock v (shift b s t u) (write l s t amount gift) =
      stock v b l - unit v s (b s) (l s) - unit v t (b t) (l t) +
      v t u ((l s).add amount gift) := by
  let b' : Board := fun a => if a=s then none else b a
  have move := replace_sum (f:=fun a => unit v a (b' a) (l a))
    (g:=fun a => unit v a (shift b s t u a) (write l s t amount gift a))
    squares_once ht (by intro a d; simp only [b',shift,write,if_neg d])
  have wiped : (squares.map (fun a => unit v a (b' a) (l a))).sum =
      stock v b l - unit v s (b s) (l s) := wipe v b l hs
  rw [wiped] at move
  simpa only [stock,b',write,shift,ite_true,if_neg (Ne.symm ne),unit] using move

def rookGain (v : Rate) (p : Pos) (l : Labels) (m : Move) :=
  let x := corner p.turn (short m)
  v (transit p.turn (short m)) (p.turn,rook) ((l x).add 0 0) -
    v x (p.turn,rook) (l x)

variable {p q : Pos} {k : Kind} {m : Move} {l out : Labels} {ms : List Move}

theorem rookMove (v : Rate) (ok : allowed p k m = true)
    (cs : isCastle k m=true) (l : Labels) :
    let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
    let u := write l m.src m.dst 1 (fee 5 p k m)
    let s := corner p.turn (short m)
    let t := transit p.turn (short m)
    stock v (shift b s t (p.turn,rook)) (write u s t 0 0) =
      stock v b u + rookGain v p l m := by
  obtain ⟨_,start_,end_,cornerAt,clearT⟩ := castle_info ok cs
  intro b u s t
  have hs : s ∈ squares := by unfold s; cases p.turn <;> cases short m <;> decide
  have ht : t ∈ squares := by unfold t; cases p.turn <;> cases short m <;> decide
  have st : s ≠ t := by unfold s t; cases short m <;> simp [corner,transit]
  have untouched (x : Sq) (h : x=s ∨ x=t) : b x = p.board x ∧ u x=l x := by
    have e : x ≠ m.src := by rw [start_]; rcases h with rfl|rfl <;> simp [s,t,transit,corner] <;> split <;> decide
    have f : x ≠ m.dst := by rw [end_]; rcases h with rfl|rfl <;> simp [s,t,transit,corner] <;> split <;> decide
    simp [b,shift,e,f,u,write]
  have i := untouched s (.inl rfl)
  have j := untouched t (.inr rfl)
  rw [relocate _ _ _ _ _ _ hs ht st,i.1.trans cornerAt,j.1.trans clearT,i.2]
  simp only [unit,rookGain,s,t]
  omega

theorem stock_change (v : Rate) (ok : allowed p k m=true) (l : Labels) :
    let x := victim p k m
    stock v (after p k m).board (record 5 p l k m) =
      stock v p.board l - v m.src (p.turn,k) (l m.src)
        - unit v x (p.board x) (l x)
        + v m.dst (p.turn,bornKind p k m) ((l m.src).add 1 (fee 5 p k m))
        + (if isCastle k m then rookGain v p l m else 0) := by
  have h := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at h
  have src := h.1.1.1.1.2
  have hs := (mem_squares _).mpr h.1.1.1.1.1.1
  have ht := (mem_squares _).mpr h.1.1.1.1.1.2
  have ne : m.src ≠ m.dst := by
    intro eq; have land := h.1.1.1.2; simp [canLand,←eq,src] at land
  let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
  let u := write l m.src m.dst 1 (fee 5 p k m)
  have reg := relocate v p.board l (p.turn,bornKind p k m) 1 (fee 5 p k m) hs ht ne
  change stock v b u = _ at reg
  rw [src] at reg
  intro x
  by_cases ep : takeEP p k m = true
  · obtain ⟨hk,empty,_,hv,ns,nt,_⟩ := ep_facts ok ep
    have noc : isCastle k m = false := by simp [isCastle,hk]
    simp only [after,record,noc,ep,if_true,Bool.false_eq_true,if_false]
    change stock v (fun a => if a=(m.dst.1,m.src.2) then none else b a) u = _
    rw [wipe _ _ _ hv,reg,empty]
    have bu : b (m.dst.1,m.src.2) = p.board (m.dst.1,m.src.2) := by simp [b,shift,ns,nt]
    have uu : u (m.dst.1,m.src.2) = l (m.dst.1,m.src.2) := by simp [u,write,nt]
    rw [bu,uu,show x=(m.dst.1,m.src.2) from if_pos ep]
    simp only [unit]; omega
  · have actual : stock v (after p k m).board (record 5 p l k m) =
        stock v b u + (if isCastle k m then rookGain v p l m else 0) := by
      simp only [after,record,if_neg ep]
      by_cases cs : isCastle k m = true
      · simp only [cs,if_true]; exact rookMove v ok cs l
      · simp only [if_neg cs,Int.add_zero]; rfl
    rw [actual,show x=m.dst from if_neg ep,reg]
    rfl

end Chess.Cpp
