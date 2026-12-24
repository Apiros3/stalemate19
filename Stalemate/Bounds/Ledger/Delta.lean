import Stalemate.Bounds.Ledger.Ledger
namespace Chess.Ledger
open Kind

inductive Mode
  | labor | losses | arrivals | combined

def value (roof : Nat) (mode : Mode) (s : Sq) (u : Option Man) (l : Label) : Int :=
  match u with
  | none => 0
  | some (true,_) => match mode with
    | .labor => l.paid
    | .losses => -1
    | .arrivals => l.gifts
    | .combined => (l.paid:Int) + l.gifts - 1
  | some (false,_) => match mode with
    | .labor | .losses => 0
    | .arrivals | .combined => zone roof s

def mass (roof : Nat) (mode : Mode) (b : Board) (l : Labels) :=
  (squares.map (fun a => value roof mode a (b a) (l a))).sum

theorem squares_once : squares.Nodup := by decide +kernel

theorem replace_sum {α : Type} {s : α} {f g : α → Int} {xs : List α}
    (distinct : xs.Nodup) (mem : s ∈ xs)
    (outside : ∀ a, a ≠ s → g a = f a) :
    (xs.map g).sum = (xs.map f).sum - f s + g s := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨free,nd⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with eq|rest
    · subst a
      have h : xs.map g = xs.map f := by
        apply List.map_congr_left
        exact fun x hx => outside x (by intro e; subst x; contradiction)
      simp only [List.map_cons,List.sum_cons,h]; omega
    · have ne : a≠s := by intro e; subst a; contradiction
      simp only [List.map_cons,List.sum_cons,outside a ne,ih nd rest]; omega

theorem erase_sum (roof : Nat) (mode : Mode) (b : Board) (l : Labels) {s : Sq}
    (hs : s ∈ squares) :
    mass roof mode (fun a => if a=s then none else b a) l =
      mass roof mode b l - value roof mode s (b s) (l s) := by
  unfold mass
  have h := replace_sum (f:=fun a => value roof mode a (b a) (l a))
    (g:=fun a => value roof mode a (if a=s then none else b a) (l a))
    squares_once hs (by intro a ne; simp only [if_neg ne])
  simpa only [ite_true,show value roof mode s none (l s) = 0 from rfl,Int.add_zero] using h

theorem jump_sum (roof : Nat) (mode : Mode) (b : Board) (l : Labels)
    {s t : Sq} (u : Man) (pay offer : Nat) (hs : s ∈ squares) (ht : t ∈ squares)
    (ne : s ≠ t) :
    mass roof mode (shift b s t u) (write l s t pay offer) =
      mass roof mode b l - value roof mode s (b s) (l s) -
      value roof mode t (b t) (l t) + value roof mode t (some u) ((l s).add pay offer) := by
  let b' : Board := fun a => if a=s then none else b a
  have move := replace_sum (f:=fun a => value roof mode a (b' a) (l a))
    (g:=fun a => value roof mode a (shift b s t u a) (write l s t pay offer a))
    squares_once ht (by intro a d; simp only [b',shift,write,if_neg d])
  have wiped : (squares.map (fun a => value roof mode a (b' a) (l a))).sum =
      mass roof mode b l - value roof mode s (b s) (l s) := erase_sum roof mode b l hs
  rw [wiped] at move
  simpa only [b',write,shift,ite_true,if_neg (Ne.symm ne)] using move

def bornKind (p : Pos) (k : Kind) (m : Move) : Kind :=
  if promotes p.turn k m.dst then m.promote else k

theorem rook_delta {p : Pos} {m : Move} {k : Kind} (ok : allowed p k m = true)
    (cs : isCastle k m = true) (roof : Nat) (mode : Mode)
    (l : Labels) :
    let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
    let s := corner p.turn (short m)
    let t := transit p.turn (short m)
    mass roof mode (shift b s t (p.turn,rook)) (write l s t 0 0) = mass roof mode b l := by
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
  rw [jump_sum _ _ _ _ _ _ _ hs ht st,i,j]
  have eq : value roof mode t (some (p.turn,rook)) ((l s).add 0 0) =
      value roof mode s (some (p.turn,rook)) (l s) := by
    cases p.turn <;> cases mode <;> simp [value,Label.add,zone,s,t,corner,transit]
  rw [eq]
  simp [value]
end Chess.Ledger
