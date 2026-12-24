import Stalemate.Generation.GeneratorOpts
namespace Chess.Generator
open Kind Ledger PawnPath Keys Reconstruct Endpoint

def pawnPart (a : Sq) (code : Int) : Nat :=
  if a.2=1 ∧ 0≤code then
    if code<64 then minMoves a.1 (dest code).1 (dest code).2 else 5
  else 0

def officers := files.map fun x => (x,0)
def pawns := files.map fun x => (x,1)
def order : List Sq := pawns ++ officers
def rearrange (codes : List Int) := codes.drop 8 ++ codes.take 8

theorem rearrange_eq (f : Sq → Int) : rearrange (order.map f) = origins.map f := by
  have len : (pawns.map f).length=8 := by rw [List.length_map]; decide
  rw [rearrange,order,List.map_append,←len,List.drop_left,List.take_left]
  exact (List.map_append ..).symm

theorem order_perm : order.Perm origins := List.perm_append_comm

theorem order_cost (cost : Sq → Nat) : (order.map cost).sum = (origins.map cost).sum := by
  have add (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  change ((pawns ++ officers).map cost).sum = ((officers ++ pawns).map cost).sum
  rw [List.map_append,List.map_append,add,add,Nat.add_comm]

def account (f : Sq → Int) (cost : Sq → Int → Nat) (ids : List Sq := order) : Nat :=
  (ids.map fun a => cost a (f a)).sum

private theorem no_cost {q : Pos} {l : Labels} (c : Sq → Int → Nat) :
    account (field q l) (fun a x => if 0 ≤ x then c a x else 0) =
    ((active (signature q l)).map (fun a => c a (get (signature q l) a))).sum := by
  rw [account,order_cost,active]
  suffices gen : ∀ ids : List Sq, ids ⊆ origins →
      (ids.map fun a => if 0 ≤ field q l a then c a (field q l a) else 0).sum =
      ((ids.filter fun a => decide (0≤get (signature q l) a)).map
        (fun a => c a (get (signature q l) a))).sum from gen _ (fun _ h => h)
  intro ids
  induction ids with
  | nil => simp
  | cons a ids ih =>
    intro sub
    have ha : a ∈ origins := sub (by simp)
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem a h))
    by_cases live : 0 ≤ field q l a <;>
      simp [List.filter_cons,reading q l ha,live,tail]

theorem effort_eq (q : Pos) (l : Labels) (mode : Option Bool) :
    account (field q l) (effort mode) = spend (signature q l) mode :=
  no_cost (q:=q) (l:=l) (fun a x => trip officerDistance mode (dest x) a (piece a x))

theorem price_eq (q : Pos) (l : Labels) (allowF : Bool) :
    account (field q l) (price allowF) = drops allowF (signature q l) :=
  no_cost (q:=q) (l:=l) (dropAt allowF)

theorem loss_eq (q : Pos) (l : Labels) :
    account (field q l) (fun _ => loss) + ((signature q l).filter (fun x => decide (0≤x))).length = 16 := by
  rw [account,order_cost,signature,←origins_length]
  generalize origins = ids
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    simp only [loss] at ih
    by_cases live : 0 ≤ field q l a <;> simp [List.filter_cons,loss,live] <;> omega

theorem pawn_le (mode : Option Bool) (a : Sq) (x : Int) : pawnPart a x ≤ effort mode a x := by
  unfold pawnPart
  split
  · next hit =>
    simp only [effort,if_pos hit.2,piece,trip,hit.1,show ¬ (1:Nat)=0 by decide,if_false]
    split <;> try simp
    repeat' first | contradiction | omega | split | simp
  · exact Nat.zero_le _

theorem part_le (f : Sq → Int) (mode : Option Bool) :
    account f pawnPart ≤ account f (effort mode) := by
  unfold account
  generalize order = ids
  induction ids with
  | nil => exact Nat.le_refl _
  | cons a ids ih => exact Nat.add_le_add (pawn_le mode a (f a)) ih

theorem zero_part {q : Pos} {l : Labels} (g : Valid 5 q.board l)
    (zero : account (field q l) pawnPart = 0) (allowF : Bool) :
    drops allowF (signature q l) = 0 := by
  rw [←price_eq,account,order_cost]
  rw [account,order_cost] at zero
  suffices ∀ ids : List Sq, ids ⊆ origins →
      (ids.map fun a => pawnPart a (field q l a)).sum=0 →
      (ids.map fun a => price allowF a (field q l a)).sum=0 from this _ (fun _ h => h) zero
  intro ids
  induction ids with
  | nil => simp
  | cons a ids ih =>
    intro sub z
    simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at z ⊢
    refine ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem a h)) z.2⟩
    have ha : a ∈ origins := sub (by simp)
    rw [price]
    split
    · next live =>
      rw [dropAt]
      split
      · next cond =>
        have eq := z.1
        rw [pawnPart,if_pos (And.intro cond.1 live),if_pos cond.2] at eq
        have pos : a ∈ active (signature q l) :=
          active_iff.mpr ⟨ha,by rw [reading q l ha]; exact live⟩
        have pawnAt := ordinary_pawn g pos (by simp only [ordinary,reading q l ha]; exact decide_eq_true cond)
        obtain ⟨_,_,lo,_,dev,_⟩ := journey_pawn_travel (g.path _ _ pawnAt)
        rw [(located pos).2.1] at dev
        simp only [endpoint,reading q l ha] at lo dev
        unfold minMoves at eq
        have rank : (dest (field q l a)).2=1 := by split at eq <;> omega
        have file : (dest (field q l a)).1=a.1 := by unfold dx at dev; omega
        simp [drop,rank,file,table]
      · rfl
    · rfl

#print axioms zero_part
end Chess.Generator
