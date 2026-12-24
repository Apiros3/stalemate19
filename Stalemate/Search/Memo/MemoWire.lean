import Stalemate.Search.Memo.MemoFlags

/-! Arithmetic interpretation of the 64-byte memo.h key. The two pawn
    type nibbles are combined in each byte. The dead-pawn type may be
    arbitrary, and the CRC index is irrelevant. -/
namespace Chess.Cpp.MemoDFS
open Ledger Kind Groups

structure Wire where
  pos : List Nat
  moved : List Nat
  pawnTypes : List Nat
  flags : Nat
  deriving DecidableEq

def posDigit (n : Node) (i : Sq) := ((locate n i).map index).getD 255

def movedDigit (n : Node) (v : Victim) (i : Sq) :=
  if (locate n i).isSome then v i else 0

def kindAt (n : Node) (dead : Sq → Kind) (i : Sq) :=
  match locate n i with
  | none => dead i
  | some s => ((n.p.board s).getD (white,pawn)).2

def pawnByte (n : Node) (dead : Sq → Kind) (x : Nat) :=
  pieceIndex (kindAt n dead (x,1)) + 16*pieceIndex (kindAt n dead (x,6))

def packed (g : Nat) (n : Node) (v : Victim) (dead : Sq → Kind) : Wire :=
  ⟨ids.map (posDigit n),origins.map (movedDigit n v),files.map (pawnByte n dead),flagWord g n⟩

def Wire.fits (p : Wire) :=
  p.pos.length=32 ∧ p.moved.length=16 ∧ p.pawnTypes.length=8 ∧
    (∀ x ∈ p.pos, x < 256) ∧ (∀ x ∈ p.moved, x < 256) ∧
    (∀ x ∈ p.pawnTypes, x < 256) ∧ p.flags < 2^64

variable {r : Config} {n u : Node} {v w : Victim} {g h : Nat}
    {i j s t : Sq} {k z : Kind} {x : Nat} {dead other : Sq → Kind}

private theorem kind_bound (k : Kind) : pieceIndex k < 6 := by cases k <;> decide

private theorem kind_unique (eq : pieceIndex k=pieceIndex z) : k=z := by
  cases k <;> cases z <;> first | rfl | contradiction

private theorem type_bound (n : Node) (dead : Sq → Kind) (x : Nat) :
    pawnByte n dead x < 256 := by
  have a := kind_bound (kindAt n dead (x,1))
  have b := kind_bound (kindAt n dead (x,6))
  unfold pawnByte; omega

private theorem type_unique (eq : pawnByte n dead x=pawnByte u other x) :
    kindAt n dead (x,1)=kindAt u other (x,1) ∧ kindAt n dead (x,6)=kindAt u other (x,6) := by
  have a := kind_bound (kindAt n dead (x,1))
  have b := kind_bound (kindAt u other (x,1))
  unfold pawnByte at eq
  constructor <;> apply kind_unique <;> omega

private theorem digit_bound (n : Node) (i : Sq) : posDigit n i < 256 := by
  unfold posDigit
  cases e : locate n i with
  | none => decide
  | some s =>
    have a := square_index_bound (List.mem_of_find?_eq_some e)
    exact Nat.lt_trans a (by decide)

private theorem digit_unique (eq : posDigit n i=posDigit u i) : locate n i=locate u i := by
  unfold posDigit at eq
  cases a : locate n i <;> cases b : locate u i <;> simp [a,b] at eq ⊢
  · have z := square_index_bound (List.mem_of_find?_eq_some b); omega
  · have z := square_index_bound (List.mem_of_find?_eq_some a); omega
  · exact square_index_unique (List.mem_of_find?_eq_some a) (List.mem_of_find?_eq_some b) eq

theorem wire_fits (recn : Recorded r n v) (a : Within g n) (dead : Sq → Kind) :
    (packed g n v dead).fits := by
  simp only [Wire.fits,packed,List.length_map,List.mem_map]
  refine ⟨by decide,by decide,by decide,?_,?_,?_,flagBound recn a⟩
  · rintro _ ⟨i,_,rfl⟩; exact digit_bound n i
  · rintro _ ⟨i,_,rfl⟩
    have h := recn.budget i
    unfold movedDigit; split <;> omega
  · rintro _ ⟨x,_,rfl⟩; exact type_bound n dead x

private theorem located (atS : locate n i=some s) :
    ∃ c k, n.p.board s=some (c,k) ∧ (n.l s).origin=i := by
  have e := List.find?_some atS
  obtain ⟨h,same⟩ := (Bool.and_eq_true ..).mp e
  obtain ⟨⟨c,k⟩,occ⟩ := Option.isSome_iff_exists.mp h
  exact ⟨c,k,occ,of_decide_eq_true same⟩

private theorem cell_unique (recn : Recorded r n v) (recu : Recorded r u w)
    (pos : posDigit n i=posDigit u i)
    (money : i ∈ origins → movedDigit n v i=movedDigit u w i)
    (types : i.2=1 ∨ i.2=6 → kindAt n dead i=kindAt u other i) :
    cell r n i=cell r u i := by
  have same := digit_unique pos
  cases a : locate n i with
  | none => simp [cell,a,←same]
  | some s =>
    have b := same.symm.trans a
    obtain ⟨c,k,own,origin⟩ := located a
    obtain ⟨d,z,own',origin'⟩ := located b
    obtain ⟨_,home⟩ := origin_exists (recn.valid.path _ _ own)
    obtain ⟨_,home'⟩ := origin_exists (recu.valid.path _ _ own')
    rw [origin] at home
    rw [origin',home] at home'
    have side : c=d := (Prod.mk.inj (Option.some.inj home')).1
    subst d
    have tp : varied i k=varied i z := by
      unfold varied; split
      · rename_i rank
        simpa [kindAt,a,b,own,own'] using types rank
      · rfl
    have cash : tally r n s c=tally r u s c := by
      cases c with
      | false => simp [tally]
      | true =>
        have hi : i ∈ origins := origin ▸ in_origins recn.valid own
        have left := recn.charges s k own
        have right := recu.charges s z own'
        rw [origin] at left
        rw [origin'] at right
        rw [←left,←right]
        simpa [movedDigit,a,b] using money hi
    simp [cell,a,b,own,own',cash,tp]

theorem packed_key_equal (recn : Recorded r n v) (recu : Recorded r u w)
    (a : Within g n) (b : Within h u)
    (eq : packed g n v dead=packed h u w other) : g=h ∧ key r n=key r u := by
  simp only [packed,Wire.mk.injEq,List.map_inj_left] at eq
  obtain ⟨pos,money,types,flags⟩ := eq
  obtain ⟨gen,turn,rights,ep,wEq,aEq,pending,doomed,slack⟩ :=
    flagUnique recn recu a b flags
  have men : ids.map (cell r n) = ids.map (cell r u) := by
    apply List.map_congr_left
    intro i hi
    apply cell_unique (dead:=dead) (other:=other) recn recu (pos i hi) (money i)
    intro rank
    have file : i.1 ∈ files := by
      simp only [ids,origins,List.mem_append,List.mem_map] at hi
      rcases hi with ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩ <;> exact hx
    have tp := type_unique (types _ file)
    rcases i with ⟨x,y⟩
    simp only at rank tp
    rcases rank with rfl|rfl
    · exact tp.1
    · exact tp.2
  exact ⟨gen,by simp only [key,men,turn,rights,ep,wEq,aEq,pending,doomed,slack]⟩

theorem packed_answer (recn : Recorded r n v) (recu : Recorded r u w)
    (a : Within g n) (b : Within h u)
    (eq : packed g n v dead=packed h u w other) :
    g=h ∧ n.rank=u.rank ∧ (search r n).found=(search r u).found := by
  obtain ⟨gen,keq⟩ := packed_key_equal recn recu a b eq
  exact ⟨gen,(concrete_law r (fun _ => 0) 15).equal n u recn.toGood recu.toGood keq⟩

#print axioms wire_fits
#print axioms packed_key_equal
#print axioms packed_answer
end Chess.Cpp.MemoDFS
