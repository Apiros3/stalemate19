import Stalemate.Chess.MirrorStart

/-! A move ledger attached to the actual legal board. Each occupied cell
    acquires an immutable origin. The moving king pays for castling.
    The counts are over survivors, not over complete piece histories. -/
namespace Chess.Ledger
open Kind

structure Label where
  origin : Sq
  paid : Nat
  gifts : Nat
  deriving DecidableEq

abbrev Labels := Sq → Label

def birth : Labels := fun s => ⟨s,0,0⟩

def Label.add (l : Label) (pay gift : Nat) : Label :=
  ⟨l.origin,l.paid+pay,l.gifts+gift⟩

/-- The two relevant choices of ceiling are 3 and 5, in zero-based notation.
    An opposing arrival in these ranks cannot be an unmoved home occupant. -/
def zone (roof : Nat) (s : Sq) : Nat := if 2 ≤ s.2 ∧ s.2 ≤ roof then 1 else 0

def mark (roof : Nat) (b : Board) (s : Sq) : Nat :=
  match b s with
  | some (false,_) => zone roof s
  | _ => 0

def fee (roof : Nat) (p : Pos) (k : Kind) (m : Move) : Nat :=
  mark roof p.board m.dst +
  if takeEP p k m then mark roof p.board (m.dst.1,m.src.2) else 0

def write (l : Labels) (s t : Sq) (pay gift : Nat) : Labels :=
  fun u => if u=t then (l s).add pay gift else l u

def record (roof : Nat) (p : Pos) (l : Labels) (k : Kind) (m : Move) : Labels :=
  let l' := write l m.src m.dst 1 (fee roof p k m)
  if isCastle k m then write l' (corner p.turn (short m)) (transit p.turn (short m)) 0 0 else l'

/-- A surviving identity carries a path of genuine moves. The boards that
    witness the individual steps are not required to be mutually consistent
    here. The history theorem supplies these paths from one common game. -/
inductive Journey (roof : Nat) : Sq → Man → Label → Prop where
  | initial {s : Sq} {u : Man} (home : start.board s = some u) :
      Journey roof s u (birth s)
  | moved {p : Pos} {k : Kind} {m : Move} {l : Label}
      (before : Journey roof m.src (p.turn,k) l) (ok : allowed p k m = true) :
      Journey roof m.dst (p.turn,if promotes p.turn k m.dst then m.promote else k)
        (l.add 1 (fee roof p k m))
  | joint {c sh : Bool} {l : Label}
      (before : Journey roof (corner c sh) (c,rook) l) :
      Journey roof (transit c sh) (c,rook) (l.add 0 0)

structure Valid (roof : Nat) (b : Board) (l : Labels) : Prop where
  path : ∀ s u, b s = some u → Journey roof s u (l s)
  distinct : ∀ s t u v, b s = some u → b t = some v → (l s).origin = (l t).origin → s=t

theorem initial_valid (roof : Nat) : Valid roof start.board birth :=
  ⟨fun _ _ occ => .initial occ,fun _ _ _ _ _ _ eq => eq⟩

theorem origin_exists {roof : Nat} {s : Sq} {c : Side} {k : Kind} {l : Label}
    (h : Journey roof s (c,k) l) : ∃ z, start.board l.origin = some (c,z) := by
  suffices general : ∀ (x : Sq) (u : Man) (a : Label), Journey roof x u a →
      ∃ z, start.board a.origin = some (u.1,z) from general _ _ _ h
  intro x u a p
  induction p with
  | initial home => exact ⟨_,home⟩
  | moved _ _ ih | joint _ ih => exact ih

theorem away_paid {roof : Nat} {s : Sq} {l : Label} {k : Kind}
    (h : Journey roof s (white,k) l) (away : 2 ≤ s.2) : 1 ≤ l.paid := by
  generalize e : (white,k) = u at h
  cases h with
  | initial home =>
    rw [←e] at home
    obtain ⟨x,r⟩ := s
    simp only at away
    have d : r = (r-2)+2 := by omega
    have ne : ¬ x ≥ 8 := by intro ge; simp [start,ge] at home
    rw [d] at home
    simp [start,ne,white,black] at home
    split at home <;> simp at home <;> omega
  | moved _ _ => simp [Label.add]
  | joint =>
    simp [transit,back] at away
    simp [white] at e; simp [←e.1] at away

theorem update_valid {roof : Nat} {b : Board} {l : Labels}
    {s t : Sq} {u v : Man} {pay gift : Nat}
    (good : Valid roof b l) (fromS : b s = some u)
    (path : Journey roof t v ((l s).add pay gift)) :
    Valid roof (shift b s t v) (write l s t pay gift) := by
  have inv (a : Sq) (z : Man) (occ : shift b s t v a = some z) (ne : a ≠ t) :
      a ≠ s ∧ b a = some z := by
    simp [shift,ne] at occ; exact occ
  constructor
  · intro a z occ
    by_cases eq : a=t
    · subst a
      simp [shift] at occ; subst z
      simpa [write] using path
    · simp only [write,if_neg eq]; exact good.path _ _ (inv a z occ eq).2
  · intro a d z w oa od tie
    by_cases ha : a=t
    · subst a
      by_cases hd : d=t
      · exact hd.symm
      · obtain ⟨ne,old⟩ := inv d w od hd
        simp [write,hd,Label.add] at tie
        exact (ne (good.distinct _ _ _ _ fromS old tie).symm).elim
    · obtain ⟨ne,old⟩ := inv a z oa ha
      by_cases hd : d=t
      · subst d
        simp [write,ha,Label.add] at tie
        exact (ne (good.distinct _ _ _ _ old fromS tie)).elim
      · simp [write,ha,hd] at tie
        exact good.distinct _ _ _ _ old (inv d w od hd).2 tie

theorem update_erase {roof : Nat} {b : Board} {l : Labels}
    (good : Valid roof b l) (s : Sq) : Valid roof (fun a => if a=s then none else b a) l := by
  have prev (a : Sq) (u : Man) (h : (if a=s then none else b a) = some u) : b a = some u := by
    split at h <;> first | contradiction | assumption
  exact ⟨fun _ _ o => good.path _ _ (prev _ _ o),
    fun _ _ _ _ x y => good.distinct _ _ _ _ (prev _ _ x) (prev _ _ y)⟩

theorem castle_info {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true)
    (cast : isCastle k m = true) :
    k=king ∧ m.src=(4,back p.turn) ∧ m.dst=(if short m then 6 else 2,back p.turn) ∧
    p.board (corner p.turn (short m)) = some (p.turn,rook) ∧
    p.board (transit p.turn (short m)) = none := by
  have hk := of_decide_eq_true ((Bool.and_eq_true ..).mp cast).1
  have c := ok
  simp only [allowed,Bool.and_eq_true] at c
  have ps := c.1.2
  have nk : k ≠ pawn := by rw [hk]; decide
  simp only [pseudo,if_neg nk,cast,if_true,castleOK,Bool.and_eq_true,decide_eq_true_eq] at ps
  obtain ⟨⟨⟨⟨⟨⟨src,dst⟩,_⟩,rookAt⟩,clearPath⟩,_⟩,_⟩ := ps
  refine ⟨hk,src,dst,rookAt,(clear_iff ..).mp clearPath _ ?_ ?_⟩
  · cases p.turn <;> cases short m <;> decide
  · rw [src]; cases p.turn <;> cases short m <;> decide

theorem valid_step {roof : Nat} {p : Pos} {l : Labels} {k : Kind} {m : Move}
    (good : Valid roof p.board l) (ok : allowed p k m = true) :
    Valid roof (after p k m).board (record roof p l k m) := by
  have a := ok
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at a
  have src := a.1.1.1.1.2
  have reg := update_valid good src (Journey.moved (good.path _ _ src) ok)
  simp only [after,record]
  by_cases cast : isCastle k m = true
  · simp only [cast,if_true]
    obtain ⟨_,s,t,old,_⟩ := castle_info ok cast
    let b := shift p.board m.src m.dst (p.turn, if promotes p.turn k m.dst then m.promote else k)
    have rookAt : b (corner p.turn (short m)) = some (p.turn,rook) := by
      have e : corner p.turn (short m) ≠ m.dst := by rw [t]; cases short m <;> simp [corner]
      have f : corner p.turn (short m) ≠ m.src := by rw [s]; cases short m <;> simp [corner]
      simp [b,shift,e,f,old]
    exact update_valid reg rookAt (Journey.joint (reg.path _ _ rookAt))
  · simp only [if_neg cast]
    split
    · exact update_erase reg _
    · exact reg
end Chess.Ledger
