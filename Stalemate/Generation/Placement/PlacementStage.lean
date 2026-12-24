import Stalemate.Generation.Placement.PlacementGifts
import Stalemate.Generation.Branch.InitialNode
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

def missingPay (_ : Sq) (x : Int) := loss x
def dd (i : Sq) (x : Int) :=
  if 0≤x ∧ x<64 then minOffers i.1 (Keys.dest x).1 (Keys.dest x).2 else 0
def lowerPromo (_ : Sq) (x : Int) := if 64≤x ∧ (Keys.dest x).2<7 then 1 else 0
def pawnTime (i : Sq) (x : Int) := pawnPart i x + lowerPromo i x

abbrev Fee := Sq → Int → Nat
def pawnsDue (l : List Sq) := l.filter fun i => decide (i.2=1)
def officerDue (l : List Sq) := l.filter fun i => decide (i.2=0)
def due (q : Pos) (l : Labels) (n : Node q) (fee : Fee) :=
  account (field q l) fee (pawnsDue n.active)

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {i t : Sq} {z : Kind}

private theorem onlyOfficers (a : List Sq) (row : i.2=1) :
    officerDue (a.erase i) = officerDue a := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    by_cases eq : b=i
    · subst b; simp [officerDue,row]
    · rw [List.erase_cons_tail (by simpa using eq : ¬(b==i) = true)]
      simp only [officerDue,List.filter_cons] at ih ⊢
      rw [ih]

private theorem paid (f : Sq → Int) (fee : Fee) (a : List Sq) (row : i.2=1) (hi : i ∈ a) :
    account f fee (pawnsDue a) =
      account f fee (pawnsDue (a.erase i)) + fee i (f i) := by
  induction a with
  | nil => contradiction
  | cons b bs ih =>
    by_cases eq : b=i
    · subst b; simp [account,pawnsDue,row,Nat.add_comm]
    · rw [List.erase_cons_tail (by simpa using eq : ¬(b==i) = true)]
      have tail := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm eq))
      simp only [account,pawnsDue,List.filter_cons] at tail ⊢
      split <;> simp only [List.map_cons,List.sum_cons,tail,Nat.add_assoc]

structure Staged (q : Pos) (l : Labels) (cs : Option Bool) (n b : Node q) : Prop where
  faith : Faithful b l cs officerDistance 9
  act : b.active = officerDue n.active
  lost : b.lost = n.lost + due q l n missingPay
  gifts : b.offers = n.offers + due q l n dd
  time : b.spare + due q l n pawnTime = n.spare
  changed : ∀ t, b.view.occ t → n.view.occ t ∨ (t ∈ squares ∧ (l t).origin.2=1)
  /-- Placing a pawn or dropping an identity preserves decidability of occupancy. -/
  decided : ∀ t, n.view.occ t ∨ ¬n.view.occ t → b.view.occ t ∨ ¬b.view.occ t

private theorem transaction (g : Valid 5 q.board l) (ht : t ∈ squares)
    (here : q.board t=some (white,z)) (row : (l t).origin.2=1) (cs : Option Bool) :
    let i := (l t).origin
    let x := field q l i
    missingPay i x = 0 ∧ dd i x = sacrifices t i z ∧
    pawnTime i x = trip officerDistance cs t i z := by
  have small := (code ht row z).1
  have pos : 0≤encode (l t).origin t z := Int.ofNat_nonneg _
  intro i x
  simp only [x,i,encoded g ht here,missingPay,loss,dd,pawnTime,pawnPart,lowerPromo,
    Keys.dest_encode _ _ ht,sacrifices,trip,row,pos,if_true,show ¬(1:Nat)=0 by decide,if_false]
  by_cases eq : z=pawn
  · have low := small.mpr eq
    subst z; simp [low,show ¬64≤encode (l t).origin t pawn by omega]
  · have high := mt small.mp eq
    simp [high,show 64≤encode (l t).origin t z by omega,eq]

private theorem erase_shortens {a : List Sq} (hi : i ∈ a) :
    (a.erase i).length < a.length := by
  induction a with
  | nil => cases hi
  | cons j js ih =>
    by_cases eq : j=i
    · subst j; rw [List.erase_cons_head]; exact Nat.lt_succ_self _
    · rw [List.erase_cons_tail (by simpa using eq : ¬(j==i) = true)]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp hi).resolve_left (Ne.symm eq)))

theorem stage (f : Faithful n l cs officerDistance 9) (v : Real q l cs allDrops) :
    ∃ b, Staged q l cs n b := by
  suffices gen : ∀ fuel, n.active.length ≤ fuel → ∃ b, Staged q l cs n b from gen _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing n with
  | zero =>
    intro size
    have nil : n.active=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨n,f,by simp [nil,officerDue],by simp [due,nil,pawnsDue,account],
      by simp [due,nil,pawnsDue,account],by simp [due,nil,pawnsDue,account],(fun _ a => .inl a),fun _ h => h⟩
  | succ fuel ih =>
    intro size
    by_cases present : ∃ i ∈ n.active, i.2=1
    · obtain ⟨i,hi,row⟩ := present
      have bills (fee : Fee) := paid (field q l) fee n.active row hi
      have lossEq := bills missingPay
      have amount := bills dd
      have work := bills pawnTime
      have small : (n.active.erase i).length ≤ fuel :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (erase_shortens hi) size)
      letI : Decidable (Pending q l i) := by unfold Pending; infer_instance
      by_cases pending : Pending q l i
      · obtain ⟨t,ht,⟨z,here⟩,rfl⟩ := pending
        have free := (f.waiting t ht ⟨_,here⟩).mp hi
        obtain ⟨fits,next⟩ := f.put v.ok v.share officerDistance_admissible ht here free
        obtain ⟨b,faith,act,lost,gifts,time,changed,decided⟩ := ih next small
        obtain ⟨gone,offers,tripEq⟩ := transaction v.ok.valid ht here row cs
        simp only [Node.put,due,onlyOfficers _ row] at act lost gifts time
        refine ⟨b,faith,act,by unfold due; omega,by unfold due; omega,by unfold due; omega,?_,?_⟩
        · intro u h
          rcases changed u h with (old|atT)|out
          · exact .inl old
          · subst u; exact .inr ⟨ht,row⟩
          · exact .inr out
        · intro u known
          apply decided
          by_cases eq : u=t
          · exact .inl (.inr eq)
          · rcases known with old | free
            · exact .inl (.inl old)
            · exact .inr (fun h => free (h.resolve_right eq))
      · obtain ⟨b,faith,act,lost,gifts,time,changed,decided⟩ := ih (f.drop hi pending) small
        have gone : missingPay i (field q l i) = 1 := by rw [missing pending]; rfl
        have offers : dd i (field q l i) = 0 := by rw [missing pending]; rfl
        have tripEq : pawnTime i (field q l i) = 0 := by
          simp [pawnTime,pawnPart,lowerPromo,missing pending]
        simp only [Node.drop,due,onlyOfficers _ row] at act lost gifts time
        exact ⟨b,faith,act,by unfold due; omega,by unfold due; omega,by unfold due; omega,changed,decided⟩
    · have none : pawnsDue n.active=[] := by
        cases eq : pawnsDue n.active with
        | nil => rfl
        | cons i rest =>
          have mem : i ∈ pawnsDue n.active := by rw [eq]; exact List.mem_cons_self
          obtain ⟨hi,row⟩ := List.mem_filter.mp mem
          exact (present ⟨i,hi,of_decide_eq_true row⟩).elim
      have act : officerDue n.active=n.active := by
        apply List.filter_eq_self.mpr
        intro i hi; have le := (f.ids _ hi).2.1
        have ne : i.2≠1 := fun e => present ⟨i,hi,e⟩
        exact decide_eq_true (by omega)
      exact ⟨n,f,act.symm,by simp [due,none,account],by simp [due,none,account],
        by simp [due,none,account],(fun _ a => .inl a),fun _ h => h⟩

#print axioms stage
end
end Chess.Generator.Cpp
