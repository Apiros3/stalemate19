import Stalemate.Constructive.Lists
import Stalemate.Generation.Placement.PlacementGuards

namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

def State.pick (s : State) := bitOrder.find? (fun t => decide (s.req t))
def State.finish (s : State) := s.act=[] ∨ s.w=0
instance State.decFinish (s : State) : Decidable s.finish := by unfold State.finish; infer_instance
def State.slack (s : State) : Int := s.w - max s.r (s.h + s.a - 9)
def State.drop (s : State) (i : Sq) : State :=
  {s with act := s.act.erase i, h := s.h+1, dst := fun j => if j=i then -1 else s.dst j}
def fare (cs : Option Bool) (i t : Sq) :=
  officerDistance (baseKind i.1) (refSquare cs i) t
def fill (occ : Mask) (t : Sq) : Mask := fun u => occ u ∨ u=t
def updateReq (occ req : Mask) (k t : Sq) (z : Kind) : Mask :=
  fun u => (req u ∧ u≠t) ∨
    (¬MayIgnore (fill occ t) k t z ∧ u ∈ squares ∧ Nearby z t u ∧ ¬fill occ t u)
instance decFill (p : Mask) [DecidablePred p] (t : Sq) :
    DecidablePred (fill p t) := fun _ => by unfold fill; infer_instance
instance decUpdate (p r : Mask) [DecidablePred p] [DecidablePred r] (k t : Sq) (z : Kind) :
    DecidablePred (updateReq p r k t z) := fun _ => by unfold updateReq; infer_instance


def State.put (s : State) (cs : Option Bool) (k i t : Sq) : State :=
  {s with
    occ := fill s.occ t
    req := updateReq s.occ s.req k t (baseKind i.1)
    maybe := fun u => s.maybe u ∨ (u=t ∧ MayIgnore (fill s.occ t) k t (baseKind i.1))
    caps := fun u => s.caps u ∧ u≠t
    occDec := inferInstance
    reqDec := inferInstance
    capsDec := fun _ => by infer_instance
    maybeDec := fun _ => by infer_instance
    act := s.act.erase i
    w := s.w - fare cs i t
    dst := fun j => if j=i then encode i t (baseKind i.1) else s.dst j}
def State.output (s : State) (j : Sq) := if j ∈ s.act then (-1:Int) else s.dst j

/- Success is existential: a derivation identifies a single branch through
   the depth-first loop. Each case includes all tests in pieces(). -/
inductive Pieces (cs : Option Bool) (k : Sq) (allDrops : Nat) : State → State → Prop where
  | stop {s : State} (last : s.finish) (no : ∀ t, ¬s.req t) : Pieces cs k allDrops s s
  | lost {s r : State} {i : Sq} (live : ¬s.finish) (cuts : Passes s allDrops)
      (no : s.pick=none) (head : s.act.head?=some i)
      (tail : Pieces cs k allDrops (s.drop i) r) : Pieces cs k allDrops s r
  | place {s r : State} {i t : Sq} (live : ¬s.finish) (cuts : Passes s allDrops)
      (slack : 0 ≤ s.slack) (active : i ∈ s.act)
      (order : (s.pick=none ∧ s.act.head?=some i) ∨ s.pick=some t)
      (square : t ∈ squares) (openT : ¬s.occ t) (away : t≠refSquare cs i)
      (afford : (fare cs i t : Int) ≤ min (s.w:Int) (s.slack+1))
      (next : (s.put cs k i t).r ≤ min ((s.w:Int)-fare cs i t) (s.a-1))
      (tail : Pieces cs k allDrops (s.put cs k i t) r) : Pieces cs k allDrops s r

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {s : State} {i t : Sq} {z : Kind}

theorem missing (absent : ¬Pending q l i) : field q l i = -1 := by
  unfold field; split
  · rfl
  · next a e =>
    have hs := List.mem_of_find?_eq_some e
    have found := List.find?_some e
    obtain ⟨same,own⟩ := of_decide_eq_true found
    cases row : q.board a with
    | none => simp [row] at own
    | some m =>
      obtain ⟨c,k⟩ := m
      have ht : c=white := by simpa [row] using own
      subst c; exact (absent ⟨a,hs,⟨k,row⟩,same⟩).elim

theorem Matches.drop (f : Matches l cs s n) (hi : i ∈ s.act) (absent : ¬Pending q l i) :
    Matches l cs (s.drop i) (n.drop i) := by
  have inN := f.act ▸ hi
  refine ⟨f.faithful.drop inN absent,f.occ,by simp [State.drop,Node.drop,f.act],
    by simp [State.drop,Node.drop,f.miss],f.money,f.gifts,
    fun _ h => f.officers _ (List.erase_subset h),f.required,f.possible,f.clean,?_,f.watched⟩
  intro j out; by_cases eq : j=i
  · subst j; simp [State.drop,missing absent]
  · simp only [State.drop,List.finite_mem_erase_of_ne eq,if_neg eq] at out ⊢
    exact f.assigned _ out

theorem Matches.partialOcc (f : Matches l cs s n) : Endpoint.Partial q s.occ := by
  rw [f.occ]; exact n.view.partialOcc

theorem Matches.put (f : Matches l cs s n) (v : Real q l cs allDrops)
    (ht : t ∈ squares) (here : q.board t=some (white,z)) (free : ¬s.occ t) :
    let i := (l t).origin
    let k := q.royal white
    i ∈ s.act ∧ t≠refSquare cs i ∧ fare cs i t ≤ s.w ∧
    Matches l cs (s.put cs k i t) (n.put cs officerDistance i ht here) := by
  intro i k
  have off : ¬n.view.occ t := by rw [←f.occ]; exact free
  have hi : i ∈ s.act := by rw [f.act]; exact (f.faithful.waiting t ht ⟨z,here⟩).mpr off
  have row : (l t).origin.2=0 := f.officers _ hi
  obtain ⟨aff,next⟩ := f.faithful.put v.ok v.share officerDistance_admissible ht here off
  have choice := f.faithful.legal_choice v.ok.valid ht here off
  rcases choice with ⟨_,kind,away,travel,sacr⟩|⟨e,_⟩|⟨e,_⟩
  all_goals try (exfalso; omega)
  have np := (officer_journey (v.ok.valid.path _ _ here) row).2.2.1
  have nk : z≠king := by
    intro eq; rw [eq] at here
    exact (f.faithful.ids _ ((f.faithful.waiting t ht ⟨_,here⟩).mpr off)).2.2
      (king_identity v.ok.valid here)
  have eq : fare cs i t = trip officerDistance cs t i z := by rw [travel,kind]; rfl
  have grow : Endpoint.Partial q (fill s.occ t) := by
    rintro u (old|rfl)
    · exact f.partialOcc _ old
    · exact ⟨_,here⟩
  refine ⟨hi,away,by rw [eq,f.money]; exact aff,next,
    by simp [State.put,Node.put,fill,add,f.occ]; rfl,by simp [State.put,Node.put,f.act],
    f.miss,by simp [State.put,Node.put,f.money,eq],
    by simp [State.put,Node.put,f.gifts,sacr,i],fun _ h => f.officers _ (List.erase_subset h),?_,?_,?_,?_,?_⟩
  · rintro u (⟨old,ne⟩|⟨no,hu,near,openU⟩)
    · obtain ⟨on,own,notIn⟩ := f.required u old
      exact ⟨on,own,not_or.mpr ⟨notIn,ne⟩⟩
    · have hz : q.board t = some (white,baseKind i.1) := kind ▸ here
      exact ⟨hu,v.mate.neighbor grow ht hu hz (kind ▸ np) (kind ▸ nk) no near,openU⟩
  · rintro u ⟨old,ne⟩
    obtain ⟨lo,out,board⟩ := f.possible u old
    exact ⟨lo,not_or.mpr ⟨out,ne⟩,board⟩
  · rintro (marked|⟨isK,_⟩)
    · exact f.clean marked
    · rw [←isK,v.mate.royals] at here
      exact nk (Prod.mk.inj (Option.some.inj here.symm)).2
  · intro j out
    by_cases ji : j=i
    · subst j; simp only [State.put,if_true,i,encoded v.ok.valid ht here,kind]
    · simp only [State.put,List.finite_mem_erase_of_ne ji,if_neg ji] at out ⊢
      exact f.assigned _ out
  · rintro u hu x there ro nonKing (old|isT)
    · rcases f.watched u hu x there ro nonKing old with maybe|cover
      · exact .inl (.inl maybe)
      right; intro a ha near
      rcases cover a ha near with done|must
      · exact .inl (.inl done)
      by_cases atT : a=t
      · exact .inl (.inr atT)
      · exact .inr (.inl ⟨must,atT⟩)
    · subst u
      have same := (Prod.mk.inj (Option.some.inj (there.symm.trans here))).2
      subst x
      by_cases pin : MayIgnore (fill s.occ t) k t (baseKind i.1)
      · exact .inl (.inr ⟨rfl,pin⟩)
      right; intro a ha near
      by_cases placed : fill s.occ t a
      · exact .inl placed
      · exact .inr (.inr ⟨pin,ha,kind ▸ near,placed⟩)

#print axioms Matches.put
end
end Chess.Generator.Cpp
