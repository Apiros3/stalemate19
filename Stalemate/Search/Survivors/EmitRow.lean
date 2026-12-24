import Stalemate.Search.Survivors.SurvivorUsed
namespace Chess.Cpp.Survivor
open Ledger Generator.Cpp Reconstruct Groups Deaths
noncomputable section

def packMask (m : Mask) [DecidablePred m] := encode 64 fun i => decide (m (decodeSq i))

theorem pack_correct (m : Mask) [DecidablePred m] : MaskFor (maskList (packMask m)) m := by
  refine ⟨(bits_perm.nodup_iff.mpr squares_once).filter _,?_⟩
  intro t
  rw [maskList,List.mem_filter,mem_bits]
  by_cases hz : t ∈ squares
  · have hi := MemoDFS.square_index_bound hz
    have dec : decodeSq (index t) = t := by
      obtain ⟨x,y⟩ := (mem_squares _).mp hz
      apply Prod.ext <;> simp only [decodeSq,index] <;> omega
    simp [hz,packMask,read_encode,hi,dec]
  · simp [hz]

def cm : Option Bool → Int
  | none => 0
  | some true => 1
  | some false => 2

/-- flags, budget, two masks, pawn charges and the output of the used loop.
    At n=18 this is the original plans output. For n=17 the budget
    in column 17 is reduced by one. -/
def tailFields (n : Nat) (cs : Option Bool) (st : GState) (sub : List Sq)
    (u : Nat) : List Int :=
  [cm cs, (st.w:Int)-(18-(n:Int)), packMask (requested st sub), packMask (block st sub),
   st.d, (Generator.drops true (origins.map st.output):Int) - st.d, u]

def fields (n : Nat) (cs : Option Bool) (st : GState) (sub : List Sq) (u : Nat) : Raw :=
  (origins.map st.output ++ tailFields n cs st sub u).toArray

variable {q : Pos} {l : Labels} {cs : Option Bool} {ms : List Move}
    {n u : Nat} {st : GState} {sub : List Sq} {tables : Nat → Deaths.Table}

theorem tail_at (i : Nat) :
    getF (fields n cs st sub u) (16+i) = ((tailFields n cs st sub u)[i]?).getD (-1) := by
  rw [getF,fields,List.getElem?_toArray,List.getElem?_append_right]
  · simp [origins_length,Nat.add_sub_cancel_left]
  · simp [origins_length]

theorem printed (h : ThroughPlans q l cs st sub) (fee : (u:Int) ≤ surplus q l cs) :
    Printed n st sub cs q l (fields n cs st sub u) := by
  constructor
  · simp [fields,origins_length,tailFields]
  · rw [fields,List.toList_toArray,List.take_append_of_le_length]
    · rw [List.take_of_length_le,h.fields]
      · rfl
      · simp [origins_length]
    · simp [origins_length]
  · unfold modeOf
    rw [show 16=16+0 from rfl,tail_at]
    rcases cs with _|(_|_) <;> rfl
  · unfold pinList
    rw [show 18=16+2 from rfl,tail_at]
    simpa [tailFields] using pack_correct (requested st sub)
  · unfold blockList
    rw [show 19=16+3 from rfl,tail_at]
    simpa [tailFields] using pack_correct (block st sub)
  · rw [show 17=16+1 from rfl,tail_at]
    rfl
  · rw [show 22=16+6 from rfl,tail_at]
    change (u:Int) + _ ≤ _
    unfold surplus at fee
    omega

/-- Destinations checked in Test::run. Promotions are absent in dst. -/
def retainedDestination (q : Pos) (l : Labels) (a s : Sq) : Prop :=
  ∃ z, findWhite q l a = some (s,z) ∧ (a.2=1 → z=Kind.pawn)

structure InitialGuards (empty : Deaths.Table) (q : Pos) (l : Labels) : Prop where
  valid : ∀ a s, retainedDestination q l a s → index s < 64
  distinct : ∀ a b s, retainedDestination q l a s → retainedDestination q l b s → a=b
  short : ∀ a s, retainedDestination q l a s → empty.reach a s ≤ 9

theorem initial_guards {empty : Deaths.Table} (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (limit : ms.length ≤ n)
    (h : ThroughPlans q l cs st sub) (geo : PeelInput empty cs q l) :
    InitialGuards empty q l := by
  obtain ⟨rfl,geom,rule⟩ := geo
  have ag : Agrees (actual q l) q l := fun _ _ => rfl
  have chosenHome := chosen_home pl ag.ends geom rule
  have g : Valid 5 (startAt n).board birth := initial_valid 5
  have share : Shared (played empty empty.mode) (startAt n) birth := by
    have zero : played empty empty.mode=none := by unfold played; cases empty.mode <;> rfl
    rw [zero]; exact shared_start
  obtain ⟨valid,sh,track,_⟩ := end_track pl g pristine_start (.inr rfl)
    share (start_tracks geom g rfl) geom chosenHome
  have upper := (history pl.trace g h.actual.mate.whiteTurn).2.2 .labor
  have emp : mass 5 .labor (startAt n).board birth=0 := initial_mass 5 (by decide) .labor
  rw [emp,budget] at upper
  have cap : mass 5 .labor q.board l ≤ 9 := by omega
  constructor
  · rintro a s ⟨_,f,_⟩
    exact MemoDFS.square_index_bound (findWhite_info f).1
  · rintro a b s ⟨_,f,_⟩ ⟨_,g',_⟩
    exact (findWhite_info f).2.2.symm.trans (findWhite_info g').2.2
  · rintro a s ⟨z,f,plain⟩
    obtain ⟨hs,occ,rfl⟩ := findWhite_info f
    have maxPaid := paid_max valid cap hs occ
    have bounds := previous_bounds (pending:=none) valid (d:=empty) sh track occ
      (.inl rfl) rfl plain maxPaid
    omega

def emit (n : Nat) (tables : Nat → Deaths.Table) (q : Pos) (l : Labels)
    (cs : Option Bool) (st : GState) (sub : List Sq) :=
  fields n cs st sub (used tables cs q l st.w)

structure ReadyRow (n : Nat) (tables : Nat → Deaths.Table) (q : Pos) (l : Labels)
    (cs : Option Bool) (st : GState) (sub : List Sq) : Prop where
  gen : Generated n q l cs st sub
  initial : ∀ empty, PeelInput empty cs q l → InitialGuards empty q l
  success : test tables cs q l (used tables cs q l st.w)=true
  guards : PlanGuards q l st sub (used tables cs q l st.w)
  corrected : (used tables cs q l st.w:Int) ≤ (st.w:Int)-(18-(n:Int))
  spec : Printed n st sub cs q l (emit n tables q l cs st sub)

theorem produces (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (playOk : play (startAt n) ms=some q)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ n) (turn : q.turn=white)
    (mate : stale q=true) :
    ∃ s sub, Generated n q l cs s sub ∧
      ∀ ts : Nat → Deaths.Table, PeelInput (ts (realMask cs q l)) cs q l →
        ReadyRow n ts q l cs s sub := by
  obtain ⟨s,x,gen⟩ := generated size pl playOk len limit turn mate
  refine ⟨s,x,gen,?_⟩
  intro ts inputs
  obtain ⟨yes,_,fee,guards,shift⟩ := chosen size pl len limit gen.through inputs
  exact ⟨gen,fun _ i => initial_guards size pl limit gen.through i,yes,guards,
    shift,printed gen.through fee⟩

#print axioms produces
end
end Chess.Cpp.Survivor
