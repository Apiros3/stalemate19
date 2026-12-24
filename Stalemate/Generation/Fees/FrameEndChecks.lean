import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Frames.FrameOffer
/-! Test each request at the destination of the issuing origin. Build the
    lists of endpoint pawns and their fronts once. The order of choices
    remains the order of squares, including when several identities have
    the same destination in an arbitrary input. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open scoped Run Geo
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

variable (x : Run) (k t : Sq)

private theorem dest_on (c : Int) : Keys.dest c∈squares := by
  rw [mem_squares]
  simp only [Keys.dest,xy]
  arith

def officerChecks :=
  origins.all fun i =>
    let c := x.s.output i
    let a := Keys.dest c
    decide (i.2=0 → 0≤c → x.s.maybe a → exposed x.s a (baseKind i.1) → Endpoint.Screen x.s.occ k a)

def promoChecks :=
  origins.all fun i =>
    let c := x.s.output i
    let a := Keys.dest c
    let z := Keys.piece i c
    decide (i.2=1 → 64≤c → exposed x.s a z → MayIgnore x.s.occ k a z)

theorem officerChecks_iff : officerChecks x k=true ↔
    ∀ a ∈ squares, askOfficer x.s a → Endpoint.Screen x.s.occ k a := by
  simp only [officerChecks,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro f a _ ⟨i,⟨hi,c,rfl⟩,rank,maybe,exp⟩
    exact f i hi rank c maybe exp
  · intro f i hi rank c maybe exp
    exact f _ (dest_on _) ⟨i,⟨hi,c,rfl⟩,rank,maybe,exp⟩

theorem promoChecks_iff : promoChecks x k=true ↔
    ∀ a ∈ squares, ∀ z ∈ Run.kinds, askPromo x.s a z → MayIgnore x.s.occ k a z := by
  simp only [promoChecks,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro f a _ z _ ⟨i,⟨hi,_,rfl⟩,rank,c,rfl,exp⟩
    exact f i hi rank c exp
  · intro f i hi rank c exp
    exact f _ (dest_on _) _ (Run.all_kinds _) ⟨i,⟨hi,by arith,rfl⟩,rank,c,rfl,exp⟩

@[noinline] def endpointPawns : List Sq :=
  (origins.filter fun i =>
    let c := x.s.output i
    decide (i.2=1 ∧ 0≤c ∧ c<64)).map x.loc

theorem mem_endpointPawns : t∈endpointPawns x ↔ pawnOn x.s t := by
  simp only [endpointPawns,List.mem_map,List.mem_filter,decide_eq_true_eq,Run.loc]
  constructor
  · rintro ⟨i,⟨hi,rank,c,m⟩,rfl⟩
    exact ⟨i,⟨hi,c,rfl⟩,rank,m⟩
  · rintro ⟨i,⟨hi,c,rfl⟩,rank,m⟩
    exact ⟨i,⟨hi,rank,c,m⟩,rfl⟩

def tops : List Sq := (endpointPawns x).filter fun u => decide (¬x.s.occ (ahead u))

theorem mem_tops : t∈tops x ↔ top x.s t := by
  simp only [tops,List.mem_filter,mem_endpointPawns,decide_eq_true_eq,top]

@[noinline] def blockList (x : Run) (sub : List Sq) :=
  ((tops x).filter fun t => decide (t∉sub)).map ahead

theorem mem_blockList (x : Run) (sub : List Sq) (s : Sq) :
    s∈blockList x sub ↔ block x.s sub s := by
  simp only [blockList,List.mem_map,List.mem_filter,decide_eq_true_eq,mem_tops,block,and_assoc]
  simp only [eq_comm]

@[noinline] def directBlock (x : Run) (sub : List Sq) : PredBank (block x.s sub) :=
  let ls := blockList x sub
  ⟨fun s => decidable_of_iff (s∈ls) (mem_blockList x sub s)⟩

private def candidatesAt :=
  (tops x).filter fun s => decide (s.1≠k.1 ∧ Endpoint.Screen x.s.occ k s)

private theorem mem_candidatesAt : t∈candidatesAt x k ↔ choice x.s k t := by
  simp only [candidatesAt,List.mem_filter,decide_eq_true_eq,mem_tops,choice,pot]
  constructor
  · rintro ⟨p,ne,a⟩;exact ⟨p,⟨p.1,a⟩,ne⟩
  · rintro ⟨p,⟨_,a⟩,ne⟩;exact ⟨p,ne,a⟩

private def mandatoryList :=
  let optional := candidatesAt x k
  ((tops x).filter fun s => decide (s∉optional)).map ahead

private theorem mem_mandatoryList : t∈mandatoryList x k ↔ mustBlock x.s k t := by
  simp only [mandatoryList,List.mem_map,List.mem_filter,decide_eq_true_eq,mem_tops,
      mem_candidatesAt,mustBlock,and_assoc]
  simp only [eq_comm]

@[noinline] def directMust : PredBank (mustBlock x.s k) :=
  let ss := mandatoryList x k
  ⟨fun s => decidable_of_iff (s∈ss) (mem_mandatoryList x k s)⟩

def directChoices :=
  let candidates := candidatesAt x k
  Endpos.subsets (squares.filter fun t => decide (t∈candidates))

theorem directChoices_eq : directChoices x k=x.choices k := by
  apply congrArg Endpos.subsets
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,mem_candidatesAt]


@[noinline] def pawnChecks (p : Mask) (db : DecidablePred p) :=
  letI := db
  (endpointPawns x).all fun t =>
    decide ((p (t.1+1,t.2+1) ∨ (0<t.1 ∧ p (t.1-1,t.2+1))) → Endpoint.Screen x.s.occ k t)

private theorem threats_iff (p : Mask) (pw : pawnOn x.s t) :
    threats x.s p t ↔ p (t.1+1,t.2+1) ∨ (0<t.1 ∧ p (t.1-1,t.2+1)) := by
  constructor
  · rintro ⟨_,⟨a,b⟩,on,hb,eq⟩
    dsimp only at hb
    subst b
    simp [Chess.one] at eq
    rcases eq with rfl|left
    · exact .inl on
    · exact .inr ⟨by arith,by rw [show t.1-1=a by arith];exact on⟩
  · intro danger
    refine ⟨pw,?_⟩
    rcases danger with on|⟨pos,on⟩
    · exact ⟨_,on,rfl,by simp [Chess.one]⟩
    · exact ⟨_,on,rfl,by simp [Chess.one];arith⟩

theorem pawnChecks_iff (p : Mask) (db : DecidablePred p) : pawnChecks x k p db=true ↔
    ∀ t ∈ squares, threats x.s p t → pot x.s k t := by
  simp only [pawnChecks,List.all_eq_true,mem_endpointPawns,decide_eq_true_eq]
  constructor
  · intro check t _ danger
    exact ⟨danger.1,check t danger.1 ((threats_iff x t p danger.1).mp danger)⟩
  · intro check t pw danger
    have on : t∈squares := by
      obtain ⟨i,⟨_,_,rfl⟩,_⟩ := pw
      exact dest_on _
    exact (check t on ((threats_iff x t p pw).mpr danger)).2

def finishDirect (db : DecidablePred (mustBlock x.s k)) : Bool :=
  letI := db
  decide (x.s.losses < 9 ∧ x.s.losses + capD x.s.caps + x.s.d - x.s.w ≤ 9 ∧
    officerChecks x k=true ∧ promoChecks x k=true ∧
    pawnChecks x k (mustBlock x.s k) db=true ∧
    capD (mustBlock x.s k) + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9 ∧
    capD (mustBlock x.s k) + x.s.d + taxD (mustBlock x.s k) ≤ 9)

theorem finishDirect_eq (db : DecidablePred (mustBlock x.s k)) :
    finishDirect x k db=finishTest x k db := by
  apply Bool.eq_iff_iff.mpr
  simp only [finishDirect,finishTest,decide_eq_true_eq,officerChecks_iff,promoChecks_iff,pawnChecks_iff]

@[noinline] def endDirect :=
  if finishDirect x k (directMust x k).read then
    (directChoices x k).filter fun ss => pawnChecks x k (block x.s ss) (directBlock x ss).read
  else []

theorem endDirect_eq : endDirect x k=endList x k := by
  rw [endDirect,finishDirect_eq,finishTest_eq,directChoices_eq,endList_eq,Run.endpos]
  split
  · apply List.filter_congr
    intro s _
    apply Bool.eq_iff_iff.mpr
    simp only [pawnChecks_iff,decide_eq_true_eq]
  · rfl

#print axioms finishDirect_eq
#print axioms endDirect_eq
#print axioms directChoices_eq
end Chess.Generator.Scan.Rapid
