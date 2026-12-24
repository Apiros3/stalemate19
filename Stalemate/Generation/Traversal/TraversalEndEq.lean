import Stalemate.Constructive.Lists
import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Traversal.TraversalEnd
import Stalemate.Generation.Frames.FrameWalkEq

attribute [local simp high] List.finite_filter_eq_nil_iff
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Generator.Cpp BitSearch.Fast
open scoped Run
set_option maxHeartbeats 1200000
set_option maxRecDepth 28000
namespace QuickEnd

variable (f : Frame) (k t : Sq)

theorem moves_eq (z : Kind) : (moves z).run = area z := by
  cases z <;> simp only [moves,Victim.Exec.cache_eq]

theorem mobile_iff (z : Kind) : mobile f t z=true ↔ exposed f.x.s t z := by
  have h : Rep ((moves z).run t &&& (~~~f.occ)) (fun s => Nearby z t s ∧ ¬f.x.s.occ s) := by
    intro s hs
    rw [moves_eq,area,bit_and,Bool.and_eq_true,bit_clear hs,f.ro s hs,boardMask_eq _ hs,
      List.mem_filter,decide_eq_true_eq,and_iff_right hs]
  rw [mobile,decide_eq_true_eq,ne_eq,h.empty]
  unfold exposed
  constructor
  · intro no
    let bits := (moves z).run t &&& (~~~f.occ)
    have witness : ∃ u ∈ squares, bit bits (index u) = true := by
      apply Decidable.byContradiction
      intro empty
      exact no fun u hu ok => empty ⟨u,hu,(h u hu).mpr ok⟩
    obtain ⟨u,hu,on⟩ := witness
    exact ⟨u,hu,(h u hu).mp on⟩
  · rintro ⟨t,ht,h⟩ no;exact no t ht h

private theorem destination (c : Int) : Keys.dest c ∈ squares := by
  rw [mem_squares]
  simp only [Keys.dest,xy]
  arith

private theorem officers_on (i : Sq) : i∈officers ↔ i∈origins ∧ i.2=0 := by
  change i∈officers ↔ i∈officers++pawns ∧ i.2=0
  rw [List.mem_append]
  constructor
  · intro h
    refine ⟨.inl h,?_⟩
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;rfl
  · rintro ⟨h|h,k⟩
    · exact h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; contradiction

private theorem pawns_on (i : Sq) : i∈pawns ↔ i∈origins ∧ i.2=1 := by
  change i∈pawns ↔ i∈officers++pawns ∧ i.2=1
  rw [List.mem_append]
  constructor
  · intro h
    refine ⟨.inr h,?_⟩
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;rfl
  · rintro ⟨h|h,k⟩
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; contradiction
    · exact h

theorem off_iff : off f k=true ↔ officerChecks f.x k=true := by
  simp only [off,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,officers_on,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,decide_eq_true_eq,
    f.rm _ (destination _),mobile_iff,escapeRay_eq f.ro,officerChecks]
  constructor
  · rintro (zero|check) i hi rank pos m e
    · exact ((f.rm.empty.mp zero) _ (destination _) m).elim
    · exact (check i ⟨hi,rank⟩).resolve_left (fun n => n ⟨⟨pos,m⟩,e⟩)
  · intro check
    refine .inr ?_
    intro i hi
    by_cases p : 0≤f.x.s.output i ∧ f.x.s.maybe (Keys.dest (f.x.s.output i))
    · by_cases e : exposed f.x.s (Keys.dest (f.x.s.output i)) (baseKind i.1)
      · exact .inr (check _ hi.1 hi.2 p.1 p.2 e)
      · exact .inl (fun h => e h.2)
    · exact .inl (fun h => p h.1)

private theorem implication {p q : Prop} [Decidable p] : (p → q) ↔ (¬p ∨ q) := by
  constructor
  · intro h;by_cases yes : p
    · exact .inr (h yes)
    · exact .inl yes
  · intro h p;exact h.resolve_left (fun n => n p)

theorem prom_iff : prom f k (fields f)=true ↔ promoChecks f.x k=true := by
  simp only [prom,fields,List.all_map,Function.comp_def,List.all_eq_true,pawns_on,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,decide_eq_true_eq,
    mobile_iff,ignoredAt_eq f.ro,promoChecks]
  constructor
  · intro check i hi rank c e
    exact (check _ ⟨hi,rank⟩).resolve_left (fun n => n ⟨c,e⟩)
  · intro check i hi
    rw [←implication]
    exact fun h => check _ hi.1 hi.2 h.1 h.2

theorem pawn_iff : t ∈ ordinary (fields f) ↔ pawnOn f.x.s t := by
  simp only [ordinary,fields,List.mem_map,List.mem_filter,decide_eq_true_eq,pawns_on]
  constructor
  · rintro ⟨_,⟨⟨i,⟨hi,b⟩,rfl⟩,p,m⟩,rfl⟩
    exact ⟨i,⟨hi,p,rfl⟩,b,m⟩
  · rintro ⟨i,⟨hi,p,rfl⟩,b,m⟩
    exact ⟨_,⟨⟨i,⟨hi,b⟩,rfl⟩,p,m⟩,rfl⟩

abbrev ps := ordinary (fields f)
abbrev ts := fronts f (ps f)
abbrev opts := optional f k (ts f)

theorem top_iff : t∈ts f ↔ top f.x.s t := by
  simp only [ts,fronts,ps,List.mem_filter,decide_eq_true_eq,pawn_iff,top]

theorem opt_iff : t∈opts f k ↔ choice f.x.s k t := by
  simp only [opts,optional,List.mem_filter,decide_eq_true_eq,top_iff,Bool.and_eq_true,escapeRay_eq f.ro,choice,pot]
  constructor
  · rintro ⟨h,n,g⟩;exact ⟨h,⟨h.1,g⟩,n⟩
  · rintro ⟨h,⟨_,g⟩,n⟩; exact ⟨h,n,g⟩

theorem block_iff (s : List Sq) : t∈blockers (ts f) s ↔ block f.x.s s t := by
  simp only [blockers,List.mem_map,List.mem_filter,decide_eq_true_eq,top_iff,block,and_assoc]
  simp only [eq_comm]

theorem force_iff : t∈blockers (ts f) (opts f k) ↔ mustBlock f.x.s k t := by
  simp only [blockers,List.mem_map,List.mem_filter,decide_eq_true_eq,top_iff,opt_iff,mustBlock,and_assoc]
  simp only [eq_comm]

theorem compact_eq (l : List Sq) : compact l=squares.filter (fun t => decide (t∈l)) := by
  cases l <;> simp [compact]

theorem choose_eq : Endpos.subsets (compact (opts f k))=f.x.choices k := by
  rw [Run.choices,compact_eq]
  apply congrArg Endpos.subsets
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,opt_iff]

theorem safe_iff {p : Mask} [DecidablePred p] (ls : List Sq) (m : ∀ s, s ∈ ls ↔ p s) :
    safe f k (ps f) ls=true ↔ ∀ t∈squares, threats f.x.s p t → pot f.x.s k t := by
  rw [←pawnChecks_iff _ _ _ ‹DecidablePred p›]
  simp only [safe,pawnChecks,ps,List.all_eq_true,pawn_iff,mem_endpointPawns,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,m,escapeRay_eq f.ro]
  constructor
  · intro check t h danger; exact (check _ h).resolve_left (fun n => n danger)
  · intro check t h
    rw [←implication]
    exact check t h

theorem fits_iff (ls : List Sq) (m : ∀ t, t∈ls ↔ mustBlock f.x.s k t) :
    fits f ls=true ↔
      capD (mustBlock f.x.s k) + f.x.s.d + max 0 (f.x.s.losses-f.x.s.w) ≤ 9 ∧
      capD (mustBlock f.x.s k) + f.x.s.d + taxD (mustBlock f.x.s k) ≤ 9 := by
  have h : Rep (boardMask ls) (mustBlock f.x.s k) :=
    fun t ht => (boardMask_eq ls ht).trans (m t)
  have hc : (BitSearch.pop (boardMask ls &&& low):Int) = capD (mustBlock f.x.s k) :=
    (h.inter lower).card
  have ht : (BitSearch.pop (boardMask ls &&& taxed):Int) = taxD (mustBlock f.x.s k) :=
    (h.inter taxRep).card
  simp only [fits,decide_eq_true_eq,hc,ht]

theorem filter_eq :
    ((Endpos.subsets (compact (opts f k))).filter fun sub =>
      safe f k (ps f) (blockers (ts f) sub)) =
      ((f.x.choices k).filter fun ss => decide
      (∀ t ∈ squares, threats f.x.s (block f.x.s ss) t → pot f.x.s k t)) := by
  rw [choose_eq]
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact safe_iff f k _ (fun t => block_iff f t s)

theorem end_ok : f.x.endChecks k=true ↔
    (decide (f.x.s.losses < 9 ∧ f.x.s.losses + f.cap + f.x.s.d - f.x.s.w ≤ 9) && off f k)=true ∧
    prom f k (fields f)=true ∧
    (fits f (blockers (ts f) (opts f k)) && safe f k (ps f) (blockers (ts f) (opts f k)))=true := by
  simp only [Run.endChecks,decide_eq_true_eq,Bool.and_eq_true,Frame.cap_eq,off_iff,prom_iff,
    officerChecks_iff,promoChecks_iff,
    fits_iff f k _ (force_iff f k),safe_iff f k _ (force_iff f k)]
  constructor
  · rintro ⟨a,b,c,d,e,g,h⟩;exact ⟨⟨⟨a,b⟩,c⟩,d,⟨g,h⟩,e⟩
  · rintro ⟨⟨⟨a,b⟩,c⟩,d,⟨g,h⟩,e⟩;exact ⟨a,b,c,d,e,g,h⟩

theorem empty_opt (ls : List Sq)
    (h : safe f k (ps f) (blockers (ts f) ls)=true) :
    (if ls.isEmpty then [[]] else
        (Endpos.subsets (compact ls)).filter fun sub => safe f k (ps f) (blockers (ts f) sub)) =
        ((Endpos.subsets (compact ls)).filter fun sub => safe f k (ps f) (blockers (ts f) sub)) := by
  cases ls with
  | nil =>
    change [[]] = [([] : List Sq)].filter _
    rw [List.filter_cons,if_pos h];rfl
  | cons => rfl

end QuickEnd
open QuickEnd
theorem fastFrameEnd_eq (f : Frame) (k : Sq) :
    fastFrameEnd f k=endDirect f.terminal k := by
  rw [endDirect_eq,endList_eq,Frame.terminal_eq,Run.endpos,←filter_eq]
  unfold fastFrameEnd QuickEnd.after
  dsimp only
  split
  · next ok =>
    split
    · next valid =>
      split
      · next fit =>
        rw [if_pos ((end_ok f k).mpr ⟨ok,valid,fit⟩)]
        exact empty_opt f k _ (Bool.and_eq_true_iff.mp fit).2
      · next notFit => rw [if_neg (fun h => notFit ((end_ok f k).mp h).2.2)]
    · next bad => rw [if_neg (fun h => bad ((end_ok f k).mp h).2.1)]
  · next bad => rw [if_neg (fun h => bad ((end_ok f k).mp h).1)]
#print axioms fastFrameEnd_eq
end Chess.Generator.Scan.Rapid
