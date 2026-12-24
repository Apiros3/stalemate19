import Stalemate.Constructive.Lists
import Stalemate.Search.Reference.SearchOfferEvent
namespace Chess.Cpp
open Ledger Kind

variable {r : Config} {p q : Pos} {l out : Labels} {m : Move}
  {ms : List Move} {pending : Option Bool} {a s t : Sq} {j : Nat} {x : OfferKey}

private theorem pawn_segment (ok : allowed p pawn m=true) (side : p.turn=white)
    (upper : m.dst.2+deltaCoord m.dst.1 t.1 ≤ t.2) :
    m.src.2+deltaCoord m.src.1 t.1 ≤ t.2 ∧
      (Crosses m.src.1 j t.1 → (m.src.1≠m.dst.1 ∧ j=m.dst.1) ∨ Crosses m.dst.1 j t.1) := by
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,if_true,pawnOK,side,nextRank,home,front,white,one,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
  unfold deltaCoord at upper ⊢
  unfold Crosses
  split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> arith

/-- Follow the surviving pawn backwards. Its remaining horizontal distance
    cannot exceed its remaining rank advance. Every file it still needs
    to enter has a matching recorded capture somewhere in this suffix. -/
theorem Plans.pawn_offers (h : Plans pending p l ms q out) (g : Valid 5 p.board l)
    (target : r.tg a=some ⟨t,pawn⟩) (goal : findWhite q out a=some (t,pawn)) :
    ∃ s, findWhite p l a=some (s,pawn) ∧ s.2+deltaCoord s.1 t.1 ≤ t.2 ∧
      ∀ j, Crosses s.1 j t.1 → ∃ e ∈ offerEvents r p l ms, e.key=(a,j) ∧
        OfferAt r (a,j) e.kind e.square := by
  induction h with
  | nil =>
    exact ⟨t,goal,by simp [deltaCoord],fun j crossing => by unfold Crosses at crossing;arith⟩
  | @cons p q l out m ms k rem ok _ ih =>
    obtain ⟨s,found,upper,events⟩ := ih (valid_step g ok) goal
    obtain ⟨hs,occ,orig⟩ := findWhite_info found
    rw [offer_cons _ _ _ ok]
    rcases occupied_record (roof:=5) (l:=l) ok occ with
      ⟨old,_,_,tag⟩|⟨dst,unit,tag⟩|⟨_,_,unit,_⟩
    · rw [tag] at orig
      refine ⟨s,(findWhite_iff g).mpr ⟨hs,old,orig⟩,upper,?_⟩
      intro j need
      obtain ⟨e,mem,key,pay⟩ := events j need
      exact ⟨e,List.mem_append.mpr (.inr mem),key,pay⟩
    · have side : p.turn=white := (Prod.mk.inj unit).1.symm
      have new : bornKind p k m=pawn := (Prod.mk.inj unit).2.symm
      have pre : k=pawn := by
        by_cases pawnNow : k=pawn
        · exact pawnNow
        · simp [bornKind,promotes,pawnNow] at new
      subst k
      subst s
      rw [tag] at orig
      change (l m.src).origin=a at orig
      have own := (moveData ok).2.2.1
      rw [side] at own
      refine ⟨m.src,(findWhite_iff g).mpr ⟨(moveData ok).1,own,orig⟩,
        (pawn_segment (j:=0) ok side upper).1,?_⟩
      intro j need
      rcases (pawn_segment ok side upper).2 need with ⟨cross,rfl⟩|later
      · obtain ⟨e,mem,key,pay⟩ := capture_offer ok g side orig target cross upper
        exact ⟨e,List.mem_append.mpr (.inl mem),key,pay⟩
      · obtain ⟨e,mem,key,pay⟩ := events j later
        exact ⟨e,List.mem_append.mpr (.inr mem),key,pay⟩
    · simp at unit

theorem Plans.offer_event (h : Plans pending p l ms q out) (g : Valid 5 p.board l)
    (births : l=birth) (ends : EndsAt r.tg q out) (due : OfferDue r x) :
    ∃ e ∈ offerEvents r p l ms, e.key=x ∧ OfferAt r x e.kind e.square := by
  obtain ⟨ha,_,t,target,cross⟩ := due
  obtain ⟨s,found,_,events⟩ := h.pawn_offers g target (ends _ ha _ target)
  have start := (findWhite_info found).2.2
  rw [births] at start
  change s=x.1 at start
  subst s
  exact events x.2 cross

/-- Deleting the chosen record leaves a witness for every other key.
    Distinct file obligations cannot be funded by the same capture. -/
theorem distinct_offers {events : List OfferEvent} {keys : List OfferKey}
    (nd : keys.Nodup) (rate : OfferKey → Nat) (credit : OfferEvent → Nat)
    (each : ∀ x ∈ keys, ∃ e ∈ events, e.key=x ∧ rate x ≤ credit e) :
    Assign (keys.map rate) (events.map credit) := by
  induction keys generalizing events with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨e,mem,key,pay⟩ := each x (by simp)
    have perm := (List.finite_perm_cons_erase mem).map credit
    simp only [List.map_cons] at perm ⊢
    refine .use perm pay (ih rest ?_)
    intro y hy
    obtain ⟨f,chosen,label,cost⟩ := each y (List.mem_cons_of_mem _ hy)
    have diff : f≠e := by
      intro same
      rw [same,key] at label
      exact ne (label.symm ▸ hy)
    exact ⟨f,(List.finite_mem_erase_of_ne diff).mpr chosen,label,cost⟩

theorem offer_funded (h : Plans pending p l ms q out) (g : Valid 5 p.board l)
    (births : l=birth) (ends : EndsAt r.tg q out) {keys : List OfferKey}
    (nd : keys.Nodup) (due : ∀ x ∈ keys, OfferDue r x) (rate : OfferKey → Nat)
    (lower : ∀ x ∈ keys, ∀ k s, OfferAt r x k s → rate x ≤ r.pot.val k s) :
    ∃ supply : List Nat, (supply.sum:Int) ≤ offersValue r p l ms ∧ Assign (keys.map rate) supply := by
  refine ⟨(offerEvents r p l ms).map (OfferEvent.credit r),?_,distinct_offers nd rate _ ?_⟩
  · rw [offerEvents_sum];exact Int.le_refl _
  intro x hx
  obtain ⟨e,mem,key,pay⟩ := h.offer_event g births ends (due x hx)
  exact ⟨e,mem,key,lower _ hx _ _ pay⟩

#print axioms Plans.offer_event
#print axioms offer_funded
end Chess.Cpp
