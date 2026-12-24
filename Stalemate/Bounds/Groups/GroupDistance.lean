import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Groups.GroupLoss
import Stalemate.Search.Reference.SearchDistance
namespace Chess.Groups
open Kind Ledger Cpp

/-! Every missing piece which will be captured admits one of the search's
    travel allowances. The clock d counts charges to this identity alone. -/
inductive Access (pending : Option Bool) (p : Pos) (i s t : Sq) (z : Kind) (d : Nat) : Prop
  | direct (dist : distance z s t ≤ d)
  | promoted (pawnKind : z=pawn) (square : Sq) (on : square ∈ squares)
      (rank : square.2=7) (advance : distance pawn s square < d)
  | currentEP (pawnKind : z=pawn) (rank : t.2=2) (loc : s=(t.1,3))
      (turn : p.turn=black) (ep : p.ep=some t)
  | laterEP (pawnKind : z=pawn) (pay : 0<d) (rank : s.2=1) (loc : t=(s.1,s.2+1))
  | castle (sh : Bool) (plan : pending=some sh) (rookID : i=corner white sh)
      (credit : 0<d ∨ t=transit white sh)

variable {p q : Pos} {k z : Kind} {m : Move} {l out : Labels} {ms : List Move}
  {s i t : Sq} {b : Arrival} {tg : Targets} {pending : Option Bool} {d e : Nat}

theorem ep_after (ok : allowed p k m=true)
    (turn : (after p k m).turn=black) (ep : (after p k m).ep=some t) :
    k=pawn ∧ m.src.2=1 ∧ m.dst=(t.1,3) ∧ t=(m.src.1,m.src.2+1) := by
  have side : p.turn=white := by
    change (!p.turn)=black at turn
    cases h : p.turn <;> simp [h,black,white] at turn ⊢
  simp only [after] at ep
  split at ep
  · next info =>
    obtain ⟨rfl,tw⟩ := info
    have eq := Option.some.inj ep
    subst t
    simp only [allowed,Bool.and_eq_true] at ok
    have ps := ok.1.2
    simp only [pseudo,if_true,pawnOK,side,nextRank,white,home,front] at ps
    simp only [two,decide_eq_true_eq] at tw
    simp only [side,front,white,if_true,Prod.ext_iff,true_and]
    split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> arith
  · contradiction

theorem direct_ep (ok : allowed p k m=true) (side : p.turn=black)
    (ep : takeEP p k m=true) :
    m.dst.2=2 ∧ m.src.2=3 ∧ p.ep=some m.dst := by
  obtain ⟨rfl,active,_,ne,rank⟩ := of_decide_eq_true ep
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,if_true,pawnOK,if_neg ne,side,black,nextRank,Bool.false_eq_true,
    if_false,Bool.and_eq_true,decide_eq_true_eq] at ps
  simp [side,black] at rank
  exact ⟨by arith,rank,active⟩

theorem first_access (ok : allowed p k m=true) (side : p.turn=black)
    (hit : (arrival p l k m).hit=some i) (pending : Option Bool) (d : Nat) :
    ∃ s z, s ∈ squares ∧ p.board s=some (white,z) ∧ (l s).origin=i ∧
      Access pending p i s m.dst z d := by
  obtain ⟨z,occ,id⟩ := was_hit ok side hit
  by_cases ep : takeEP p k m=true
  · have h := ep_facts ok ep
    obtain ⟨r,t,active⟩ := direct_ep ok side ep
    simp only [victim,if_pos ep] at occ id
    have e := h.2.2.1
    rw [side] at e
    have zh := (Prod.mk.inj (Option.some.inj (occ.symm.trans e))).2
    exact ⟨_,_,h.2.2.2.1,occ,id,.currentEP zh r (by rw [t]) side active⟩
  · simp only [victim,if_neg ep] at occ id
    have hs := (side_data ok).2.1
    exact ⟨_,_,hs,occ,id,.direct (by rw [(distance_zero hs hs).mpr rfl]; arith)⟩

theorem prior_tag (ok : allowed p k m=true)
    (right : possibleCastle (after p k m) pending=true) {sh : Bool}
    (h : pending=some sh) : earlier p k m pending=some sh := by
  unfold earlier
  split
  · next cs => rw [castle_last ok cs.1 cs.2 right] at h; contradiction
  · exact h

theorem Access.stationary (ok : allowed p k m=true)
    (right : possibleCastle (after p k m) pending=true)
    (old : p.board s=some (white,z))
    (h : Access pending (after p k m) i s t z d) (more : d≤e) :
    Access (earlier p k m pending) p i s t z e := by
  cases h with
  | direct dist => exact .direct (by arith)
  | promoted pawn u hu rank paid => exact .promoted pawn u hu rank (by arith)
  | laterEP pawn pay rank loc => exact .laterEP pawn (by arith) rank loc
  | castle sh plan id credit => exact .castle sh (prior_tag ok right plan) id (credit.imp_left (by arith))
  | currentEP pawn rank loc turn ep =>
    obtain ⟨rfl,_,dst,_⟩ := ep_after ok turn ep
    have same : s=m.dst := loc.trans dst.symm
    have bottom : p.turn=white := by
      change (!p.turn)=black at turn
      cases w : p.turn <;> simp [w,black,white] at turn ⊢
    have land := ok
    simp only [allowed,Bool.and_eq_true] at land
    have good := land.1.1.1.2
    simp [canLand,←same,old,bottom] at good

theorem stays_pawn (ok : allowed p k m=true) (same : bornKind p k m=pawn) : k=pawn := by
  unfold bornKind at same
  split at same
  · next prom =>
    simp only [allowed,Bool.and_eq_true,prom,if_true,decide_eq_true_eq] at ok
    exact (ok.1.1.2.1 same).elim
  · exact same

theorem pawn_progresses (ok : allowed p pawn m=true) (side : p.turn=white) : m.src.2 < m.dst.2 := by
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,if_true,pawnOK,side,nextRank,white,home,front] at ps
  split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> arith

theorem Access.moving (ok : allowed p k m=true) (right : possibleCastle (after p k m) pending=true)
    (side : p.turn=white) (normal : isCastle k m ≠ true)
    (g : Valid 5 p.board l) (ht : t ∈ squares)
    (h : Access pending (after p k m) i m.dst t (bornKind p k m) d) :
    Access (earlier p k m pending) p i m.src t k (d+1) := by
  have ht' := (side_data ok).2.1
  cases h with
  | direct dist =>
    by_cases pawnNow : k=pawn
    · subst k
      by_cases prom : promotes p.turn pawn m.dst=true
      · have rank : m.dst.2=7 := by simpa [promotes,side,white,back] using prom
        have one := pawn_triangle ok side ht'
        rw [(distance_zero ht' ht').mpr rfl] at one
        by_cases eq : m.dst=t
        · rw [←eq]; exact .direct (by arith)
        · have paid : 0<d := by
            apply Decidable.byContradiction; intro h0
            exact eq ((distance_zero ht' ht).mp (by arith : distance (bornKind p pawn m) m.dst t=0))
          exact .promoted rfl m.dst ht' rank (by arith)
      · rw [bornKind,if_neg prom] at dist
        exact .direct (Nat.le_trans (pawn_triangle ok side ht) (by arith))
    · have straight : bornKind p k m=k := by simp [bornKind,promotes,pawnNow]
      rw [straight] at dist
      exact .direct (Nat.le_trans (officer_triangle (ordinary_step ok side pawnNow normal) ht) (by arith))
  | promoted pawn u hu rank pay =>
    obtain rfl := stays_pawn ok pawn
    have w := pawn_triangle ok side hu
    exact .promoted rfl u hu rank (by arith)
  | currentEP pawn rank loc turn ep =>
    obtain ⟨rfl,hr,_,place⟩ := ep_after ok turn ep
    exact .laterEP rfl (by arith) hr place
  | laterEP pawn pay rank loc =>
    obtain rfl := stays_pawn ok pawn
    have occ := (side_data ok).2.2
    rw [side] at occ
    have low := (journey_pawn_travel (g.path _ _ occ)).2.2.1
    have grow := pawn_progresses ok side
    exfalso; arith
  | castle sh plan id credit =>
    exact .castle sh (prior_tag ok right plan) id (.inl (by arith))

end Chess.Groups
