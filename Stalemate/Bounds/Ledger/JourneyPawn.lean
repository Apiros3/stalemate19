import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Ledger.Ledger
import Stalemate.Generation.Pawns.PawnPath

/-!
Connect the identities and costs in the move ledger to the path lower
bounds. All paths come from actual permitted moves. En passant removes a
victim on rank index 4, while the moving pawn reaches index 5.
-/
namespace Chess.Ledger
open Kind PawnPath

variable {roof : Nat} {s : Sq} {l : Label} {p : Pos} {k : Kind} {m : Move}

private def Taken (roof : Nat) (s : Sq) (l : Label) : Prop :=
  l.origin.1 < 8 ∧ l.origin.2 = 1 ∧
  ∃ c o, Path (fun _ y => offered y) l.origin.1 s.1 s.2 l.paid c o o ∧
    (min 5 s.2 ≤ roof → roof ≤ 5 → l.gifts=o)

private theorem account (ok : allowed p pawn m = true) (turn : p.turn=white)
    (diag : m.src.1 ≠ m.dst.1) (sufficesRank : min 5 m.dst.2 ≤ roof) (cap : roof ≤ 5) :
    fee roof p pawn m = offered m.dst.2 := by
  simp only [allowed,Bool.and_eq_true] at ok
  have land := ok.1.1.1.2
  have ps : pawnOK p m = true := ok.1.2
  simp only [pawnOK,if_neg diag,Bool.and_eq_true,Bool.or_eq_true] at ps
  have paid : zone roof m.dst = offered m.dst.2 := by
    unfold zone offered
    split <;> split <;> arith
  rcases ps.2 with full|⟨ep,victim⟩
  · have notEP : takeEP p pawn m = false := by
      cases he : p.board m.dst with
      | none => simp [he] at full
      | some _ => simp [takeEP,he]
    cases he : p.board m.dst with
    | none => simp [he] at full
    | some val =>
      obtain ⟨d,t⟩ := val
      cases d
      · simp [fee,notEP,mark,he,paid]
      · simp [canLand,he,turn,white] at land
  · have src : m.src.2 = 4 := by
      simpa [turn,white] using (of_decide_eq_true ep).2.2.2.2
    have dst : m.dst.2 = 5 := by
      have r := ps.1.1
      simp [nextRank,turn,white,src] at r
      exact r.symm
    have empty := (of_decide_eq_true ep).2.2.1
    have victimHere := of_decide_eq_true victim
    have top : roof=5 := by arith
    simp only [fee,ep,if_true,mark,empty,victimHere,turn]
    simp [zone,offered,top,src,dst,white]

private theorem progresses (ok : allowed p pawn m = true) (turn : p.turn=white)
    (before : Taken roof m.src l) :
    Taken roof m.dst (l.add 1 (fee roof p pawn m)) := by
  obtain ⟨hx,hr,c,o,trail,old⟩ := before
  refine ⟨hx,hr,?_⟩
  have a := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at a
  have ps : pawnOK p m=true := a.1.2
  have col := a.1.1.1.1.1.2.1
  have row := a.1.1.1.1.1.2.2
  by_cases same : m.src.1=m.dst.1
  · have quiet : fee roof p pawn m = 0 := by
      have empty : p.board m.dst = none := by
        simp only [pawnOK,if_pos same,Bool.and_eq_true,decide_eq_true_eq] at ps
        exact ps.1
      simp [fee,mark,takeEP,empty,same]
    simp only [pawnOK,if_pos same,turn,white,front,home,nextRank,if_true,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
    refine ⟨c,o,?_,?_⟩
    · change Path _ _ _ _ (l.paid+1) _ _ _
      rw [←same]
      rcases ps.2 with r|⟨⟨r,_⟩,e⟩
      · rw [←r]; exact .push trail (by arith)
      · rw [r] at trail; rw [←e]; exact .double trail
    · intro lo hi
      have near : min 5 m.src.2 ≤ roof := by arith
      simp [Label.add,quiet,old near hi]
  · simp only [pawnOK,if_neg same,turn,white,nextRank,if_true,one,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
    have r := ps.1.1
    refine ⟨c+1,o+offered m.dst.2,?_,?_⟩
    · have taken := Path.capture (victim:=m.dst.2) trail (by arith) col ps.1.2 (.inl r.symm)
      rw [r] at taken
      exact taken
    · intro lo hi
      have near : min 5 m.src.2 ≤ roof := by arith
      simp [Label.add,account ok turn same lo hi,old near hi]

private theorem no_base_pawn (x : Nat) : baseKind x ≠ pawn := by
  unfold baseKind
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> decide

private theorem pawn_trace {u : Man} (h : Journey roof s u l) :
    u=(white,pawn) → Taken roof s l ∧ s.2 ≤ 6 := by
  induction h with
  | @initial s u home =>
    intro e
    subst u
    have pos : s.1 < 8 ∧ s.2=1 := by
      simp only [start] at home
      split at home
      · contradiction
      · split at home <;> simp_all [no_base_pawn,white,black]
    refine ⟨⟨pos.1,pos.2,0,0,?_,fun _ _ => rfl⟩,by arith⟩
    change Path _ s.1 s.1 s.2 0 0 0 0
    rw [pos.2]; exact .start pos.1
  | @moved p k m l prev ok ih =>
    intro eq
    simp only [Prod.mk.injEq] at eq
    have a := ok
    simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at a
    have no : promotes p.turn k m.dst ≠ true := by
      intro yes
      have h := a.1.1.2
      simp [yes] at eq h
      exact h.1 eq.2
    have hk : k=pawn := by simpa only [if_neg no] using eq.2
    subst k
    obtain ⟨trace,_⟩ := ih (Prod.ext eq.1 rfl)
    have ins := a.1.1.1.1.1.2.2
    simp [promotes,eq.1,white,back] at no
    exact ⟨progresses ok eq.1 trace,by arith⟩
  | joint => simp

theorem journey_pawn (h : Journey roof s (white,pawn) l)
    (enough : min 5 s.2 ≤ roof) (cap : roof ≤ 5) :
    l.origin.1 < 8 ∧ l.origin.2 = 1 ∧ s.2 ≤ 6 ∧
    ∃ c, Path (fun _ y => offered y) l.origin.1 s.1 s.2 l.paid c l.gifts l.gifts := by
  obtain ⟨⟨hx,hr,c,o,pr,paid⟩,last⟩ := pawn_trace h rfl
  exact ⟨hx,hr,last,c,by rw [paid enough cap]; exact pr⟩

theorem journey_pawn_bounds (h : Journey roof s (white,pawn) l)
    (enough : min 5 s.2 ≤ roof) (cap : roof ≤ 5) :
    dx l.origin.1 s.1 ≤ s.2-1 ∧ minMoves l.origin.1 s.1 s.2 ≤ l.paid ∧
    minOffers l.origin.1 s.1 s.2 ≤ l.gifts := by
  obtain ⟨_,_,_,_,path⟩ := journey_pawn h enough cap
  exact lower_bounds path

theorem journey_pawn_travel (h : Journey roof s (white,pawn) l) :
    l.origin.1 < 8 ∧ l.origin.2 = 1 ∧ 1 ≤ s.2 ∧ s.2 ≤ 6 ∧
      dx l.origin.1 s.1 ≤ s.2-1 ∧ minMoves l.origin.1 s.1 s.2 ≤ l.paid := by
  obtain ⟨⟨hx,hr,c,o,pr,_⟩,last⟩ := pawn_trace h rfl
  have lim := lower_bounds pr
  exact ⟨hx,hr,(invariants pr).2.1,last,lim.1,lim.2.1⟩

private theorem promotion_aux {u : Man} (h : Journey roof s u l) :
    l.origin.2=1 → u.1=white → u.2≠pawn → 5 + (if s.2 < 7 then 1 else 0) ≤ l.paid := by
  induction h with
  | @initial s u home =>
    intro orig _ ne
    change s.2 = 1 at orig
    simp [start,orig] at home
    rw [←home.2] at ne; exact (ne rfl).elim
  | @moved p k m l prev ok ih =>
    intro orig turn promoted
    change l.origin.2=1 at orig
    change p.turn=white at turn
    change (if promotes p.turn k m.dst then m.promote else k) ≠ pawn at promoted
    change 5 + (if m.dst.2 < 7 then 1 else 0) ≤ l.paid+1
    by_cases isP : k=pawn
    · subst k
      have rank : m.dst.2 = 7 := by
        by_cases e : m.dst.2=7
        · exact e
        · simp [promotes,turn,white,back,e] at promoted
      have trace := (pawn_trace prev (Prod.ext turn rfl)).1
      obtain ⟨_,_,_,_,pr,_⟩ := progresses ok turn trace
      rw [rank] at pr
      have n := PawnPath.promotion pr
      simpa only [rank, Nat.lt_irrefl,if_false,Nat.add_zero] using n
    · have earlier := ih orig turn isP
      split <;> arith
  | @joint c sh l prev ih =>
    intro orig turn _
    have prior := ih orig turn (by simp)
    simpa only [Label.add,transit,corner,Nat.add_zero] using prior

theorem journey_promotion (h : Journey roof s (white,k) l)
    (pawnOrigin : l.origin.2=1) (prom : k≠pawn) :
    5 + (if s.2 < 7 then 1 else 0) ≤ l.paid :=
  promotion_aux h pawnOrigin rfl prom

#print axioms journey_pawn
#print axioms journey_pawn_bounds
#print axioms journey_pawn_travel
#print axioms journey_promotion
end Chess.Ledger
