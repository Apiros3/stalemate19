import Stalemate.Bounds.Opening.NinePlies
import Stalemate.Bounds.Opening.Clean
namespace Chess
open Kind

def blackLine (p : Pos) (a : Sq) :=
  match p.board a with
  | some (false,rook) | some (false,bishop) | some (false,queen) => true
  | _ => false

theorem line_iff (p : Pos) (a : Sq) : blackLine p a = true ↔
    ∃ k, p.board a = some (black,k) ∧ (k=rook ∨ k=bishop ∨ k=queen) := by
  cases h : p.board a with
  | none => simp [blackLine,h]
  | some v => obtain ⟨c,k⟩ := v; cases c <;> cases k <;> simp [blackLine,h,black]

def Remote (a : Sq) := a ∈ squares ∧ a.2 ≠ 1 ∧ a.2 ≠ 2 ∧ a.2 ≠ 7
abbrev marks (p : Pos) (ts : List Sq) := (ts.filter (blackLine p)).length
abbrev readers (p : Pos) := (liveFiles p.board white).length

theorem count_mark {P Q : Sq → Bool} {l : List Sq} (nd : l.Nodup) (f : Sq)
    (h : ∀ x ∈ l, P x = true → x ≠ f → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length + (if f ∈ l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    have tail := ih nd' (fun x m => h x (by simp [m]))
    by_cases af : f=a
    · subst a
      cases p : P f <;> cases q : Q f <;> simp [p,q,out] at tail ⊢ <;> omega
    · have head : P a = true → Q a = true := fun hp => h a (by simp) hp (Ne.symm af)
      cases p : P a <;> cases q : Q a <;> simp [p,q,af] at head ⊢ <;> omega

theorem mark_step {p : Pos} {k : Kind} {m : Move} {ts : List Sq} (nd : ts.Nodup)
    (far : ∀ a ∈ ts, Remote a) :
    marks (after p k m) ts ≤ marks p ts +
      (if p.turn = black ∧ m.dst ∈ ts then 1 else 0) := by
  let f := if p.turn = black then m.dst else (0,7)
  have nmem : (0,7) ∉ ts := fun mem => (far _ mem).2.2.2 rfl
  have eq : (p.turn = black ∧ m.dst ∈ ts) ↔ f ∈ ts := by
    by_cases h : p.turn=black <;> simp [f,h,nmem]
  unfold marks
  simp only [eq]
  apply count_mark nd f
  intro a mem occ ne
  obtain ⟨z,atA,slide⟩ := (line_iff ..).mp occ
  rcases new_piece atA with old|⟨color,dst,_⟩|⟨color,rank,_⟩
  · exact (line_iff ..).mpr ⟨z,old,slide⟩
  · exact (ne (by simp [f,color.symm,dst])).elim
  · rw [←color] at rank
    exact ((far _ mem).2.2.2 rank).elim

theorem mark_budget {p q : Pos} {ms : List Move} {ts : List Sq} (nd : ts.Nodup)
    (far : ∀ a ∈ ts, Remote a) (run : play p ms = some q) :
    readers p + marks q ts ≤ readers q + marks p ts + ms.length := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; simp
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      have tail := ih run
      have head : readers p ≤ readers r + 1 := one_loss step white
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      have extra := mark_step (p:=p) (k:=k) (m:=m) nd far
      simp only [List.length_cons]
      split at extra
      · rename_i yes
        have no : readers p ≤ readers (after p k m) := by
          apply Nat.le_of_not_lt
          intro d
          have t := (drop_low ok d).2 yes.1
          have f := (far _ yes.2).2
          omega
        omega
      · omega

def BackClean (p : Pos) := ∀ x k, p.board (x,0) ≠ some (black,k)

theorem back_kept {p : Pos} {k : Kind} {m : Move} (h : BackClean p)
    (no : p.turn=black → m.dst.2 ≠ 0) : BackClean (after p k m) := by
  intro x z atA
  rcases new_piece atA with orig|⟨clr,e,_⟩|⟨clr,r,_⟩
  · exact h x z orig
  · exact no clr.symm (congrArg Prod.snd e.symm)
  · rw [←clr] at r; contradiction

theorem clean_stand {p : Pos} {m : Move} {k : Kind} (clean : Clean p)
    (ok : allowed p k m = true) (turn : p.turn=black) (dest : m.dst.2 ≠ 0) :
    Clean (after p k m) := clean_move clean ok dest (by simp [turn,black,white]) (by simp [turn,white,black])

/-- When each available ply must close a file or supply a missing
    pinner, every prefix respects both the king and the home rank. -/
theorem exact_marks {p q : Pos} {ms : List Move} {ts : List Sq} (nd : ts.Nodup)
    (far : ∀ a ∈ ts, Remote a) (run : play p ms = some q)
    (tight : readers q + marks p ts + ms.length ≤ readers p + marks q ts)
    (station : p.royal white = (4,0))
    (unique : ∀ a ∈ squares, ∀ k, p.board a = some (white,k) → k=king → a = (4,0))
    (cn : (∀ a ∈ ts, a.2 ≠ 0) → Clean p ∧ BackClean p) :
    q.royal white = (4,0) ∧ ((∀ a ∈ ts, a.2 ≠ 0) →
       Clean q ∧ ∀ l rest s, ms=l++rest → play p l=some s → BackClean s) := by
  induction ms generalizing p with
  | nil =>
    simp [play] at run; subst p
    refine ⟨station,fun no => ⟨(cn no).1,?_⟩⟩
    intro l rest s e g
    cases l <;> simp [play] at e g
    subst s; exact (cn no).2
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      have tail := mark_budget nd far run
      have head : readers p ≤ readers r+1 := one_loss step white
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      have extra := mark_step (p:=p) (k:=k) (m:=m) nd far
      simp only [List.length_cons] at tight
      have either : (readers (after p k m) < readers p ∧ ¬(p.turn=black ∧ m.dst ∈ ts)) ∨
          (readers p ≤ readers (after p k m) ∧ p.turn=black ∧ m.dst ∈ ts) := by
        split at extra
        · rename_i yes
          right; refine ⟨?_,yes⟩
          apply Nat.le_of_not_lt; intro d
          have t := (drop_low ok d).2 yes.1
          have f := (far _ yes.2).2
          omega
        · left; exact ⟨by omega,by assumption⟩
      have stay : ¬ (p.turn = white ∧ k=king) := by
        intro wk
        rcases either with ⟨drop,_⟩|⟨_,turn,_⟩
        · have low := king_rank ok unique wk
          have d := losing ok drop
          simp [wk.1,wk.2,white,front] at d; omega
        · simp [wk.1,white,black] at turn
      have loc : (after p k m).royal white = (4,0) := by
        change (if white=p.turn ∧ k=king then _ else _) = _
        exact (if_neg (fun g => stay ⟨g.1.symm,g.2⟩)).trans station
      have un : ∀ a ∈ squares, ∀ z, (after p k m).board a = some (white,z) → z=king → a=(4,0) := by
        intro a ha z occ hk
        subst z
        rcases new_piece occ with orig|⟨clr,_,hkind⟩|⟨_,_,bad⟩
        · exact unique a ha king orig rfl
        · simp only [allowed,Bool.and_eq_true] at ok
          have hp := ok.1.1.2
          split at hkind
          · rename_i yes; simp [yes,←hkind] at hp
          · exact (stay ⟨clr.symm,hkind.symm⟩).elim
        · contradiction
      have nt : readers q + marks (after p k m) ts + ms.length ≤ readers (after p k m) + marks q ts := by
        rcases either with ⟨_,no⟩|⟨_,yes⟩
        · rw [if_neg no] at extra; omega
        · rw [if_pos yes] at extra; omega
      have next : (∀ a ∈ ts, a.2 ≠ 0) → Clean (after p k m) ∧ BackClean (after p k m) := by
        intro no
        rcases either with ⟨drop,_⟩|⟨_,turn,mem⟩
        · refine ⟨clean_step (cn no).1 ok drop, back_kept (cn no).2 ?_⟩
          intro t; have := (drop_low ok drop).2 t; omega
        · exact ⟨clean_stand (cn no).1 ok turn (no _ mem),back_kept (cn no).2 (fun _ => no _ mem)⟩
      obtain ⟨atHome,pr⟩ := ih run nt loc un next
      refine ⟨atHome,fun no => ⟨(pr no).1,?_⟩⟩
      intro l rest s e g
      cases l with
      | nil => simp [play] at g; subst s; exact (cn no).2
      | cons f fs =>
        simp only [List.cons_append,List.cons.injEq] at e
        rw [← e.1,play,step] at g
        exact (pr no).2 fs rest s e.2 g
end Chess
