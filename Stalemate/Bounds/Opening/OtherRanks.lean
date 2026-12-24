import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Opening.Targets
namespace Chess
open Kind

def Interior (p : Pos) := (p.royal white).2 = 0 → 0 < (p.royal white).1 ∧ (p.royal white).1 < 7

theorem interior_step {p q : Pos} {m : Move} (t : Tight p white)
    (step : move? p m = some q) : Interior q := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  unfold Interior
  simp only [after]
  split
  · rename_i wk
    simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
    have sr := ok.1.1.1.1.2
    have ps := ok.1.2
    have wk' := wk.1.symm
    have hk := wk.2
    subst k
    rw [wk'] at sr
    have atHome := t.unique m.src ((mem_squares _).mpr ok.1.1.1.1.1.1) king sr rfl
    simp only [pseudo,reduceCtorEq,if_false] at ps
    split at ps
    · simp only [castleOK,Bool.and_eq_true,decide_eq_true_eq] at ps
      rw [ps.1.1.1.1.1.2]
      cases short m <;> simp
    · simp [attacks,near,one,atHome] at ps; arith
  · rw [t.station]; simp

theorem interior_tight {p q : Pos} {ms : List Move} (h : Interior p)
    (run : play p ms = some q) (bound : readers q + ms.length ≤ readers p) : Interior q := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact h
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      have tail : readers r ≤ readers q + ms.length := losses run white
      have head : readers p ≤ readers r + 1 := one_loss step white
      simp only [List.length_cons] at bound
      apply ih _ run (by omega)
      have drop : readers r < readers p := by omega
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      unfold Interior; simp only [after]; split
      · rename_i wk
        have d := losing ok drop
        simp [←wk.1,wk.2,front,white] at d
        omega
      · exact h

theorem interior_one {p q : Pos} {ms : List Move} (t : Tight p white)
    (run : play p ms = some q) (bound : readers q + ms.length ≤ readers p + 1) : Interior q := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; unfold Interior; rw [t.station]; simp
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      have head : readers p ≤ readers r + 1 := one_loss step white
      simp only [List.length_cons] at bound
      by_cases drop : readers r < readers p
      · exact ih (tight_step t step drop) run (by omega)
      · exact interior_tight (interior_step t step) run (by omega)

theorem interior_many {q : Pos} (mate : stale q = true) (turn : q.turn=white)
    (occ : q.board (q.royal q.turn) = some (q.turn,king)) (many : 2 ≤ readers q) :
    Interior q := by
  unfold readers at many
  rw [←turn] at many
  generalize e : liveFiles q.board q.turn = l at many
  match l with
  | [] | [_] => simp at many
  | x::y::rest =>
    have sort := ordered q.board q.turn
    rw [e] at sort
    simp only [List.pairwise_cons,List.forall_mem_cons] at sort
    have xy : x < y := sort.1.1
    obtain ⟨hx,lx⟩ := live_mem.mp (show x ∈ liveFiles q.board q.turn by rw [e];simp)
    obtain ⟨hy,ly⟩ := live_mem.mp (show y ∈ liveFiles q.board q.turn by rw [e];simp)
    obtain ⟨a,pa⟩ := pinned mate hx lx
    obtain ⟨b,pb⟩ := pinned mate hy ly
    have sides := opposite hx hy lx ly xy pa pb occ
    rw [turn] at sides
    intro _; arith

/-- If the king is not on the pawn rank, each ready file must be
    explained by a separate slider outside the two pawn ranks and the
    far back rank. At a home king the near back rank is excluded too. -/
theorem remote_pin {q : Pos} {x : Nat} {a : Sq} (mate : stale q = true)
    (turn : q.turn=white) (h : Interior q) (off : (q.royal white).2 ≠ 1)
    (kingOcc : q.board (q.royal q.turn) = some (q.turn,king))
    (hx : x < 8) (live : ready q.board q.turn x = true) (pin : Pin q x a) :
    Remote a ∧ blackLine q a = true ∧ ((q.royal white).2=0 → a.2 ≠ 0) := by
  obtain ⟨d,z,occ,ne,slide⟩ := pin.2.1
  have db : d=black := by rw [turn] at ne; cases d <;> simp_all [white,black]
  have enemy := (line_iff q a).mpr ⟨z,db ▸ occ,slide⟩
  have far : (q.royal white).2 = 0 → a.2 ≠ 2 := by
    intro bk
    have bs : (q.royal q.turn).2 = back q.turn := by rw [turn]; exact bk
    have n := pin_far_any mate bs hx live pin
    rw [turn] at n; exact n
  have line := pin.2.2.1
  rw [turn] at line
  have file := ((mem_squares _).mp pin.1).1
  have notV : x ≠ (q.royal white).1 := by
    -- If a vertical line existed, advancing would still interpose.
    have kIn : q.board (q.royal q.turn) = some (q.turn,king) := by exact kingOcc
    rw [←turn]; exact pin_side hx pin live kIn
  refine ⟨⟨pin.1,?_⟩,enemy,?_⟩ <;> unfold Interior at h <;>
    simp only [between,mid,home,white,if_true,decide_eq_true_eq] at line notV far h off ⊢ <;>
    rcases line with g|g|g|g <;> arith

theorem select_marks {q : Pos} (mate : stale q = true)
    (turn : q.turn=white) (h : Interior q) (off : (q.royal white).2 ≠ 1)
    (occ : q.board (q.royal q.turn) = some (q.turn,king)) :
    ∃ ts, ts.Nodup ∧ (∀ a ∈ ts, Remote a) ∧
      ((q.royal white).2=0 → ∀ a ∈ ts, a.2 ≠ 0) ∧ readers q = marks q ts := by
  have bound := two_pins mate occ
  unfold readers; rw [←turn]
  generalize e : liveFiles q.board q.turn = l at bound ⊢
  have pick : ∀ x ∈ l, ∃ a, Pin q x a ∧ Remote a ∧ blackLine q a = true ∧
      ((q.royal white).2=0 → a.2 ≠ 0) := by
    intro x mem
    obtain ⟨hx,lx⟩ := live_mem.mp (show x ∈ liveFiles q.board q.turn by rw [e]; exact mem)
    obtain ⟨a,p⟩ := pinned mate hx lx
    exact ⟨a,p,remote_pin mate turn h off occ hx lx p⟩
  match l with
  | [] => exact ⟨[],by simp [marks]⟩
  | [x] =>
    obtain ⟨a,_,r,u,back⟩ := pick x (by simp)
    refine ⟨[a],by simp,by simp [r],?_,by simp [marks,u]⟩
    intro bk; rw [turn] at bk; simp [back bk]
  | [x,y] =>
    obtain ⟨a,pa,r,u,ba⟩ := pick x (by simp)
    obtain ⟨b,pb,s,v,bb⟩ := pick y (by simp)
    have sort := ordered q.board q.turn
    rw [e] at sort
    have xy : x < y := (List.pairwise_cons.mp sort).1 y (by simp)
    obtain ⟨hx,lx⟩ := live_mem.mp (show x ∈ liveFiles q.board q.turn by rw [e]; simp)
    obtain ⟨hy,ly⟩ := live_mem.mp (show y ∈ liveFiles q.board q.turn by rw [e]; simp)
    have ne := distinct pa pb (opposite hx hy lx ly xy pa pb occ)
    refine ⟨[a,b],by simp [ne],?_,?_,by simp [marks,u,v]⟩
    · simp [r,s]
    · intro bk; rw [turn] at bk; simp [ba bk, bb bk]
  | _::_::_::_ => simp at bound

theorem nonhorizontal {p q : Pos} {ms : List Move} (t : Tight p white)
    (clean : Clean p) (bc : BackClean p) (run : play p ms = some q)
    (len : ms.length=7) (live : 7 ≤ readers p)
    (turn : q.turn=white) (mate : stale q = true)
    (occ : q.board (q.royal q.turn) = some (q.turn,king))
    (off : (q.royal white).2 ≠ 1) :
    Clean q ∧ ∀ l rest s, ms=l++rest → play p l=some s → BackClean s := by
  have inside : Interior q := by
    by_cases n : 2 ≤ readers q
    · exact interior_many mate turn occ n
    · exact interior_one t run (by omega)
  obtain ⟨ts,nd,far,back,eq⟩ := select_marks mate turn inside off occ
  have zero : marks p ts = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply nil_of_no_members
    intro a mem
    obtain ⟨ha,here⟩ := List.mem_filter.mp mem
    obtain ⟨k,atA,slide⟩ := (line_iff ..).mp here
    obtain ⟨valid,no1,no2,no7⟩ := far _ ha
    rcases t.sliders _ valid black k atA (by decide) slide with r|r|r
    · exact no7 r
    · exact no1 r
    · exact no2 r
  obtain ⟨st,good⟩ := exact_marks nd far run (by omega) t.station t.unique (fun _ => ⟨clean,bc⟩)
  exact good (back (by rw [st]))
end Chess
