import Stalemate.Generation.Branch.Witness
import Stalemate.Bounds.Travel.Route

/-!
A specification and reference implementation for the final history search.
A row may impose any test on the final position and its identity labels.
The additional numeric fields describe lower bounds on final scores in
the row. A failure of a score bound at an intermediate node is a proof
that the entire branch can be dropped. The list of rows is external.
-/
namespace Chess.Reconstruct
open Kind Ledger Branch

structure Row where
  test : Pos → Labels → Bool
  floors : List (Mode × Int)

def accepts (r : Row) (p : Pos) (l : Labels) : Bool :=
  r.test p l && r.floors.all fun f => decide (f.2 ≤ mass 5 f.1 p.board l)

def affordable (r : Row) (n : Nat) (p : Pos) (l : Labels) : Bool :=
  r.floors.all fun f => decide (f.2 ≤ mass 5 f.1 p.board l + budget f.1 (n/2) ((n+1)/2))

/-- A reference search. Every node has a finite set of represented moves.
    The search assumes that the final player is the normalized White side. -/
def scan (r : Row) : Nat → Pos → Labels → Bool
  | 0, p, l => p.turn && stale p && accepts r p l
  | n+1, p, l => affordable r (n+1) p l && squares.any fun s =>
    squares.any fun t => [queen,rook,bishop,knight].any fun z =>
      let m : Move := ⟨s,t,z⟩
      let k := Control.mover p m
      allowed p k m && scan r n (after p k m) (record 5 p l k m)

variable {p q : Pos} {l out : Labels} {ms : List Move} {r : Row}

theorem affordable_of_trace (tr : Trace 5 p l ms q out) (good : Valid 5 p.board l)
    (turn : q.turn=white) (goal : accepts r q out=true) :
    affordable r ms.length p l = true := by
  have suffix := (history tr good turn).2.2
  apply List.all_eq_true.mpr
  intro f hf
  exact decide_eq_true (Int.le_trans
    (of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true ..).mp goal).2 f hf)) (suffix f.1))

theorem scan_complete (tr : Trace 5 p l ms q out) (good : Valid 5 p.board l)
    (turn : q.turn=white) (st : stale q=true) (goal : accepts r q out=true) :
    scan r ms.length p l=true := by
  induction tr with
  | nil => simp [scan,turn,white,st,goal]
  | @cons p q l out m ms k ok rest ih =>
    have cost := affordable_of_trace (.cons ok rest) good turn goal
    have next := ih (valid_step good ok) turn st goal
    obtain ⟨s,t,z⟩ := m
    simp only [List.length_cons] at cost ⊢
    simp only [scan,cost,Bool.true_and,List.any_eq_true]
    simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
    have hs := (mem_squares s).mpr ok.1.1.1.1.1.1
    have ht := (mem_squares t).mpr ok.1.1.1.1.1.2
    have opts := ok.1.1.2
    have tag : z ∈ [queen,rook,bishop,knight] := by
      split at opts
      · cases z <;> simp_all
      · simp [of_decide_eq_true opts]
    refine ⟨s,hs,t,ht,z,tag,?_⟩
    have who : Control.mover p ⟨s,t,z⟩ = k := by
      have src : p.board s=some (p.turn,k) := ok.1.1.1.1.2
      simp [Control.mover,src]
    simp only [who,Bool.and_eq_true]
    exact ⟨by simpa only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] using ok,next⟩

theorem scan_sound {n : Nat} (yes : scan r n p l=true) :
    ∃ moves : List Move, ∃ z out, moves.length=n ∧ play p moves=some z ∧
      Trace 5 p l moves z out ∧ z.turn=white ∧ stale z=true ∧ accepts r z out=true := by
  induction n generalizing p l with
  | zero =>
    simp only [scan,Bool.and_eq_true] at yes
    exact ⟨[],p,l,rfl,rfl,.nil,yes.1.1,yes.1.2,yes.2⟩
  | succ n ih =>
    simp only [scan,List.any_eq_true,Bool.and_eq_true] at yes
    obtain ⟨s,_,t,_,z,_,ok,found⟩ := yes.2
    obtain ⟨tail,endP,y,len,run,tr,turn,st,accept⟩ := ih found
    let m : Move := ⟨s,t,z⟩
    have step : move? p m=some (after p (Control.mover p m) m) := step_iff.mpr ⟨_,ok,rfl⟩
    exact ⟨m::tail,endP,y,by simp [len],by rw [play,step]; exact run,.cons ok tr,turn,st,accept⟩

/-- Coverage is a separate premise. In particular this definition does not
    assume a binary or a file of rows is correct. -/
def Covers (rows : List Row) (W B : Nat) : Prop :=
  ∀ q l cs, EndpointCase W B q l cs → ∃ row ∈ rows, accepts row q l=true

def ruledOut (rows : List Row) (p : Pos) (n : Nat) : Bool :=
  rows.all fun r => !(scan r n p birth)

theorem project_actual {W B : Nat} (init : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (w : ms.length/2 ≤ W) (b : (ms.length+1)/2 ≤ B)
    (run : play p ms=some q) (turn : q.turn=white) (stuck : stale q=true) :
    ∃ tags mode, Trace 5 p birth ms q tags ∧ EndpointCase W B q tags mode := by
  obtain ⟨tags,tr⟩ := trace_of_play 5 birth run
  obtain ⟨mode,sh,long,rD⟩ := tr.from_start_detours init
  have upper := widen (normalized tr init len turn (by decide)) w b
  obtain ⟨lowerTags,tr',same⟩ := tr.agree (b:=3) (r:=birth) (fun s => ⟨rfl,rfl⟩)
  have lower := widen (normalized tr' init len turn (by decide)) w b
  have net := Int.le_trans (Defence.combined tr init (by decide)) (Int.ofNat_le.mpr b)
  have h := Endpoint.terminal init run turn stuck
  have cert := from_totals h upper lower same sh long rD net
  exact ⟨tags,mode,tr,assemble cert (Int.le_trans (defenders_total init run) (Int.ofNat_le.mpr b))⟩

theorem excluded {rows : List Row} {W B n : Nat}
    (init : p=start ∨ p=darkStart) (len : 2 ≤ n) (w : n/2 ≤ W) (b : (n+1)/2 ≤ B)
    (cover : Covers rows W B) (done : ruledOut rows p n=true) : ¬whiteStuck p n := by
  rintro ⟨ms,q,rfl,run,turn,st⟩
  obtain ⟨tags,mode,tr,c⟩ := project_actual init len w b run turn st
  obtain ⟨row,mem,goal⟩ := cover _ _ _ c
  have valid : Valid 5 p.board birth := by rcases init with rfl|rfl <;> exact initial_valid 5
  have no := List.all_eq_true.mp done row mem
  have yes := scan_complete tr valid turn st goal
  simp [yes] at no

def replayed (odd even : List Row) : Bool :=
  ruledOut odd darkStart 15 && ruledOut even start 16 &&
    ruledOut odd darkStart 17 && ruledOut even start 18

theorem suffices_for_nineteen {odd even : List Row}
    (a : Covers odd 8 9) (b : Covers even 9 9) (done : replayed odd even=true) :
    LeastStalemate 19 := by
  simp only [replayed,Bool.and_eq_true] at done
  apply window_normalized.mpr
  exact ⟨excluded (.inr rfl) (by decide) (by decide) (by decide) a done.1.1.1,
         excluded (.inl rfl) (by decide) (by decide) (by decide) b done.1.1.2,
         excluded (.inr rfl) (by decide) (by decide) (by decide) a done.1.2,
         excluded (.inl rfl) (by decide) (by decide) (by decide) b done.2⟩

#check suffices_for_nineteen
#print axioms scan_sound
#print axioms scan_complete
#print axioms suffices_for_nineteen
end Chess.Reconstruct
