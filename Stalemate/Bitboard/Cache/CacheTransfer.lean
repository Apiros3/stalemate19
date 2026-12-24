import Stalemate.Bitboard.Cache.BitMemoRender

/-! The verified search's actual recursive work and scan, with the real
    bitboard visit operation in place of MemoDFS.probe. Each child takes
    the updated victim ledger. Correctness concerns the search decision.
    Collisions and extra distinctions between dead pawns can change counts. -/
namespace BitSearch.Memo
open Chess Chess.Cpp Chess.Ledger Chess.Cpp.MemoDFS
set_option maxHeartbeats 700000

/-- A selector supplies the physical cache image for a play. -/
abbrev Selector := Node → Victim → BitSearch.Board

def Represents (r : Chess.Cpp.Config) (select : Selector) :=
  ∀ n v dep, Recorded r n v → MemoDFS.ready r n dep=true →
     ∃ dead, Encodes r (asFrame n (select n v)) n v dead

theorem reference (dead : Node → Victim → Sq → Kind) (r : Chess.Cpp.Config) :
    Represents r (fun n v => representation n v (dead n v)) :=
  fun _ _ _ recn rd => ⟨_,encode_ready recn rd _⟩

def check (r : Chess.Cpp.Config) (g : Geo) (select : Selector)
    (n : Node) (v : Victim) (dep : Nat) (t : Cache) :=
  if MemoDFS.ready r n dep then
    access g (asFrame n (select n v)) 0 t
  else ⟨0,0,t⟩

/-- Call the same inspect, children, scan and work as MemoDFS.dfs. -/
def runDFS (r : Chess.Cpp.Config) (g : Geo) (select : Selector) :
    Nat → Nat → Node → Victim → Cache → Result Entry
  | fuel,dep,n,v,ts =>
    let z := check r g select n v dep ts
    if z.status==3 then ⟨⟨false,1⟩,ts⟩ else
      match fuel with
      | 0 => work r n (fun _ t => ⟨⟨false,0⟩,t⟩) 0 z.tab
      | d+1 => work r n (fun m => runDFS r g select d (dep+1) (child r n m)
          (tick r n v (asKind n.p m.src) m)) (d+1) z.tab
termination_by fuel => fuel

def Answered (r : Chess.Cpp.Config) (ts : Cache) (result : Result Entry) (expected : Bool) :=
  result.ans.found=expected ∧ (expected=false → Preserves r ts result.cache)

variable {r : Chess.Cpp.Config} {g : Geo} {select : Selector}
    {n : Node} {v : Victim} {ts : Cache} {d dep : Nat}

theorem check_hit (sel : Represents r select) (recn : Recorded r n v)
    (rank : n.rank=d) (safe : SafeAt r d ts)
    (hit : ((check r g select n v dep ts).status==3)=true) :
    (solve r d n).found=false := by
  unfold check at hit
  split at hit
  · rename_i readyNow
    obtain ⟨_,rep⟩ := sel _ _ _ recn readyNow
    have h := no_false_hit rep (Nat.le_of_eq rank) safe (beq_iff_eq.mp hit)
    rwa [search,rank] at h
  · contradiction

theorem check_below (sel : Represents r select) (recn : Recorded r n v)
    (rank : n.rank=d+1) (safe : SafeAt r (d+1) ts) :
    SafeAt r d (check r g select n v dep ts).tab := by
  unfold check
  split
  · rename_i readyNow
    obtain ⟨_,rep⟩ := sel _ _ _ recn readyNow
    exact Memo.safe_below rep rank safe
  · exact safe.lower

theorem check_after {result : Result Entry} (sel : Represents r select)
    (recn : Recorded r n v) (rank : n.rank=d)
    (ok : Answered r (check r g select n v dep ts).tab result (solve r d n).found) :
    Answered r ts result (solve r d n).found := by
  refine ⟨ok.1,fun fail => ?_⟩
  have lost : (search r n).found=false := by rwa [search,rank]
  apply Preserves.trans _ (ok.2 fail)
  unfold check
  split
  · rename_i readyNow
    obtain ⟨_,rep⟩ := sel _ _ _ recn readyNow
    exact Memo.discharged rep lost
  · exact Preserves.refl r ts

private theorem scan_ok (next : Chess.Move → Cache → Result Entry) (ans : Chess.Move → Answer)
    (xs : List Chess.Move) (safe : SafeAt r d ts)
    (each : ∀ m ∈ xs, ∀ us, SafeAt r d us → Answered r us (next m us) (ans m).found) :
    Answered r ts (scan next xs ts) (Chess.Cpp.visit ans xs).found := by
  induction xs generalizing ts with
  | nil => exact ⟨rfl,fun _ => Preserves.refl _ _⟩
  | cons m ms ih =>
    have ⟨e,p⟩ := each m List.mem_cons_self ts safe
    rw [scan,Chess.Cpp.visit]
    dsimp only
    rw [e]
    cases h : (ans m).found with
    | true => exact ⟨e,p⟩
    | false =>
      have pre := p h
      have ⟨ok,more⟩ := ih (pre d safe) (fun x hx => each x (List.mem_cons_of_mem m hx))
      exact ⟨ok,fun fail => pre.trans (more fail)⟩

private theorem work_next (u : Chess.Move → Cache → Result Entry) (safe : SafeAt r d ts)
    (each : ∀ ex sp t, inspect r n=.branch ex sp t → ∀ m ∈ children r n ex sp t,
      ∀ us, SafeAt r d us → Answered r us (u m us) (solve r d (child r n m)).found) :
    Answered r ts (work r n u (d+1) ts) (solve r (d+1) n).found := by
  rw [solve.eq_1,work]
  cases e : inspect r n with
  | reject | success => exact ⟨rfl,fun _ => Preserves.refl _ _⟩
  | branch ex sp t =>
    have ok := scan_ok u (fun m => solve r d (child r n m))
      (children r n ex sp t) safe (each ex sp t e)
    exact ⟨ok.1,ok.2⟩

private theorem timed {ex sp : Nat} {t : Chess.Groups.Tests}
    (br : inspect r n=.branch ex sp t) : timeLeft n=true := by
  unfold inspect at br
  split at br <;> try contradiction
  dsimp only at br
  split at br <;> try contradiction
  split at br <;> try contradiction
  split at br <;> try contradiction
  split at br <;> first | assumption | contradiction

theorem runDFS_correct (sel : Represents r select) (king : r.tg (4,0) ≠ none)
    (recn : Recorded r n v) (rank : n.rank=d) (safe : SafeAt r d ts) (dep : Nat) :
    Answered r ts (runDFS r g select d dep n v ts) (solve r d n).found := by
  induction d generalizing dep ts n v with
  | zero =>
    rw [runDFS.eq_1]
    split
    · rename_i hit
      exact ⟨(check_hit sel recn rank safe hit).symm,fun _ => Preserves.refl _ _⟩
    · apply check_after sel recn rank
      rw [solve.eq_1,work]
      cases inspect r n <;> exact ⟨rfl,fun _ => Preserves.refl _ _⟩
  | succ d ih =>
    rw [runDFS.eq_2]
    split
    · rename_i hit
      exact ⟨(check_hit sel recn rank safe hit).symm,fun _ => Preserves.refl _ _⟩
    · apply check_after sel recn rank
      apply work_next _ (check_below sel recn rank safe)
      intro ex sp t br m mem us ok
      have eq := branch_rank br m
      exact ih (recn.step (child_allowed mem) king (timed br)) (by omega) ok _

def cachedSearch (g : Geo) (r : Chess.Cpp.Config) (dead : Node → Victim → Sq → Kind)
    (n : Node) (v : Victim) :=
  (runDFS r g (fun u w => representation u w (dead u w))
    n.rank 0 n v (Array.replicate 32768 none)).ans

theorem cached_decision (g : Geo) (king : r.tg (4,0) ≠ none)
    (dead : Node → Victim → Sq → Kind) (recn : Recorded r n v) :
    (cachedSearch g r dead n v).found=(search r n).found :=
  (runDFS_correct (g:=g) (reference dead r) king recn rfl safe_empty 0).1

theorem cached_initial (g : Geo) (king : r.tg (4,0) ≠ none)
    (dead : Node → Victim → Sq → Kind) (c : Side) {w a : Nat} (delta : Nat)
    (hw : w < 16) (ha : a < 16) :
    (cachedSearch g r dead (Chess.Cpp.root r c w a delta) (fun _ => 0)).found =
    (search r (Chess.Cpp.root r c w a delta)).found :=
  cached_decision g king dead (recorded_root r c delta hw ha)

#print axioms runDFS_correct
#print axioms cached_initial
end BitSearch.Memo
