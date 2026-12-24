import Stalemate.Chess.Window
import Stalemate.Generation.Branch.BranchPath
import Stalemate.Generation.Branch.Pruning
import Stalemate.Generation.Branch.InitialNode
import Stalemate.Bounds.Ledger.JourneyLoops
import Stalemate.Generation.Endpoint.MobCoverage
import Stalemate.Bounds.Ledger.DefenderPrice

/-! A chess-to-search theorem. The predicate below does not require the
    endpoint to be a stalemate or the game to reach it. It retains origin
    and accounting witnesses and a path through the short search.
    It also includes several necessary tests of the larger program. -/
namespace Chess.Branch
open Ledger Endpoint Kind
noncomputable section

def Defended (q : Pos) : Prop :=
  ∀ t ∈ squares, t ≠ q.royal white → Near (q.royal white) t → ¬Friendly q t →
    ∃ a ∈ squares, ∃ z, a ≠ t ∧ a ≠ q.royal white ∧ q.board a = some (black,z) ∧
      ¬Unscreenable z a (q.royal white) ∧ ∀ occ, ObstacleMask q occ →
        attacks (maskBoard occ) black z a t = true

structure EndpointCase (W B : Nat) (q : Pos) (l : Labels) (cs : Option Bool) : Prop where
  kingOn : q.royal white ∈ squares
  kingHere : q.board (q.royal white)=some (white,king)
  kingId : (l (q.royal white)).origin=(4,0)
  prices : Bounds 5 q.board l W B
  common : Shared cs q l
  pawnBudget : FileScan.partition q.board l ≤ W
  defenderBudget : total (priceAt q) ≤ (B:Int)
  net : total (priceAt q) + total (Defence.retained q l) ≤ (B:Int)
  guarded : Defended q
  kingBudget : trip officerDistance cs (q.royal white) (4,0) king ≤ W
  seeded : Faithful (seedNode q l cs officerDistance W) l cs officerDistance W
  descent : ∃ k ≤ 15, Trail cs officerDistance l
    (fun n => Faithful n l cs officerDistance W ∧ Guards n l cs B)
    (seedNode q l cs officerDistance W) k

def Survivor (W B : Nat) := ∃ q l cs, EndpointCase W B q l cs

theorem assemble {q : Pos} {l : Labels} {cs : Option Bool} {W B : Nat}
    (cert : Certified q l cs W B) (defenders : total (priceAt q) ≤ (B:Int)) :
    EndpointCase W B q l cs := by
  have h := cert.terminal
  have g := cert.high.valid
  have root := seed_faithful cert.high h cert.shared officerDistance_admissible
  have price := root.price
  have direct := seed_price (cs:=cs) g h officerDistance_admissible
  change total (costAt (seed q l cs) l cs officerDistance) + _ = _ at price
  rw [direct] at price
  have labor := cert.high.limit .labor
  simp only [initial,saving,budget] at labor
  have file := (FileScan.limits g).1
  refine ⟨h.bounds white,h.royals white,royal_origin g h,cert.high,cert.shared,
    by unfold FileScan.partition; omega,defenders,cert.net,fun _ ht ne adj no => h.mob_source ht ne adj no,
    by omega,root,?_⟩
  obtain ⟨k,le,path⟩ := root.path h cert.high cert.shared officerDistance_admissible
    (gate:=fun n => Faithful n l cs officerDistance W ∧ Guards n l cs B)
    (fun n f => ⟨f,cert.every n f⟩)
  have books := root.books
  have piece := positive (h.bounds white) (seed_king (l:=l) (cs:=cs) h)
  change 1 ≤ count (seedNode q l cs officerDistance W).view.occ at piece
  exact ⟨k,by omega,path⟩

theorem project {p q : Pos} {ms : List Move} {W B : Nat}
    (init : p=start ∨ p=darkStart) (len : 2 ≤ ms.length)
    (w : ms.length/2 ≤ W) (b : (ms.length+1)/2 ≤ B)
    (run : play p ms=some q) (turn : q.turn=white) (stuck : stale q=true) :
    ∃ l cs, EndpointCase W B q l cs := by
  obtain ⟨l,cs,cert⟩ := under_limits w b init len run turn stuck
  exact ⟨l,cs,assemble cert (Int.le_trans (defenders_total init run) (Int.ofNat_le.mpr b))⟩

/-- One endpoint budget covers *every* shorter length of either parity.
    The statement concerns endpoint enumeration, not padding legal moves. -/
theorem covers {n W B : Nat} (stalemate : possibleAt n)
    (w : n/2 ≤ W) (b : (n+1)/2 ≤ B) : Survivor W B := by
  have minPly := lower_ten stalemate
  obtain ⟨ms,q,len,run,turn,stuck⟩ := (normalized_iff n).mp stalemate
  have startCase : normalizedStart n=start ∨ normalizedStart n=darkStart := by
    rw [normalized_parity]; split <;> simp
  exact ⟨q,project startCase (by omega) (by omega) (by omega) run turn stuck⟩

theorem through_twelve (empty : ¬Survivor 6 6) {n : Nat} (st : possibleAt n) :
    13 ≤ n := by
  by_cases lt : n ≤ 12
  · exact (empty (covers st (by omega) (by omega))).elim
  · omega

/-- The 19-ply game must pass our necessary conditions. -/
theorem positive_control : Survivor 9 10 := covers upper (by decide) (by decide)

#check project
#check covers
#print axioms project
#print axioms covers
#print axioms positive_control
end
end Chess.Branch
