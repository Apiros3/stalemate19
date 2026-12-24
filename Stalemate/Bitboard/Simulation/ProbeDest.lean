import Stalemate.Bitboard.Simulation.ProbeSignal
import Stalemate.Bitboard.Moves.ProbeCan
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1300000
set_option maxRecDepth 50000
variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {cap sp ex : Nat} {s : Sq} {tests : Groups.Tests}

theorem observed (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (head : Header cfg r) (load : Loaded cfg r)
    (rates : Rates cfg r.tg) (row : RowMask cfg) (grid : Load.boardPrices cfg.g=true)
    (cap sp : Nat) :
    Observed (summary cfg x sp (n.a-cap)) (Chess.Cpp.masks r n cap sp) :=
  observe path h geo head load
    (fun req _ hs => required_at h rates head row grid sp req hs)
    (fun _ hs => victim_at h rates row hs)

theorem numbers (geo : cfg.g=BitSearch.geometry) (head : Header cfg r) (load : Loaded cfg r)
    (rates : Rates cfg r.tg) (row : RowMask cfg) (grid : Load.boardPrices cfg.g=true) :
    Numbers cfg r := by
  intro x n v path h _ _ _ _ _
  exact (observed path h geo head load rates row grid _ _).toCounts

private theorem ifBit {i : Nat} (hi : i<64) (a b : Nat) (z : U) :
    bit (if a==b then z else ~~~0) i = (decide (a≠b) || bit z i) := by
  by_cases eq : a=b
  · simp [eq]
  · simp [eq];exact (show bit (~~~0) i=true by rw [bit_not _ hi,bit_z];rfl)

theorem ep_read (h : Aligned r x n v) (hs : s∈squares) :
    bit x.b.epBit (index s)=decide (n.p.ep=some s) := by
  apply Bool.eq_iff_iff.mpr
  rw [epMember h _ hs,decide_eq_true_eq]
  cases n.p.ep <;> simp [eq_comm]

theorem dest_read (h : Aligned r x n v) {p : Summary} (obs : Observed p tests)
    (sp : Nat) (hs : s∈squares) :
    bit (endMask p x sp tests.free) (index s) = tests.dst n.p n.a sp s := by
  have hi := square_index_bound hs
  have own : bit x.b.w (index s) = owns n.p white s := h.owners white hs
  rw [endMask,h.color,h.a,Tests.dst]
  cases ht : n.p.turn with
  | true => simp [white];exact (show bit (~~~0) (index s)=true by rw [bit_not _ hi,bit_z];rfl)
  | false =>
    simp only [Bool.false_eq_true,if_false,beq_self_eq_true,if_true]
    rw [←blackMask_eq,blackMask,bit_and,bit_and,ifBit hi,ifBit hi,ifBit hi,
      obs.must,obs.count,obs.extra,bit_or,bit_or,bit_or,ep_read h hs,own,
      obs.urgent.toContains _ hs,obs.groupdest.toContains _ hs,obs.victims.toContains _ hs]
    simp [white,Bool.or_assoc]

theorem branch_tests (eval : Chess.Cpp.inspect r n=.branch ex sp tests) :
    tests=Chess.Cpp.masks r n (owed r n) sp := by
  simp only [Chess.Cpp.inspect] at eval
  repeat split at eval <;> try contradiction
  cases eval
  rfl

theorem destination (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (head : Header cfg r) (load : Loaded cfg r)
    (rates : Rates cfg r.tg) (row : RowMask cfg) (grid : Load.boardPrices cfg.g=true)
    (eval : Chess.Cpp.inspect r n=.branch ex sp tests) (hs : s∈squares) :
    bit (endMask (summary cfg x sp (n.a-owed r n)) x sp (n.a-owed r n)) (index s) =
      tests.dst n.p n.a sp s := by
  rw [branch_tests eval]
  exact dest_read h (observed path h geo head load rates row grid _ _) sp hs

#print axioms numbers
#print axioms destination
end BitSearch.Correct.Physical
