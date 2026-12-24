import Stalemate.Bitboard.Engine.Stream
namespace BitSearch.Fast
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem order (fn : Callback) (seed : Acc) (b : Board) (g : Geo) (c : Nat)
    (src dst : U) (hc : c=0 ∨ c=1) (hs : seed.status=0) :
    feed fn seed (collect b g c src dst) = stream (liftMove fn) b g c src dst seed := by
  have rights : (3:Nat) <<< (2*c) = if c==0 then 3 else 12 := by
    rcases hc with rfl|rfl <;> decide
  have e : src &&& b.ours c = b.ours c &&& src := UInt64.and_comm _ _
  have init : feed fn seed #[] = seed := rfl
  have run (k : Acc → Acc) : live k seed = k seed := by simp [live,hs]
  unfold collect stream
  simp only [e,rights,apply_ite (feed fn seed),castle_ok _ _ _ _ _ _ _ _ _ hc (.inr rfl),
    castle_ok _ _ _ _ _ _ _ _ _ hc (.inl rfl),sources_ok,init,run]
  generalize sources _ _ _ _ _ _ _ _ _ _ = next
  by_cases status : next.status = 0
  · simp only [live,status,bne,beq_self_eq_true,Bool.not_true,Bool.false_or]
    by_cases off : (b.flags &&& (if c=0 then 3 else 12)) = 0
    · simp [off]
    · by_cases has : (b.ours c &&& src &&& b.ki) = 0 <;> simp [off,has]
  · simp [live,status]

#print axioms order
end BitSearch.Fast
