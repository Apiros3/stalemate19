import Stalemate.Bitboard.Simulation.ProbeGroups
import Stalemate.Bitboard.Kinds.KindReach
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1700000
set_option maxRecDepth 45000
variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {a : BitSearch.Acc} {cap sp free : Nat}

theorem signal (path : History cfg r x n) (h : Aligned r x n v) (geo : cfg.g=BitSearch.geometry) :
    Signal x.b n.p := by
  have colors := h.palette (path.masks geo)
  intro g p rep
  rcases rep.kind with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
  · rw [u,w]; exact standing_none h
  · rw [u,w]
    intro s hs
    change bit ((x.b.bi ||| x.b.qu) &&& x.b.b) (index s)=_
    have bi : bit x.b.bi (index s)=_ := colors.piece .bishop s hs
    have qu : bit x.b.qu (index s)=_ := colors.piece .queen s hs
    have bl : bit x.b.b (index s)=_ := colors.color black s hs
    rw [bit_and,bit_or,bi,qu,bl,standing,fixed]
    cases n.p.board s with
    | none => rfl
    | some z =>
      rcases z with ⟨c,k⟩
      cases c <;> cases k <;> rfl
  · rw [u,w]
    intro s hs
    change bit (((x.b.ro ||| x.b.qu) &&& x.b.b) ||| credit x.b) (index s)=_
    have ro : bit x.b.ro (index s)=_ := colors.piece .rook s hs
    have qu : bit x.b.qu (index s)=_ := colors.piece .queen s hs
    have bl : bit x.b.b (index s)=_ := colors.color black s hs
    rw [bit_or,bit_and,bit_or,ro,qu,bl,credit_eq h s hs,standing,fixed]
    cases n.p.board s with
    | none => rfl
    | some z =>
      rcases z with ⟨c,k⟩
      cases c <;> cases k <;> rfl

def MustMask (cfg : Config) (r : Chess.Cpp.Config) (x : Frame) (n : Node) (sp : Nat) :=
  ∀ req : U, ∀ s∈squares,
    bit (Fast.masks cfg x.b sp x.pending req) (index s) =
      (bit req (index s) && !canReach n (missingLive r.tg n.p n.l) sp s)

theorem must_rep (h : Aligned r x n v) (load : Loaded cfg r)
    (mask : MustMask cfg r x n sp) :
    Lists (summary cfg x sp free).must
      (needs (canReach n (missingLive r.tg n.p n.l) sp) free (required n.p r.block)) := by
  change Lists (if free ≤ pop (requested cfg x) then
    Fast.masks cfg x.b sp x.pending (requested cfg x) else 0) _
  rw [requested_count h load,needs]
  split
  · intro s hs
    rw [mask _ s hs,Bool.and_eq_true,List.mem_filter,requested_eq h load _ hs]
  · exact Lists.empty

theorem must_count (h : Aligned r x n v) (load : Loaded cfg r)
    (mask : MustMask cfg r x n sp) :
    pop (summary cfg x sp free).must =
      (needs (canReach n (missingLive r.tg n.p n.l) sp) free (required n.p r.block)).length := by
  apply (must_rep h load mask).size
  · intro s mem
    unfold needs at mem
    split at mem
    · exact load.on s (List.mem_filter.mp (List.mem_filter.mp mem).1).1
    · contradiction
  · unfold needs
    split
    · exact ndf (ndf load.nd _) _
    · exact .nil

structure Observed (p : Summary) (t : Groups.Tests) : Prop extends Counts p t where
  urgent : Lists p.must t.needsmove
  groupdest : Lists p.groups.dests t.groupdest
  victims : Lists p.victims t.victims

theorem observe (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (head : Header cfg r) (load : Loaded cfg r)
    (mask : MustMask cfg r x n sp)
    (base : Lists (victimsAt cfg x.b) (missingLive r.tg n.p n.l)) :
    Observed (summary cfg x sp (n.a-cap)) (Chess.Cpp.masks r n cap sp) := by
  have lost := available_eq h head base
  obtain ⟨count,extra,dests⟩ := conditions (signal path h geo) lost load.groups
  exact ⟨⟨requested_count h load,count,extra,must_count h load mask⟩,
    must_rep h load mask,dests,lost⟩

#print axioms observe
end BitSearch.Correct.Physical
