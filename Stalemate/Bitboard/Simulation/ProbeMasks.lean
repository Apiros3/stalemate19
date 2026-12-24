import Stalemate.Bitboard.Simulation.ProbeWords
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1400000
set_option maxRecDepth 45000
variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {a : BitSearch.Acc} {cap sp free : Nat}

def credit (b : BitSearch.Board) : U :=
  if b.flags &&& 12 != 0 then 0x2800000000000000 else 0

def available (cfg : Config) (x : Frame) :=
  let u := victimsAt cfg x.b
  let u := if x.pending then u ||| sq (if cfg.cm==1 then 5 else 3) else u
  if x.c==1 then u ||| x.b.epBit else u

def missing (r : Chess.Cpp.Config) (n : Node) :=
  victimMask n.p (missingLive r.tg n.p n.l) n.pending

theorem epMember (h : Aligned r x n v) : Lists x.b.epBit n.p.ep.toList := by
  have on := h.book.ep
  unfold BitSearch.Board.epBit
  rw [h.layout.ep]
  cases e : n.p.ep with
  | none => exact Lists.empty
  | some s =>
    rw [e] at on
    have hs : s∈squares := on.1
    have bl := square_index_bound hs
    change Lists (if index s==64 then 0 else sq (index s)) [s]
    rw [if_neg (show ¬(index s==64)=true by simp; omega)]
    exact Lists.unique hs

theorem pendingMember {u : U} {ys : List Sq} (h : Aligned r x n v) (head : Header cfg r)
    (base : Lists u ys) :
    Lists (if x.pending then u ||| sq (if cfg.cm==1 then 5 else 3) else u)
      (ys ++ (n.pending.map (transit white)).toList) := by
  have mode := aligned_mode h head
  rw [h.pend]
  cases e : n.pending with
  | none => simpa using base
  | some s =>
    have num : (if cfg.cm==1 then 5 else 3) = index (transit white s) := by
      rw [mode _ e];cases s <;> decide
    have on : transit white s ∈ squares := by cases s <;> decide
    rw [num]
    exact base.append (Lists.unique on)

theorem available_eq (h : Aligned r x n v) (head : Header cfg r)
    (base : Lists (victimsAt cfg x.b) (missingLive r.tg n.p n.l)) :
    Lists (available cfg x) (missing r n) := by
  have pending := pendingMember h head base
  unfold available missing victimMask
  rw [h.color]
  cases e : n.p.turn with
  | true => simpa [black] using pending
  | false => exact pending.append (epMember h)

private theorem flagActive (p : Pos) :
    (rightsDigit p &&& 12 != 0) = (p.rights black false || p.rights black true) := by
  simp only [rightsDigit,white,black]
  cases p.rights true false <;> cases p.rights true true <;>
    cases p.rights false false <;> cases p.rights false true <;> rfl

theorem credit_eq (h : Aligned r x n v) :
    Shows (credit x.b) (rookCredit n.p) := by
  have bits : ∀ s∈squares, bit 0x2800000000000000 (index s) =
      (decide (s=transit black false) || decide (s=transit black true)) := by decide +kernel
  intro s hs
  rw [credit,h.layout.flags,flagActive,rookCredit]
  split
  · next yes => rw [bits s hs,yes,Bool.true_and]
  · next no => simp [no,bit_z]

theorem standing_none (h : Aligned r x n v) :
    Shows (x.b.b ||| credit x.b) (standing n.p none) := by
  intro s hs
  have occ : bit x.b.b (index s)=owns n.p black s := h.owners black hs
  rw [bit_or,occ,credit_eq h s hs]
  simp [standing,owns,fixed];rfl

def requested (cfg : Config) (x : Frame) : U := cfg.block &&& (~~~(x.b.b ||| credit x.b))

theorem requested_eq (h : Aligned r x n v) (load : Loaded cfg r) :
    Lists (requested cfg x) (required n.p r.block) := by
  have rep : Lists cfg.block r.block := fun s hs => by rw [load.block _ hs,decide_eq_true_eq]
  exact rep.filter (standing_none h)

theorem requested_count (h : Aligned r x n v) (load : Loaded cfg r) :
    pop (requested cfg x)=(required n.p r.block).length :=
  (requested_eq h load).size (fun s hs => load.on s (List.mem_filter.mp hs).1) (ndf load.nd _)

#print axioms available_eq
#print axioms requested_count
end BitSearch.Correct.Physical
