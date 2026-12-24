import Stalemate.Constructive.Range
import Stalemate.Bitboard.Traversal.BitCosts
import Stalemate.Search.Indexed.IndexedDFS

namespace BitSearch.Correct
open Chess Chess.Ledger Chess.Cpp Chess.Kind
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def literal : BitSearch.Board := Id.run do
  let mut xs := ByteArray.empty
  for _ in (List.range 64) do xs := xs.push 32
  for i in (List.range 32) do
    let s := if i < 16 then i else (i-16) ^^^ 56
    xs := (xs.set! s i.toUInt8).push s.toUInt8
  for i in (List.range 32) do xs := xs.push (tp (i%16)).toUInt8
  for _ in (List.range 16) do xs := xs.push 0
  return ⟨xs,65535,0xffff000000000000,0x8100000000000081,0x4200000000000042,
    0x2400000000000024,0x0800000000000008,0x1000000000000010,0x00ff00000000ff00,15,64⟩

theorem literal_eq : init = literal := by
  simp only [init,literal,Std.Range.finite_forIn_eq_forIn_range']
  rfl

theorem start_slots :
    ∀ o ∈ origins, findWhite start birth o =
      some (o, if o.2=1 then pawn else baseKind o.1) ∧
    init.pos (index o) = index o ∧
    init.kind (index o) = pieceIndex (if o.2=1 then pawn else baseKind o.1) := by
  rw [literal_eq]
  decide +kernel

theorem started (c : Side) (cs : Option Bool) :
    Pieces init {start with turn:=c} birth cs := by
  constructor
  · intro i hi miss
    change findWhite start birth i = none at miss
    rw [(start_slots i hi).1] at miss
    contradiction
  · intro i hi s k loc
    change findWhite start birth i = some (s,k) at loc
    obtain ⟨atI,idx,kind⟩ := start_slots i hi
    rw [atI] at loc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj loc)
    exact ⟨idx,kind⟩
  · intro sh
    cases sh <;> rfl

theorem start_need (c : Chess.Cpp.Config) (r : BitSearch.Config)
    (rates : Rates r c.tg) (h : mode r.cm c.castle) (col : Side) (w a : Nat) :
    BitSearch.need r init c.castle.isSome = Indexed.focus c (Chess.Cpp.root c col w a 0) := by
  rw [Indexed.focus_eq]
  exact need_eq rates (started col c.castle) h

#print axioms start_need
end BitSearch.Correct
