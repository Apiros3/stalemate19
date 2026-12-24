import Stalemate.Generation.Traversal.TraversalWalk

namespace Chess.Generator.Scan.Rapid.Sprint
open Chess.Cpp Victim.Exec

/-- Cache only the 16 starting squares of a side. Other inputs use the
    underlying function unchanged, including squares outside the board. -/
@[noinline] def cache16 {α : Type} (f : Sq → α) : Box α :=
  let data := ((List.range 16).map decodeSq).toArray.map f
  ⟨fun s => if s.1<8 ∧ s.2<2 then
    match data[index s]? with
    | some y => y
    | none => f s
  else f s⟩

theorem cache16_eq {α : Type} (f : Sq → α) : (cache16 f).run=f := by
  funext s
  unfold cache16
  dsimp only
  split
  · next h =>
    have lt : index s<16 := by unfold index; omega
    have eq : decodeSq (index s)=s := by
      apply Prod.ext <;> simp only [decodeSq,index] <;> omega
    simp [List.getElem?_range lt,eq]
  · rfl

def terminal16 (f : Frame) : Run :=
  ⟨{ f.x.s with dst := (cache16 f.x.s.dst).run },
    readWord _ f.x.occ f.occ f.ro,readWord _ f.x.req f.req f.rr,
    readWord _ f.x.maybe f.maybe f.rm,readWord _ f.x.caps f.caps f.rc⟩

theorem terminal16_eq (f : Frame) : terminal16 f = f.terminal := by
  unfold terminal16 Frame.terminal
  rw [cache16_eq,cache_eq]

#print axioms terminal16_eq
end Chess.Generator.Scan.Rapid.Sprint
