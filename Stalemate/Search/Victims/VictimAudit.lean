import Stalemate.Search.Victims.VictimMemo

/-! Compute survivors' reserve, deaths, walls and numerical checks
    from the same row. An unaffordable row may omit its numerical data. -/
namespace Chess.Cpp.Victim.Exec
open Ledger Deaths Survivor Reconstruct Generator.Cpp
attribute [local irreducible] levels

def evaluateRow (x : Raw) : Nat × Surface :=
  let cs := modeOf x
  let spare := getF x 17
  let p := position (rowTargets x)
  let board := cache p.board
  let q : Pos := {p with board := board.run}
  let l := (cache (identities (rowTargets x))).run
  let tg := (cache (actual q l)).run
  let c := if spare < 0 ∨ initOK (bfs cs (fun _ _ => false)) q l ≠ true then empty
    else prices cs tg (memoPlay cs q l tg) spare.toNat
  let victims := cache c.atSq
  let walls := cache (stationary tg spare)
  (c.base,⟨walls.run,victims.run⟩)

theorem evaluateRow_eq (x : Raw) :
    evaluateRow x=((Victim.rowCosts x).base,Victim.rowSurface x) := by
  rw [←rowCosts_eq,←rowSurface_eq]
  simp only [evaluateRow,cache_eq,memoPlay_eq,rowSurface,rowCosts,result,Costs.surface]

def checkRow (pot : Raw → Potential) (bid : Raw → Bids) (x : Raw) :=
  let out := evaluateRow x
  if (out.1:Int) ≤ getF x 17 then audit (fromInput x (pot x)) out.2 (bid x)
  else true

theorem checkRow_ok {pot : Raw → Potential} {bid : Raw → Bids} {x : Raw}
    (ok : checkRow pot bid x=true) : RowAudit pot x := by
  intro bound
  simp only [checkRow,evaluateRow_eq,if_pos bound] at ok
  exact ⟨bid x,ok⟩

def checkFiles (rows : List Raw) (pot : Raw → Potential) (bid : Raw → Bids) :=
  rows.all fun row => (Cpp.alternatives row).all (checkRow pot bid)

theorem checkFiles_ok {pot : Raw → Potential} {bid : Raw → Bids} {rows : List Raw}
    (ok : checkFiles rows pot bid=true) : Audited rows pot := by
  intro row mem x alt
  exact checkRow_ok (List.all_eq_true.mp (List.all_eq_true.mp ok row mem) x alt)

#print axioms checkFiles_ok
end Chess.Cpp.Victim.Exec
