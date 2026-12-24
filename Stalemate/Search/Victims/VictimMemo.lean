import Stalemate.Search.Victims.VictimRow

namespace Chess.Cpp.Victim.Exec
open Ledger Deaths Survivor Reconstruct Generator.Cpp
attribute [local irreducible] levels

def memoPlay (cs : Option Bool) (q : Pos) (l : Labels) (tg : Targets)
    (bits left : Nat) :=
  let extra := unpack bits
  let t := bfs cs (solid cs tg extra)
  let funds := Keys.spend (signature q l) cs + left + 2 * forced cs tg + 2 * pop bits
  let bill := survivorBill t extra tg
  if bill ≤ funds then
    let r := initialMask t tg extra q l (funds-bill)
    let marked := cache (label t extra q l r)
    test t q marked.run (scanOrder tg) 65 r
  else false

theorem memoPlay_eq (cs : Option Bool) (q : Pos) (l : Labels) :
    memoPlay cs q l (actual q l)=play cs q l := by
  funext bits left
  simp only [memoPlay,play,runProbe,cache_eq]

def recover (cs : Option Bool) (p : Pos) (ls : Labels) (spare : Int) :=
  let board := cache p.board
  let q : Pos := {p with board := board.run}
  let l := (cache ls).run
  let tg := (cache (actual q l)).run
  let c := if spare < 0 ∨ initOK (bfs cs (fun _ _ => false)) q l ≠ true then empty
    else prices cs tg (memoPlay cs q l tg) spare.toNat
  c.surface (stationary tg spare)

theorem recover_eq (cs : Option Bool) (q : Pos) (l : Labels) (spare : Int) :
    recover cs q l spare=surface cs q l spare := by
  simp only [recover,cache_eq,memoPlay_eq,surface]
  exact congrArg (fun c : Costs => c.surface (stationary (actual q l) spare))
    (result_eq cs q l spare)

def memoRow (x : Raw) :=
  recover (modeOf x) (position (rowTargets x)) (identities (rowTargets x)) (getF x 17)

theorem memoRow_eq (x : Raw) : memoRow x=Victim.rowSurface x := by
  rw [memoRow,Victim.rowSurface,recover_eq]

#print axioms memoRow_eq
end Chess.Cpp.Victim.Exec
