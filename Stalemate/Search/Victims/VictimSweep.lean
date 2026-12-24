import Stalemate.Search.Victims.VictimScan

namespace Chess.Cpp.Victim.Exec
open Ledger Deaths Survivor Reconstruct Generator.Cpp
attribute [local irreducible] levels

def runProbe (tables : Nat → Deaths.Table) (cs : Option Bool) (q : Pos) (l : Labels)
    (bits left : Nat) :=
  let tg := actual q l
  let extra := unpack bits
  let t := tables bits
  let funds := Keys.spend (signature q l) cs + left + 2 * forced cs tg + 2 * pop bits
  let bill := survivorBill t extra tg
  if bill ≤ funds then
    let r := initialMask t tg extra q l (funds-bill)
    test t q (label t extra q l r) (scanOrder tg) 65 r
  else false

def play (cs : Option Bool) (q : Pos) (l : Labels) :=
  runProbe (fun e => bfs cs (solid cs (actual q l) (unpack e))) cs q l

theorem play_eq (cs : Option Bool) (q : Pos) (l : Labels) : play cs q l=trial cs q l := by
  funext bits left
  simp only [play,trial,runProbe,probe,walls_eq,bfs_eq,label_eq,test_eq,cppPaths]

def one (cs : Option Bool) (tg : Targets) (trial : Nat → Nat → Bool)
    (spare e : Nat) (c : Costs) :=
  if charged cs tg e ≤ spare then
    let cost := needed cs tg trial spare e
    if cost ≤ spare then update c (victimTable cs tg (unpack e)) tg cost (spare-cost)
    else c
  else c

def sweep (cs : Option Bool) (tg : Targets) (trial : Nat → Nat → Bool)
    (spare home : Nat) : Nat → Nat → Costs → Costs
  | 0, _, c => c
  | fuel+1, e, c =>
    let out := one cs tg trial spare e c
    if spare < 2 then out
    else
      let next := (e + 256 - home) &&& home
      if next=0 then out else sweep cs tg trial spare home fuel next out

def prices (cs : Option Bool) (tg : Targets) (trial : Nat → Nat → Bool) (spare : Nat) :=
  sweep cs tg trial spare (mask (optional cs tg)) 256 0 empty

theorem one_eq (cs : Option Bool) (tg : Targets) (f : Nat → Nat → Bool)
    (spare e : Nat) (c : Costs) :
    one cs tg f spare e c=Victim.one cs tg f spare e c := by
  simp only [one,Victim.one,table_eq]

theorem sweep_eq (cs : Option Bool) (tg : Targets) (f : Nat → Nat → Bool)
    (spare home fuel e : Nat) (c : Costs) :
    sweep cs tg f spare home fuel e c=Victim.sweep cs tg f spare home fuel e c := by
  induction fuel generalizing e c with
  | zero => rfl
  | succ n ih => simp only [sweep,Victim.sweep,one_eq,ih]

theorem prices_eq (cs : Option Bool) (tg : Targets) (f : Nat → Nat → Bool) (spare : Nat) :
    prices cs tg f spare=Victim.prices cs tg f spare := by
  rw [prices,Victim.prices,sweep_eq]

#print axioms prices_eq
end Chess.Cpp.Victim.Exec
