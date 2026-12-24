import Stalemate.Search.Reference.SearchModel

namespace Chess.Cpp
open Ledger Kind Groups

def decodeSq (x : Nat) : Sq := (x%8,x/8%8)
def pieceIndex : Kind → Nat
  | rook => 0 | knight => 1 | bishop => 2 | queen => 3 | king => 4 | pawn => 5

def decodeTarget (i : Sq) (x : Int) : Option Target :=
  if x < 0 then none else
    let tag := x.toNat / 64
    let k := if tag=0 then (if i.2=1 then pawn else baseKind i.1)
             else if tag=1 then rook else if tag=2 then knight
             else if tag=3 then bishop else queen
    some ⟨decodeSq x.toNat, k⟩

def maskList (x : Nat) := bits.filter fun s => x.testBit (index s)

def fallback (tg : Targets) (kingSq : Sq) (homes : List Sq) :=
  bits.filter fun q => !homes.contains q && origins.any fun i =>
    i.2 == 1 && (tg i).any fun g =>
      let p := g.square
      decide (g.kind = pawn ∧ q = (p.1,p.2+1)) &&
        (decide (p.1=kingSq.1) || homes.any (between kingSq p) ||
          (ray kingSq homes p).isEmpty)

def setup (tg : Targets) (cm : Option Bool) (pins bl : List Sq)
    (extra : Int) (pot : Potential) : Config :=
  let homes := bits.filter fun s => origins.any fun i =>
    (tg i).any fun g => decide (s=g.square)
  let ks := ((tg (4,0)).getD ⟨(4,0),king⟩).square
  let block := if bl.isEmpty && pins.isEmpty then fallback tg ks homes else bl
  ⟨tg,homes,block,fromMasks ks homes block pins,cm,extra,pot⟩

def fromInput (xs : Array Int) (pot : Potential) : Config :=
  let atI := fun i => xs[i]?.getD (-1)
  let tg := fun s => decodeTarget s (atI (index s))
  let cm := if atI 16=0 then none else some (decide (atI 16=1))
  setup tg cm (maskList (atI 18).toNat) (maskList (atI 19).toNat)
      (atI 17 - atI 22) pot

def alternatives (xs : Array Int) : List (Array Int) :=
  match ((List.range 8).map (·+8)).find? (fun i =>
      let x := xs[i]?.getD (-1)
      decide (64 ≤ x ∧ x < 128)) with
  | none => [xs]
  | some i => [xs,xs.set! i (xs[i]! + 192)]

def evaluate (pot : Array Int → Potential) (xs : Array Int) (plies : Nat) : Answer :=
  let rec loop : List (Array Int) → Answer
    | [] => ⟨false,0⟩
    | x::rest => orElseRun (run (fromInput x (pot x)) plies) (fun _ => loop rest)
  loop (alternatives xs)

end Chess.Cpp
