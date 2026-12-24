import Stalemate.Generation.Shared.SharedEngine
import Stalemate.Certificate.Replay.TicketQuick

/-! Values evaluated during native certification. A packet shares the two indexes across
    arbitrary ranges. With empty input lists, misses use the reference verifier.
    Prefix [] denotes the list of all batches. Other prefixes contain the
    batch number and zero or more indices into Split.children. -/
namespace Chess.Generator.Scan.Sprint.Cert
open Chess.Cpp Ticket

structure Slice where
  path : List Nat
  base : Nat
  count : Nat

structure Lookup where
  test : CheckRow

-- Keep actual shared values off the per-row path even after eta expansion.
@[noinline] def table (a : List Raw) : Thunk Archive.Table :=
  Thunk.mk fun _ => Archive.ofList a

@[noinline] def cached (n : Nat) (a : List Raw) : Lookup :=
  let t := table a
  ⟨fun r => Archive.contains t.get r || Quick.run .reference n r⟩

def size : List Nat → Option Nat
  | [] => some batches.length
  | i::p => width i p

def execute (f g : CheckRow) (q : List Nat) (j : Nat) :=
  match q with
  | [] => match Split.select j [] with
    | none => false
    | some w => rushWork f g w
  | i::p => match Split.select i (p++[j]) with
    | none => false
    | some w => rushWork f g w

@[noinline] def runSlice (f g : CheckRow) (x : Slice) :=
  rangeOK (execute f g x.path) x.base x.count

@[noinline] def packet (a b : List Raw) (xs : List Slice) :=
  let f := (cached 17 a).test
  let g := (cached 18 b).test
  xs.all (runSlice f g)

end Chess.Generator.Scan.Sprint.Cert
