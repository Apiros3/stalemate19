import Stalemate.Certificate.Packet
import Stalemate.Generation.Shared.SharedEq
import Stalemate.Certificate.VerifiedCache

/-! Every packet reduces to the same reference statement regardless of the
    optional cache. Ranges compose by concatenation. Parents check the exact
    number of children returned by the original generator. -/
namespace Chess.Generator.Scan.Sprint.Cert
open Chess.Cpp Ticket

set_option maxRecDepth 32000
set_option maxHeartbeats 2500000

def child : List Nat → Nat → Bool
  | [] => fun j => Split.good j []
  | i::p => fun j => Split.good i (p++[j])

def correct (x : Slice) := rangeOK (child x.path) x.base x.count

theorem cache_eq {n : Nat} {a : List Raw} (h : Pass .reference n a) :
    (cached n a).test = verify n := Repair.test_eq h

theorem execute_eq : execute (verify 17) (verify 18)=child := by
  funext p j
  cases p with
  | nil => simp only [execute,child,Split.good,Split.verified,rushWork_eq]; rfl
  | cons i p => simp only [execute,child,Split.good,Split.verified,rushWork_eq]; rfl

theorem reduce_packet {a b : List Raw} {xs : List Slice}
    (odd : Pass .reference 17 a) (even : Pass .reference 18 b)
    (ok : packet a b xs=true) : xs.all correct=true := by
  have h : runSlice (verify 17) (verify 18)=correct := by
    funext x; rw [runSlice,execute_eq]; rfl
  rw [packet,cache_eq odd,cache_eq even,h] at ok
  exact ok

theorem direct {xs : List Slice} (ok : packet [] [] xs=true) :
    xs.all correct=true := reduce_packet (a:=[]) (b:=[]) rfl rfl ok

theorem select {xs : List Slice} (ok : xs.all correct=true) (i : Nat) {x : Slice}
    (atX : xs[i]?=some x) : correct x=true :=
  List.all_eq_true.mp ok x (List.mem_of_getElem? atX)

theorem single {p : List Nat} {i : Nat} (ok : child p i=true) :
    rangeOK (child p) i 1=true := by
  change (child p i && true)=true
  rw [ok]
  rfl

theorem assemble {i : Nat} {p : List Nat} {n : Nat} (arity : size (i::p)=some n)
    (all : rangeOK (child (i::p)) 0 n=true) : Split.good i p=true := by
  rw [size,width] at arity
  cases eq : Split.select i p with
  | none => simp [eq] at arity
  | some w =>
    simp [eq] at arity
    subst n
    exact Split.gather eq (each all)

theorem finish (ok : rangeOK (child []) 0 19=true) : LeastStalemate 19 :=
  Split.complete (each (n:=batches.length) (f:=child []) ok)

#print axioms reduce_packet
#print axioms assemble
#print axioms finish
end Chess.Generator.Scan.Sprint.Cert
