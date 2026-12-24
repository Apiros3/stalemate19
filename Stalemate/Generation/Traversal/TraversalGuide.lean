import Stalemate.Generation.Traversal.TraversalMoves

namespace Chess.Generator.Scan.Rapid.Sprint
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open BitSearch.Fast Victim.Exec
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

structure Guide where
  t : Sq
  toll : Nat
  mark : BitSearch.U
  near : BitSearch.U
  back : BitSearch.U
  gap : BitSearch.U

local instance (a b : Sq) : Decidable (Slanted a b) := by unfold Slanted; infer_instance

def may (k t : Sq) (z : Kind) :=
  decide (z≠queen ∧ (z=rook → Slanted k t) ∧ (z=bishop → ¬Slanted k t))

def guide (cs : Option Bool) (k i t : Sq) : Guide :=
  let r := (Gate.allRays.run k).run t
  ⟨t,fare cs i t,stamp t,closeBits i t,
    if may k t (baseKind i.1) then boardMask r.back else 0,boardMask r.gap⟩

def courses (cs : Option Bool) (k i : Sq) (limit : Int) :=
  (outlay cs i limit).map (guide cs k i)

@[never_extract,noinline] def byKing (cs : Option Bool) :=
  cache fun k => Thunk.mk fun _ =>
    cache fun i => Thunk.mk fun _ =>
      cache fun p => Thunk.mk fun _ => courses cs k i (index p)

def library : Option Bool → Thunk (Box (Thunk (Box (Thunk (Box (Thunk (List Guide)))))))
  | none => ⟨fun _ => byKing none⟩
  | some false => ⟨fun _ => byKing (some false)⟩
  | some true => ⟨fun _ => byKing (some true)⟩

@[noinline] def itinerary (cs : Option Bool) (k i : Sq) (n : Int) : List Guide :=
  if 0 ≤ n ∧ n < 64 then
    ((((((library cs).get.run k).get.run i).get.run (xy n.toNat))).get)
  else courses cs k i n

theorem itinerary_eq (cs : Option Bool) (k i : Sq) (n : Int) :
    itinerary cs k i n=courses cs k i n := by
  have table : (library cs).get = byKing cs := by rcases cs with _|(_|_) <;> rfl
  have get {α : Type} (f : Unit → α) : (Thunk.mk f).get=f () := rfl
  simp only [itinerary,table,byKing,cache_eq,get]
  split
  · congr 1
    unfold xy index
    dsimp
    omega
  · rfl

@[inline] def Guide.ignorable (z : Guide) (u : BitSearch.U) :=
  z.back &&& (~~~u) != 0 && z.gap &&& u == 0

@[inline] def Guide.required (z : Guide) (f : Frame) :=
  let occupancy := f.occ ||| z.mark
  (f.req &&& (~~~z.mark)) |||
    (if z.ignorable occupancy then 0 else z.near &&& (~~~occupancy))

@[inline] def send (cont : Frame → Bool) (f : Frame) (cs : Option Bool)
    (k i : Sq) (v : Guide) (r : Int) : Bool :=
  if f.occ &&& v.mark=0 then
    if (BitSearch.pop (v.required f):Int) ≤ min ((f.x.s.w:Int)-v.toll) r then
      cont (f.place cs k i v.t)
    else true
  else true

@[noinline] def route (cont : Frame → Bool) (f : Frame) (cs : Option Bool)
    (k i : Sq) (limit : Int) :=
  let r := f.x.s.a-1
  every (fun a => send cont f cs k i a r) (itinerary cs k i limit)

@[noinline] def leap (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k : Sq) :=
  let slack := f.slack
  let limit := min (f.x.s.w:Int) (slack+1)
  match next f.req with
  | none =>
    match f.x.s.act.head? with
    | none => true
    | some i => cont (f.drop i) && (if slack<0 then true else route cont f cs k i limit)
  | some t =>
    if slack<0 then true
    else if f.noPiece t then every (fun i => single cont f cs k i t limit) f.x.s.act
    else true
end Chess.Generator.Scan.Rapid.Sprint
