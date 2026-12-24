import Stalemate.Certificate.Replay.Ticket
namespace Chess.Generator.Scan.Ticket.Grid
open Chess.Cpp Groups Chess.Cpp.Victim Chess.Cpp.Victim.Exec Kind Ledger Propose
set_option maxHeartbeats 800000

def mids (s t : Sq) := squares.filter (between s t)
def rays := cache fun s => cache (mids s)
def path (s t : Sq) := (rays.run s).run t
theorem path_eq : path=mids := by
  funext s t
  simp only [path,rays,cache_eq]

def allowed (f : Surface) (k : Kind) (s t : Sq) :=
  !f.wall s &&
  match k with
  | pawn => decide (s.2≤6) &&
      (if s.1=t.1 then decide (s.2≠t.2+2) || !f.wall (s.1,5)
       else decide (f.death t ≤ 9))
  | rook | bishop | queen => (path s t).all fun u => !f.wall u
  | _ => true

theorem allowed_eq : allowed=permit := by
  funext f k s t
  cases k <;> simp only [allowed,permit,path_eq,mids,List.all_filter] <;> rfl

def sources (k : Kind) (t : Sq) := squares.filter fun s => Routes.shape k s t
def srcTable : Kind → Box (List Sq)
  | pawn => cache (sources pawn)
  | king => cache (sources king)
  | queen => cache (sources queen)
  | rook => cache (sources rook)
  | knight => cache (sources knight)
  | bishop => cache (sources bishop)
def src (k : Kind) := (srcTable k).run
theorem src_eq : src=sources := by
  funext k; cases k <;> exact cache_eq _

def edges (r : Config) (f : Surface) :=
  Routes.rookFree r.pot.val && Routes.kinds.all fun k =>
    squares.all fun t =>
      let value := Routes.reward r.pot.val k t
      decide (value ≤ 1) || (src k t).all fun s =>
        !allowed f k s t || decide (value ≤ r.pot.val k s + toll f k ⟨s,t,queen⟩)

theorem edges_eq : edges=edgeCheck := by
  funext r f
  simp only [edges,src_eq,sources,allowed_eq,edgeCheck,List.all_filter,Bool.or_assoc]

abbrev Arcs := List (Nat × Nat)
def add (f : Surface) (k : Kind) (t : Sq) (s : Sq) (acc : Arcs) :=
  if allowed f k s t then (code k s,toll f k ⟨s,t,queen⟩)::acc else acc

def collect (f : Surface) (k : Kind) (t : Sq) (init : Arcs) :=
  (src k t).foldl (fun acc s => add f k t s acc) init

theorem fuse (f : Surface) (k : Kind) (t : Sq) (init : Arcs) (ss : List Sq) :
    (ss.filter fun s => Routes.shape k s t).foldl (fun acc s => add f k t s acc) init =
    (Id.run do
      let mut arcs := init
      for s in ss do
        if Routes.shape k s t && permit f k s t then
          arcs := (code k s,toll f k ⟨s,t,queen⟩)::arcs
      return arcs) := by
  induction ss generalizing init with
  | nil => rfl
  | cons s ss ih =>
    cases h : Routes.shape k s t <;> cases e : permit f k s t <;>
      simp [List.filter_cons,h,e,add,allowed_eq,List.forIn_cons] at *
    all_goals first | apply ih | rfl

def arcs (f : Surface) (k : Kind) (t : Sq) : Arcs := Id.run do
  if f.wall t then return []
  let mut acc := []
  if k==rook then
    if t==(3,7) then acc := (code rook (0,7),0)::acc
    if t==(5,7) then acc := (code rook (7,7),0)::acc
  if k != king && k != pawn && t.2 == 0 then acc := (code pawn t,0)::acc
  return collect f k t acc

theorem arcs_eq : arcs=incoming := by
  funext f k t
  simp only [arcs,collect,src_eq,sources,fuse,incoming]
  <;> rfl
def network (f : Surface) : Graph := Id.run do
  let mut a := #[]
  for k in [rook,knight,bishop,queen,king,pawn] do
    for t in bits do a := a.push (arcs f k t)
  return a

theorem graph_eq : network=Propose.graph := by
  funext f; simp only [network,arcs_eq,Propose.graph]

def matrix (f : Surface) (r : Config) : Array Vector := Id.run do
  let g := network f
  let mut a := #[]
  for h in r.groups do a := a.push (task g (allStarts f h.opt h.kind false))
  for x in keys r do
    a := a.push (task g (allStarts f (bits.filter (interval r x)) none true))
  return a

theorem matrix_eq : matrix=Propose.prices := by
  funext f r; simp only [matrix,graph_eq,Propose.prices]

def propose (row : Raw) (out : Nat × Surface) : Sheet := Id.run do
  if (out.1:Int) > getF row 17 then
    return ⟨blank,⟨fun _ => 0,[],fun _ => 0⟩⟩
  let r := fromInput row blank
  let mt := matrix out.2 r
  let u := dual mt
  let val := values mt u
  let mut base : Int := u.toList.sum
  for j in [1:17] do base := base - val[beginAt j]?.getD 0
  let ks := keys r
  return ⟨⟨base,fun k t => val[code k t]?.getD 0⟩,
    ⟨fun g => u[r.groups.idxOf g]?.getD 0,ks,fun x => u[r.groups.length+ks.idxOf x]?.getD 0⟩⟩

theorem propose_eq : propose=Propose.build := by
  funext x o; simp only [propose,matrix_eq,Propose.build]

def make (compute : Raw → Nat × Surface) (x : Raw) : Entry :=
  let out := compute x
  let sheet := propose x out
  let r := fromInput x sheet.potential
  ⟨sheet.potential, if (out.1:Int) ≤ getF x 17 then
     endpoints r sheet.bids && edges r out.2 else true⟩

theorem make_eq {compute : Raw → Nat × Surface} (eq : ∀ x, compute x=Exec.evaluateRow x) :
    make compute=prepare := by
  funext x
  simp only [make,eq,propose_eq,edges_eq,prepare,audit]

def quickRow (compute : Raw → Nat × Surface) (m : Mode) (n : Nat) (r : Raw) :=
  execute m n r (table (make compute) (Chess.Cpp.alternatives r)).get

theorem quick_eq {compute : Raw → Nat × Surface} (eq : ∀ x, compute x=Exec.evaluateRow x)
    (m : Mode) (n : Nat) (r : Raw) : quickRow compute m n r=ok m n r := by
  rw [quickRow,make_eq eq]
  exact row_eq m n r

#print axioms propose_eq
#print axioms make_eq
#print axioms quick_eq
end Chess.Generator.Scan.Ticket.Grid
