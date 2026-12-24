import Stalemate.Constructive.Range
import Stalemate.Bitboard.Engine.StreamOrder
namespace BitSearch.Fast
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
private theorem yield_ite {α : Type} (p : Prop) [Decidable p] (x y : α) :
    ((if p then ForInStep.yield x else ForInStep.yield y) : Id (ForInStep α)) =
    ForInStep.yield (if p then x else y) := by
  split <;> rfl

private theorem range2 {α : Type} (base : α) (fn : Nat → α → Id (ForInStep α)) :
    forIn [:2] base fn = forIn [0,1] base fn := by
  rw [Std.Range.finite_forIn_eq_forIn_range']; rfl

def withLoop [ForIn Id Mask Nat] (b : Board) (g : Geo) (c : Nat) (src dst : U) : Array Move := Id.run do
  let own := b.ours c
  let opp := b.ours (1-c)
  let occ := own ||| opp
  let allowed := dst &&& (~~~(own ||| b.ki))
  let mut out := #[]
  for a in Mask.mk (own &&& src) do
    let i := b.who a
    let k := b.kind i
    let cand := if k==5 then
        (g.go[(5+c)*64+a]! &&& (~~~occ)) ||| (g.take[c*64+a]! &&& (opp ||| b.epBit))
      else g.go[k*64+a]!
    for t in Mask.mk (cand &&& allowed) do
      if g.between[a*64+t]! &&& occ != 0 then continue
      let cap := b.who (if k==5 && t==b.ep then t ^^^ 8 else t)
      if k==5 && (t<8 || t≥56) then
        for pr in [3,0,2,1] do out := out.push ⟨i,t,cap,pr,32⟩
      else out := out.push ⟨i,t,cap,6,32⟩
  if b.flags &&& (3 <<< (2*c)) != 0 && src &&& own &&& b.ki != 0 then
    let king := 4+16*c
    let fromSq := b.pos king
    for j in [:2] do
      if b.flags &&& (1 <<< (j+2*c)) == 0 then continue
      let rook := 7*j+16*c
      let t := if j==0 then fromSq-2 else fromSq+2
      if dst &&& sq t != 0 && g.between[fromSq*64+b.pos rook]! &&& occ == 0 &&
         !b.check g c && !b.attacked g ((fromSq+t)/2) c then
        out := out.push ⟨king,t,32,6,rook⟩
  return out


/-- Use an abstract bit iterator until the last step so the kernel never
    has to reduce a 64-square nest of 64-square loops. -/
def across [ForIn Id Mask Nat] (fn : Nat → Array Move → Array Move) (v : U) (base : Array Move) :=
  (forIn (Mask.mk v) base (fun i y => ForInStep.yield (fn i y)) : Id (Array Move))

def abstractGen [ForIn Id Mask Nat] (b : Board) (g : Geo) (c : Nat) (src dst : U) :=
  let own := b.ours c
  let opp := b.ours (1-c)
  let occ := own ||| opp
  let allowed := dst &&& (~~~(own ||| b.ki))
  let out := across (fun a =>
      let i := b.who a
      let k := b.kind i
      let cand := if k==5 then
          (g.go[(5+c)*64+a]! &&& (~~~occ)) ||| (g.take[c*64+a]! &&& (opp ||| b.epBit))
        else g.go[k*64+a]!
      across (emitTarget b g occ i k a) (cand &&& allowed)) (own &&& src) #[]
  if b.flags &&& (3 <<< (2*c)) != 0 && src &&& own &&& b.ki != 0 then
    emitCastle b g c occ dst 1 (emitCastle b g c occ dst 0 out)
  else out

theorem abstract_eq [ForIn Id Mask Nat] (b : Board) (g : Geo) (c : Nat) (src dst : U) :
    abstractGen b g c src dst = withLoop b g c src dst := by
  simp only [withLoop, abstractGen,across,emitTarget,emitFour,emitCastle,
    range2,List.forIn_cons,List.forIn_nil,Id.run,Id.bind_eq,Id.pure_eq,yield_ite]
  <;> rfl

#print axioms abstract_eq
theorem gen_eq (b : Board) (g : Geo) (c : Nat) (src dst : U) :
    b.gen g c src dst = withLoop b g c src dst := by
  unfold Board.gen withLoop
  rfl
#print axioms gen_eq
theorem across_eq (fn : Nat → Array Move → Array Move) (v : U) (init : Array Move) :
    across fn v init = walk fn 64 v init := by rfl

theorem raw_eq (b : Board) (g : Geo) (c : Nat) (src dst : U) :
    collect b g c src dst = abstractGen b g c src dst := by
  simp only [collect,abstractGen,across_eq]
  <;> rfl
#print axioms raw_eq
theorem collect_eq (b : Board) (g : Geo) (c : Nat) (src dst : U) :
    collect b g c src dst = b.gen g c src dst := by
  rw [raw_eq,gen_eq,abstract_eq]

theorem stream_order (fn : Callback) (seed : Acc) (b : Board) (g : Geo) (c : Nat)
    (src dst : U) (hc : c=0 ∨ c=1) (hs : seed.status=0) :
    feed fn seed (b.gen g c src dst) = stream (liftMove fn) b g c src dst seed := by
  rw [←collect_eq]
  exact order fn seed b g c src dst hc hs

#print axioms stream_order
end BitSearch.Fast
