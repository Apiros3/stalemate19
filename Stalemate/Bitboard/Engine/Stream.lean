import Stalemate.Bitboard.Engine.BitBasics

/-! The streamed move order is compared with the actual array builder, including
    early success and cutoffs. A callback can change the cache and visit count. -/
namespace BitSearch.Fast
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

abbrev Callback := Move → Acc → Acc

def live (f : Acc → Acc) (s : Acc) := if s.status != 0 then s else f s
def feed (fn : Callback) (seed : Acc) (out : Array Move) : Acc :=
  out.toList.foldl (fun s m => live (fn m) s) seed
def liftMove (fn : Callback) : VisitMove := fun i _ _ t cap pr rook => fn ⟨i,t,cap,pr,rook⟩

theorem feed_push (fn : Callback) (seed : Acc) (out : Array Move) (m : Move) :
    feed fn seed (out.push m) = live (fn m) (feed fn seed out) := by
  simp [feed]

def emitFour (out : Array Move) (i t cap : Nat) :=
  (((out.push ⟨i,t,cap,3,32⟩).push ⟨i,t,cap,0,32⟩).push ⟨i,t,cap,2,32⟩).push ⟨i,t,cap,1,32⟩

theorem live_twice (f g : Acc → Acc) (a : Acc) :
    live f (live g a) = live (fun x => live f (g x)) a := by
  by_cases h : (a.status != 0)=true <;> simp only [live,h,if_true,Bool.false_eq_true,if_false]

theorem four_ok (fn : Callback) (seed : Acc) (out : Array Move) (i k a t cap : Nat) :
    feed fn seed (emitFour out i t cap) =
    live (promotions (liftMove fn) i k a t cap) (feed fn seed out) := by
  simp only [emitFour,feed_push]
  rw [live_twice,live_twice,live_twice]
  rfl

def emitTarget (b : Board) (g : Geo) (occ : U) (i k a t : Nat) (out : Array Move) :=
  if g.between[a*64+t]! &&& occ != 0 then out else
  let cap := b.who (if k==5 && t==b.ep then t ^^^ 8 else t)
  if k==5 && (t<8 || t≥56) then emitFour out i t cap
  else out.push ⟨i,t,cap,6,32⟩

def callTarget (fn : VisitMove) (b : Board) (i k a t : Nat) (s : Acc) :=
  let cap := b.who (if k==5 && t==b.ep then t ^^^ 8 else t)
  if k==5 && (t<8 || t≥56) then promotions fn i k a t cap s
  else fn i k a t cap 6 32 s

theorem targets_ok (fn : Callback) (seed : Acc) (out : Array Move)
    (b : Board) (g : Geo) (occ : U) (i k a fuel : Nat) (x : U) :
    feed fn seed (walk (emitTarget b g occ i k a) fuel x out) =
      live (targets (liftMove fn) b g occ i k a fuel x) (feed fn seed out) := by
  induction fuel generalizing x out with
  | zero =>
    rw [walk_zero,live,targets]
    split <;> rfl
  | succ n ih =>
    rw [walk_succ]
    by_cases z : (x==0)=true
    · rw [if_pos z,live,targets,if_pos z]
      split <;> rfl
    rw [if_neg z,ih]
    by_cases bad : (g.between[a*64+lsb x]! &&& occ != 0)=true
    · rw [emitTarget,if_pos bad]
      unfold live
      split
      · rfl
      · rw [targets,if_neg z]; simp only [bad,if_true]
    have one : feed fn seed (emitTarget b g occ i k a (lsb x) out) =
        live (callTarget (liftMove fn) b i k a (lsb x)) (feed fn seed out) := by
      rw [emitTarget,if_neg bad]
      unfold callTarget
      dsimp only
      split
      · rw [four_ok fn seed out i k a]
      · rw [feed_push]; rfl
    rw [one]
    by_cases halt : ((feed fn seed out).status != 0)=true
    · simp only [live,halt,if_true]
    rw [live,live,if_neg halt,live,if_neg halt,targets,if_neg z]
    simp only [bad,Bool.false_eq_true,if_false,byte_eq,callTarget,Board.who]

#print axioms targets_ok

def emitSource (b : Board) (g : Geo) (c : Nat) (occ take allowed : U) (a : Nat) (out : Array Move) :=
  let i := b.who a
  let k := b.kind i
  let cand := if k==5 then
      (g.go[(5+c)*64+a]! &&& (~~~occ)) ||| (g.take[c*64+a]! &&& take)
    else g.go[k*64+a]!
  walk (emitTarget b g occ i k a) 64 (cand &&& allowed) out

def fire (fn : VisitMove) (b : Board) (g : Geo) (c : Nat) (occ take allowed : U)
    (a i k : Nat) : Acc → Acc :=
  let cand := if k==5 then
      (g.go[(5+c)*64+a]! &&& (~~~occ)) ||| (g.take[c*64+a]! &&& take)
    else g.go[k*64+a]!
  targets fn b g occ i k a 64 (cand &&& allowed)

theorem call_ok (fn : Callback) (seed : Acc) (out : Array Move)
    (b : Board) (g : Geo) (c : Nat) (occ take allowed : U) (a : Nat) :
    feed fn seed (emitSource b g c occ take allowed a out) =
    live (fire (liftMove fn) b g c occ take allowed a (b.idx.get! a).toNat
      (b.idx.get! (96+(b.idx.get! a).toNat)).toNat) (feed fn seed out) := by
  unfold emitSource fire
  simp only [byte_eq,Board.who,Board.kind]
  rw [targets_ok]

theorem fire_step (fn : VisitMove) (b : Board) (g : Geo) (c : Nat)
    (occ take allowed : U) (n : Nat) (x : U) (s : Acc) (z : ¬(x==0)=true) :
    sources fn b g c occ take allowed (n+1) x s =
    live (sources fn b g c occ take allowed n (eraseLow x))
      (fire fn b g c occ take allowed (lsb x) (b.idx.get! (lsb x)).toNat
       (b.idx.get! (96+(b.idx.get! (lsb x)).toNat)).toNat s) := by
  rw [sources,if_neg z]
  rfl

theorem sources_ok (fn : Callback) (seed : Acc) (out : Array Move)
    (b : Board) (g : Geo) (c : Nat) (occ take allowed : U) (fuel : Nat) (x : U) :
    feed fn seed (walk (emitSource b g c occ take allowed) fuel x out) =
      live (sources (liftMove fn) b g c occ take allowed fuel x) (feed fn seed out) := by
  induction fuel generalizing x out with
  | zero =>
    rw [walk_zero,live,sources]
    split <;> rfl
  | succ n ih =>
    rw [walk_succ]
    by_cases z : (x==0)=true
    · rw [if_pos z,live,sources,if_pos z]
      split <;> rfl
    rw [if_neg z,ih,call_ok,live_twice]
    by_cases halt : ((feed fn seed out).status != 0)=true
    · simp only [live,halt,if_true]
    rw [live,if_neg halt]
    conv => rhs; rw [live,if_neg halt,fire_step _ _ _ _ _ _ _ _ _ _ z]

def emitCastle (b : Board) (g : Geo) (c : Nat) (occ dst : U) (j : Nat) (out : Array Move) :=
  if b.flags &&& (1 <<< (j+2*c)) == 0 then out else
  let rook := 7*j+16*c
  let king := 4+16*c
  let a := b.pos king
  let t := if j==0 then a-2 else a+2
  if dst &&& sq t != 0 && g.between[a*64+b.pos rook]! &&& occ == 0 &&
      !b.check g c && !b.attacked g ((a+t)/2) c then
    out.push ⟨king,t,32,6,rook⟩
  else out

theorem castle_ok (fn : Callback) (seed : Acc) (out : Array Move)
    (b : Board) (g : Geo) (c : Nat) (occ dst : U) (j : Nat)
    (hc : c=0 ∨ c=1) (hj : j=0 ∨ j=1) :
    feed fn seed (emitCastle b g c occ dst j out) =
      live (castle (liftMove fn) b g c occ dst j) (feed fn seed out) := by
  have rights : (1:Nat) <<< (j+2*c) =
      (if c==0 then (if j==0 then 1 else 2) else (if j==0 then 4 else 8)) := by
    rcases hc with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
  unfold emitCastle live castle
  simp only [rights, apply_ite (feed fn seed),feed_push,live,liftMove]
  by_cases h : ((feed fn seed out).status != 0) = true
  · simp [h]
  · simp [h]

def collect (b : Board) (g : Geo) (c : Nat) (src dst : U) :=
  let own := b.ours c
  let opp := b.ours (1-c)
  let occ := own ||| opp
  let allowed := dst &&& (~~~(own ||| b.ki))
  let out := walk (emitSource b g c occ (opp ||| b.epBit) allowed) 64 (own &&& src) #[]
  if b.flags &&& (3 <<< (2*c)) != 0 && src &&& own &&& b.ki != 0 then
    emitCastle b g c occ dst 1 (emitCastle b g c occ dst 0 out)
  else out

end BitSearch.Fast
