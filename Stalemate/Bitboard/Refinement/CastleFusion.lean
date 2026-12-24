import Stalemate.Bitboard.Refinement.StreamFusion
namespace BitSearch.Fast
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

def kingId (c : Nat) := 4+16*c
def rookId (c j : Nat) := 7*j+16*c
def kingEnd (b : Board) (c j : Nat) :=
  if j==0 then b.pos (kingId c)-2 else b.pos (kingId c)+2

def disabled (b : Board) (c : Nat) (src : U) :=
  b.flags &&& (if c==0 then 3 else 12) == 0 || b.ours c &&& src &&& b.ki == 0

def castleAt (f : VisitMove) (b : Board) (geo : Geo) (c : Nat) (src dst : U) (j : Nat) (z : Acc) :=
  if disabled b c src then z else castle f b geo c (b.ours c ||| b.ours (1-c)) dst j z

def CastleEq (f g : VisitMove) (b : Board) (geo : Geo) (c : Nat) (src dst sx dx : U) :=
  ∀ j, j=0 ∨ j=1 → ∀ z : Acc, z.status=0 →
    castleAt f b geo c (src &&& sx) (dst &&& dx) j z =
    castleAt g b geo c src dst j z

def finishCastle (fn : VisitMove) (b : Board) (geo : Geo) (c : Nat) (src dst : U) (z : Acc) :=
  live (castleAt fn b geo c src dst 1) (live (castleAt fn b geo c src dst 0) z)

theorem doCastle (fn : VisitMove) (b : Board) (geo : Geo) (c : Nat) (src dst : U) (z : Acc) :
    (if z.status != 0 || b.flags &&& (if c==0 then 3 else 12) == 0 ||
        b.ours c &&& src &&& b.ki == 0 then z else
     let long := castle fn b geo c (b.ours c ||| b.ours (1-c)) dst 0 z
     if long.status != 0 then long else castle fn b geo c (b.ours c ||| b.ours (1-c)) dst 1 long) =
    finishCastle fn b geo c src dst z := by
  rw [Bool.or_assoc]
  change (if z.status != 0 || disabled b c src then z else _) = _
  cases hz : z.status != 0 <;> cases hd : disabled b c src <;>
    simp only [finishCastle,live,castleAt,hz,hd,Bool.false_or,Bool.true_or,Bool.false_eq_true,
      if_true,if_false]

theorem stream_normal (fn : VisitMove) (b : Board) (geo : Geo) (c : Nat) (src dst : U) (z : Acc) :
    stream fn b geo c src dst z =
    finishCastle fn b geo c src dst
      (sources fn b geo c (b.ours c ||| b.ours (1-c)) (b.ours (1-c) ||| b.epBit)
        (dst &&& (~~~(b.ours c ||| b.ki))) 64 (b.ours c &&& src) z) := by
  rw [←doCastle]; rfl

theorem stream_restrict (f g : VisitMove) (b : Board) (geo : Geo) (c : Nat) (src dst sx dx : U)
    (reg : RegularEq f g b geo c (b.ours c ||| b.ours (1-c)) (b.ours (1-c) ||| b.epBit) src dst sx dx) (cast : CastleEq f g b geo c src dst sx dx)
    (s : Acc) (ok : s.status=0) :
    stream f b geo c (src &&& sx) (dst &&& dx) s = stream g b geo c src dst s := by
  have st (j : Nat) (hj : j=0 ∨ j=1) :
      live (castleAt f b geo c (src &&& sx) (dst &&& dx) j) =
      live (castleAt g b geo c src dst j) := by
    funext a
    by_cases ha : a.status=0
    · simp only [live,ha,bne_self_eq_false,Bool.false_eq_true,if_false,cast j hj _ ha]
    · simp [live,ha]
  rw [stream_normal,stream_normal,compare_sources _ _ _ _ _ _ _ _ _ _ _ reg _ ok,
      finishCastle,finishCastle,st _ (.inl rfl),st _ (.inr rfl)]

#print axioms stream_restrict
end BitSearch.Fast
