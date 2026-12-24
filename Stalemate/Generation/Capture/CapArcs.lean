import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Capture.CapWave
import Stalemate.Search.Reference.SearchPriceCheck

/-! Geometry of a single wave. Black castles use king seeds of price two
    and free rook seeds. They are not ordinary `visit` arcs. Every other
    legal edge is present, even for en passant and a double pawn advance. -/
namespace Chess.Post.Capture
open Ledger Cpp Kind

def clearWay (f : Surface) (k : Kind) (s t : Sq) : Bool :=
  match k with
  | pawn => decide (s.1=t.1 ∧ s.2=t.2+2) == false || !f.wall (s.1,5)
  | rook | bishop | queen => squares.all fun u => !between s t u || !f.wall u
  | _ => true

def weight (f : Surface) (k : Kind) (s t : Sq) : Nat :=
  if k=pawn ∧ s.1=t.1 then 2 else min 2 (f.death t)

def arc (f : Surface) (k : Kind) (s t : Sq) : Nat :=
  if s≠t ∧ Routes.shape k s t=true ∧ isCastle k ⟨s,t,queen⟩=false ∧
      f.wall t=false ∧ clearWay f k s t=true then weight f k s t else Wave.top

variable {p : Pos} {k : Kind} {m : Move} {f : Surface} {s t : Sq}

theorem destination (ok : allowed p k m=true)
    (side : p.turn=black) (post : Fixed f (after p k m))
    (no : isCastle k m≠true) : f.wall m.dst=false := by
  apply Bool.eq_false_iff.mpr
  intro blocked
  obtain ⟨z,h⟩ := post _ (moveData ok).2.1 blocked
  simp only [after,if_neg no] at h
  by_cases ep : takeEP p k m=true
  · by_cases same : m.dst.2=m.src.2 <;> simp [ep,same,shift,side,black,white] at h
  · simp [ep,shift,side,black,white] at h

theorem route (ok : allowed p k m=true) (side : p.turn=black)
    (pre : Fixed f p) (post : Fixed f (after p k m)) :
    clearWay f k m.src m.dst=true := by
  by_cases pawnMove : k=pawn
  · subst k
    by_cases twoRanks : m.src.1=m.dst.1 ∧ m.src.2=m.dst.2+2
    · obtain ⟨same,double⟩ := twoRanks
      have pass : graph f pawn m := by
        refine ⟨?_,p,side,ok,pre,post,fun _ h => False.elim (h same)⟩
        intro _
        have shape := Routes.shape_of_move ok side
        simp [Routes.shape,same,home,front,nextRank,black,double] at shape
        arith
      have allow := shape_permit pass
      simp [permit,same,double] at allow
      simp [clearWay,same,double,allow]
    · simp [clearWay,twoRanks]
  have allow := shape_permit (f:=f) (k:=k) (m:=m)
    ⟨fun h => False.elim (pawnMove h),p,side,ok,pre,post,fun h => False.elim (pawnMove h)⟩
  cases k with
  | pawn => contradiction
  | king | knight => rfl
  | queen | bishop | rook =>
    exact ((Bool.and_eq_true ..).mp allow).2

theorem actual_arc (ok : allowed p k m=true) (side : p.turn=black)
    (pre : Fixed f p) (post : Fixed f (after p k m))
    (no : isCastle k m≠true) :
    arc f k m.src m.dst = weight f k m.src m.dst := by
  have ne : isCastle k ⟨m.src,m.dst,queen⟩=false := Bool.eq_false_iff.mpr no
  exact if_pos ⟨(moveData ok).2.2.2,Routes.shape_of_move ok side,ne,
    destination ok side post no,route ok side pre post⟩

def High (f : Surface) := ∀ t : Sq, 2 ≤ t.2 → 1 ≤ f.death t

def floor (k : Kind) (s : Sq) : Nat :=
  if k=pawn then
    if s.2≥6 then 0 else if s.2≥4 then 1 else if s.2=3 then 2 else 3
  else if 2≤s.2 ∧ s.2<6 then 1 else 0

theorem floor_small (k : Kind) (s : Sq) : floor k s ≤ 3 := by
  unfold floor
  repeat' first | arith | split

theorem floor_arc (hi : High f) (k : Kind) : Wave.Closed (arc f k) (floor k) := by
  intro s _ t _
  have bound := floor_small k t
  have pos : 2 ≤ t.2 → 1 ≤ f.death t := hi t
  unfold arc
  split
  · next edge =>
    by_cases isPawn : k=pawn
    · subst k
      have shape := edge.2.1
      have progress : t.2+1=s.2 ∨ (s.2=6 ∧ t.2=4) := by
        simp only [Routes.shape] at shape
        split at shape <;> simp [nextRank,home,front,black] at shape <;> arith
      simp only [floor,if_true,weight,true_and]
      repeat' first | arith | split
    · simp only [floor,if_neg isPawn,weight,isPawn,false_and,if_false]
      repeat' first | arith | split
  · unfold Wave.top; arith

#print axioms actual_arc
#print axioms floor_arc
end Chess.Post.Capture
