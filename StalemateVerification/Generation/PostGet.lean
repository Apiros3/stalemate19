import PostImprove
namespace Chess.Post.Tables
open Ledger Kind Cpp
variable {s o h : Sq} {k : Kind} {δ : Sq → Nat} {strong : Bool}
  {cap : Nat} {tag : Tag}

def pawnVisit (strong : Bool) (δ : Sq → Nat) (x : Nat) (h s : Sq) :=
  fee strong (pawnD x h) - 1 + (if h=s then 0 else 50) + δ s

/-- An unpromoted pawn only has a feasible home predecessor when the
    predecessor is the target itself. All other pairs have reverse
    rank order or zero height and a nonzero file difference. -/
def betweenPawns (a b : Sq) :=
  if a=b then 0 else
  if b.2<a.2 ∧ deltaCoord a.1 b.1 ≤ a.2-b.2 then
    (a.2-b.2) - (if a.2=6 ∧ deltaCoord a.1 b.1+2 ≤ a.2-b.2 then 1 else 0)
  else 50

theorem pawn_tail (mem : h∈landings δ) (low : 1≤s.2) :
    betweenPawns h s = if h=s then 0 else 50 := by
  have rank := (spot mem).2.2
  simp [betweenPawns,show ¬s.2<h.2 by omega]

theorem pawn_get (x : Nat) (on : s∈squares) (high : ∀ a : Sq, 2≤a.2 → δ a=1)
    (cap : fee strong (pawnD x s)≤18) :
    get (fun h => pawnVisit strong δ x h s) (fee strong (pawnD x s)) (landings δ) 9 0 =
    pawnRate strong δ x s := by
  let d := fee strong (pawnD x s)
  let f := fun h => pawnVisit strong δ x h s
  have result : cheapest f d (landings δ) = pawnRate strong δ x s := by
    apply Nat.le_antisymm
    · obtain ⟨base,via⟩ := cheapest_bound f d (landings δ)
      by_cases free : δ s=0
      · have lo : s.2<2 := by
          by_cases lo : s.2<2
          · exact lo
          have := high s (by omega); omega
        have file := ((mem_squares _).mp on).1
        have mem : s∈origins := by
          simp only [origins,List.mem_append,files,List.mem_map,List.mem_range,Prod.ext_iff]
          by_cases z : s.2=0
          · exact .inl ⟨_,file,rfl,z.symm⟩
          exact .inr ⟨_,file,rfl,by omega⟩
        have last := via s (List.mem_filter.mpr ⟨mem,decide_eq_true free⟩)
        simpa [f,pawnVisit,pawnRate,free] using last
      simpa [pawnRate,free] using base
    · apply bound_cheapest
      · unfold pawnRate d; split <;> omega
      intro h _
      by_cases eq : h=s
      · subst h; unfold pawnRate f pawnVisit
        simp only [if_true]; split <;> omega
      simp only [f,pawnVisit,if_neg eq,pawnRate]
      split <;> omega
  have fits : d ≤ cheapest f d (landings δ)+8 := by
    rw [result]
    unfold pawnRate d; split <;> omega
  exact (get_nine fits).1.trans result

set_option maxRecDepth 16384
set_option maxHeartbeats 25000000
theorem large_check : (files.all fun x => squares.all fun t =>
    decide (7 < ride (baseKind x) (x,0) t →
      baseKind x=bishop ∧ colour t≠colour (x,7)))=true := by decide +kernel

theorem impossible (on : s∈squares) (file : o.1<8) (row : o.2=0)
    (z : k=baseKind o.1) (tooBig : 18<direct strong k o s) :
    18<value strong δ k o s := by
  obtain ⟨x,y⟩ := o
  change y=0 at row; subst y
  change k=baseKind x at z
  have long : 7 < ride (baseKind x) (x,0) s := by
    rw [z] at tooBig
    unfold direct fee at tooBig; split at tooBig <;> omega
  have lim := List.all_eq_true.mp
    (List.all_eq_true.mp large_check x (List.mem_range.mpr file)) s on
  obtain ⟨b,diff⟩ := (of_decide_eq_true lim) long
  rw [z,b] at tooBig ⊢
  apply bound_cheapest (n:=19) tooBig
  intro h _
  by_cases equal : colour h=colour (x,7)
  · have ne : colour s≠colour h := by rw [equal]; exact diff
    cases strong <;> simp [visit,extra,distance,officerDistance,ne] <;> omega
  · cases strong <;>
      simp [visit,direct,fee,ride,distance,officerDistance,mirrorSq,flipRank,equal] <;> omega

/-- Query the nine improvement masks after the over-budget guard. -/
def queried (strong : Bool) (δ : Sq → Nat) (s : Sq) (k : Kind) : Tag → Nat
  | none => promo strong
  | some o =>
    if k=pawn then
      let d := fee strong (pawnD o.1 s)
      if 18<d ∨ s.2=0 ∨ 7≤s.2 then 100 else
        get (fun h => pawnVisit strong δ o.1 h s) d (landings δ) 9 0
    else
      let d := direct strong k o s
      if 18<d then 100 else
        get (fun h => visit strong δ k o h s) d (landings δ) 9 0

theorem affordable (on : s∈squares) (high : ∀ a : Sq, 2≤a.2 → δ a=1)
    (legal : authentic s k tag) (limit : cap≤18) :
    (queried strong δ s k tag ≤ cap ↔ rate strong δ s k tag ≤ cap) ∧
    (rate strong δ s k tag ≤ cap → queried strong δ s k tag = rate strong δ s k tag) := by
  cases tag with
  | none => exact ⟨Iff.rfl,fun _ => rfl⟩
  | some a =>
    obtain ⟨orig,mode⟩ := legal
    rcases mode with ⟨row,rfl⟩|⟨_,rfl,lo,hi⟩
    · have np : baseKind a.1 ≠ pawn := by unfold baseKind; repeat first | split | decide
      simp only [queried,rate,if_neg np]
      have file := ((mem_squares _).mp (Deaths.birth_row orig).1).1
      split
      · next long =>
        have := impossible (δ:=δ) on file row rfl long
        omega
      · next valid =>
        rw [officer_get on file row rfl (Nat.le_of_not_gt valid)]
        simp
    · simp only [queried,rate,if_true]
      split
      · next long =>
        have step : 18 < fee strong (pawnD a.1 s) := by omega
        have large : 18 < pawnRate strong δ a.1 s := by
          have far : pawnD a.1 s=50 := by
            simp only [fee,pawnD] at step ⊢
            split <;> (try split) <;> split at step <;> omega
          cases strong <;> simp [pawnRate,fee,far]; all_goals split <;> omega
        omega
      · next valid =>
        rw [pawn_get a.1 on high (by omega : fee strong (pawnD a.1 s)≤18)]
        simp

#print axioms affordable
end Chess.Post.Tables
