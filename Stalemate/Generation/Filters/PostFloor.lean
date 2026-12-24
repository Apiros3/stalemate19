import Stalemate.Generation.Filters.PostWeighted
import Stalemate.Generation.Cover.CoverChoice
namespace Chess.Post.Tables
open Ledger Kind Cpp Generator.Cpp.Cover

set_option maxHeartbeats 0
set_option maxRecDepth 65536

variable {s o x : Sq} {k : Kind} {δ : Sq → Nat} {strong : Bool}

theorem low_table (on : s ∈ squares) : cheap s ≤ 2 ∧ (6≤s.2 → cheap s=0) := by
  have check : (squares.all fun s => decide (cheap s ≤ 2 ∧ (6≤s.2 → cheap s=0)))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check s on)

theorem home_table (file : o.1<8) (row : o.2=0) (pos : s ∈ origins) :
    cheap s ≤ ride (baseKind o.1) o s := by
  have check : (origins.all fun h => files.all fun x =>
    decide (cheap h ≤ ride (baseKind x) (x,0) h))=true := by decide +kernel
  obtain ⟨x,y⟩ := o
  change y=0 at row
  subst y
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check s pos) x
    (List.mem_range.mpr file))

theorem ride_pos (on : s ∈ squares) (low : s.2<6) (orig : o ∈ squares)
    (rk : o.2=0) (k : Kind) : 0<ride k o s := by
  have pos (a : Sq) (ha : a ∈ squares) (high : a.2=7) (z : Kind) : 0<distance z s a := by
    by_cases same : distance z s a=0
    · have eq := (distance_zero on ha).mp same
      rw [←eq] at high
      omega
    omega
  have p1 := pos (0,7) (by decide) rfl rook
  have p2 := pos (3,7) (by decide) rfl rook
  have p3 := pos (7,7) (by decide) rfl rook
  have p4 := pos (5,7) (by decide) rfl rook
  have p5 := pos (4,7) (by decide) rfl king
  have p6 := pos (mirrorSq o) ((mirror_mem _).mpr orig) (by simp [mirrorSq,rk,flipRank]) k
  unfold ride
  split
  · split <;> omega
  split <;> omega

theorem spot {h : Sq} (mem : h ∈ landings δ) :
    h ∈ origins ∧ h ∈ squares ∧ h.2≤1 := by
  have found := (List.mem_filter.mp mem).1
  refine ⟨found,?_⟩
  simp only [origins,List.mem_append,files,List.mem_map,List.mem_range] at found
  rcases found with ⟨_,u,rfl⟩|⟨_,u,rfl⟩ <;> rw [mem_squares] <;> simp [u]

theorem advance_floor (atX : x ∈ squares) (small : x.2<6)
    (fixed : δ x=1) (ha : o ∈ squares) (rk : o.2=0) (k : Kind) :
    1+strong.toNat ≤ value strong δ k o x := by
  apply bound_cheapest
  · have := ride_pos atX small ha rk k
    cases strong <;> simp [direct,fee] <;> omega
  intro h hh
  obtain ⟨_,on,low⟩ := spot hh
  have := ride_pos on (by omega) ha rk k
  cases strong <;> simp [visit,direct,fee,fixed] <;> omega

theorem low_floor (atX : x ∈ squares) (ha : o ∈ squares) (rk : o.2=0) :
    cheap x ≤ value true δ (baseKind o.1) o x := by
  obtain ⟨lo,high⟩ := low_table atX
  by_cases bottom : 6≤x.2
  · rw [high bottom]; omega
  apply bound_cheapest
  · have := ride_pos atX (by omega) ha rk (baseKind o.1)
    simp [direct,fee]; omega
  intro h hh
  obtain ⟨home,on,low⟩ := spot hh
  have pos := ride_pos on (by omega) ha rk (baseKind o.1)
  have cheapHere := home_table ((mem_squares _).mp ha).1 rk home
  by_cases eq : x=h
  · subst x; simp [visit,direct,fee]; omega
  have far : distance (baseKind o.1) x h ≠ 0 := fun z =>
    eq ((distance_zero atX on).mp z)
  simp [visit,direct,fee,extra]
  omega

#print axioms low_floor
end Chess.Post.Tables
