import Stalemate.Constructive.Lists
import Stalemate.Bounds.Travel.Amortized
import Stalemate.Generation.Keys.KeyStrong
import Stalemate.Bounds.Travel.PointBarrier

namespace Chess.Routes
open Kind Ledger Endpoint Reconstruct
variable {p q : Pos} {l out : Labels} {k : Kind} {m : Move} {key : List Int}
  {v : Potential} {f : Sq → Nat} {ms : List Move} {d a opening n : Nat}

/-- A successful history of at most n plies for the stated first 16 fields.
    The bottom player may have moved first or second. -/
def Realizes (n : Nat) (key : List Int) : Prop :=
  ∃ (p q : Pos) (ms : List Move) (out : Labels), (p=start ∨ p=darkStart) ∧
    ms.length ≤ n ∧ play p ms=some q ∧ Trace 5 p birth ms q out ∧
    q.turn=white ∧ stale q=true ∧ signature q out=key

def minimumSpend (key : List Int) : Nat :=
  min (Keys.spend key none) (min (Keys.spend key (some true)) (Keys.spend key (some false)))

def lowerLoad (key : List Int) := (minimumSpend key : Int) + lossTarget key

theorem loading (g : Valid 5 q.board out) {cs : Option Bool} (sh : Shared cs q out) :
    lowerLoad (signature q out) ≤ load q.board out := by
  have cost := Keys.spend_le g sh
  unfold lowerLoad minimumSpend load
  rw [Keys.loss_exact g]
  rcases cs with _ | (_ | _) <;> omega

/-- A bound for all histories fitting the data. The first top-side
    move is budgeted separately. -/
def allowance (key : List Int) (n a d opening : Nat) (v : Potential) : Int :=
  bank v start.board - 16*(d:Int) + (d:Int)*(n-1 : Nat) + (a:Int)*((n-1)/2 : Nat)
    + opening - (d:Int)*lowerLoad key

theorem upper_bank (tr : Trace 5 p birth ms q out) (init : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (turn : q.turn=white) (cap : ms.length ≤ n)
    (rate : Rate (signature q out) v f) (fee : safeFee (signature q out) f a d=true)
    (first : OpenBound v opening) :
    bank v q.board ≤ allowance (signature q out) n a d opening v := by
  have high := global tr init len turn rate fee first
  have g : Valid 5 p.board birth := by rcases init with rfl|rfl <;> exact initial_valid 5
  obtain ⟨_,cs,sh⟩ := tr.from_start init
  have charge := loading (history tr g turn).1 sh
  have startCost : load start.board birth = -16 := by
    unfold load; rw [initial_mass 5 (by decide),initial_mass 5 (by decide)]; rfl
  have h := Int.mul_le_mul_of_nonneg_left charge (Int.ofNat_nonneg d)
  have a1 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
    (by omega : (ms.length-1)/2 ≤ (n-1)/2)) (Int.ofNat_nonneg a)
  have d1 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
    (by omega : ms.length-1 ≤ n-1)) (Int.ofNat_nonneg d)
  unfold combined at high
  rw [startCost,Int.mul_neg,Int.mul_comm _ 16] at high
  unfold allowance; omega

def Required (key : List Int) (v : Potential) (points : Int) : Prop :=
  ∀ {q : Pos} {l : Labels}, Valid 5 q.board l → Terminal q → signature q l=key →
    points ≤ bank v q.board

theorem reject {points : Int} (rate : Rate key v f) (fee : safeFee key f a d=true)
    (first : OpenBound v opening) (must : Required key v points)
    (gap : allowance key n a d opening v < points) : ¬Realizes n key := by
  rintro ⟨p,q,ms,out,init,cap,run,tr,turn,st,rfl⟩
  have early : possibleAt ms.length := by
    rcases init with rfl|rfl
    · exact ⟨ms,rfl,by simp [endsStale,run,st]⟩
    · exact (dark_iff _).mpr ⟨ms,q,rfl,run,st⟩
  have ten := lower_ten early
  have g : Valid 5 p.board birth := by rcases init with rfl|rfl <;> exact initial_valid 5
  have demand := must (history tr g turn).1 (terminal init run turn st) rfl
  have top := upper_bank tr init (by omega) turn cap rate fee first
  omega

theorem excluded_scan (no : ¬Realizes n key) (init : p=start ∨ p=darkStart)
    {depth : Nat} (cap : depth ≤ n) : scan (fromFields key) depth p birth=false := by
  cases h : scan (fromFields key) depth p birth with
  | false => rfl
  | true =>
    obtain ⟨moves,z,y,len,game,tr,turn,st,accept⟩ := scan_sound h
    simp only [accepts,fromFields,Bool.and_eq_true,decide_eq_true_eq] at accept
    exact (no ⟨p,z,moves,y,init,by omega,game,tr,turn,st,accept.1⟩).elim

theorem costs_two {as : List Sq}
    (nd : as.Nodup) (each : ∀ t ∈ as, t ∈ squares ∧ 2 ≤ score v t (q.board t)) :
    2 * (as.length : Int) ≤ bank v q.board := by
  unfold bank total
  generalize e : squares = xs
  have ready : ∀ t ∈ as, t ∈ xs ∧ 2 ≤ score v t (q.board t) := by rw [←e]; exact each
  clear e each
  induction xs generalizing as with
  | nil =>
    cases as with
    | nil => simp
    | cons t ts => exact (List.not_mem_nil (ready t (by simp)).1).elim
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases hx : x ∈ as
    · have h := ih (nd.erase x) (by
        intro s hs
        have e := nd.finite_mem_erase_iff.mp hs
        exact ⟨(List.mem_cons.mp (ready _ e.2).1).resolve_left e.1,(ready _ e.2).2⟩)
      have price := (ready x hx).2
      rw [List.finite_length_erase_of_mem hx] at h; omega
    · have h := ih nd (by
        intro s hs
        have tie : s ≠ x := by intro d; subst s; contradiction
        exact ⟨(List.mem_cons.mp (ready s hs).1).resolve_left tie,(ready s hs).2⟩)
      have zero := pos v x (q.board x); omega

def pairTest (key : List Int) (n i j : Nat) : Bool :=
  decide (supported i ∧ supported j ∧ i≠j) &&
  safeFee key (Routes.tariff i j) 0 1 &&
  (Keys.strongFronts key).contains (i,2) && (Keys.strongFronts key).contains (j,2) &&
  decide (allowance key n 0 1 0 (barrier i j) < 4)

theorem pair_reject {i j : Nat} (test : pairTest key n i j = true) : ¬Realizes n key := by
  simp only [pairTest,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at test
  obtain ⟨⟨⟨⟨⟨hi,hj,ne⟩,fee⟩,one⟩,two⟩,gap⟩ := test
  apply reject (rate_check (pair_check hi hj)) fee (opening_zero (pair_opening i j)) _ gap
  intro q l g h e
  subst key
  apply costs_two (as:=[(i,2),(j,2)]) (by simp [ne])
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · obtain ⟨hs,z,occ⟩ := Keys.strongFront_enemy g h one
    exact ⟨hs,by simp [score,occ,black,barrier,onThird,active]⟩
  · obtain ⟨hs,z,occ⟩ := Keys.strongFront_enemy g h two
    exact ⟨hs,by simp [score,occ,black,barrier,onThird,active]⟩

#print axioms pair_reject
end Chess.Routes
