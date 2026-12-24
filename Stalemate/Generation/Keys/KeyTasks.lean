import Stalemate.Generation.Keys.KeyStrong
import Stalemate.Generation.Endpoint.MobCoverage

/-! Checks and prices for endpoint tasks. Each priced task needs a
    real Black witness. A Black man can earn several prices at once.
    Scores add over task indices, so duplicate tasks are safe as well. -/
namespace Chess.Keys
open Kind Ledger Endpoint Reconstruct

inductive Job where
  | block (t : Sq)
  | defend (t : Sq)
  deriving DecidableEq, Repr

abbrev Plan := List (Job × Nat)

def close (s t : Sq) : Bool :=
  decide ((s.1 ≤ t.1+1 ∧ t.1 ≤ s.1+1) ∧ (s.2 ≤ t.2+1 ∧ t.2 ≤ s.2+1))

def validJob (key : List Int) : Job → Bool
  | .block t => (strongFronts key).contains t
  | .defend t => inside t && decide (t≠royalSquare key) && close (royalSquare key) t &&
      !(survivors key).contains t

def validPlan (key : List Int) (xs : Plan) : Bool := xs.all fun x => validJob key x.1

def barriers (key : List Int) : List Sq :=
  (survivors key ++ strongFronts key).filter fun t => decide (t≠royalSquare key)

def reach (z : Kind) (s t : Sq) : Bool :=
  decide (s≠t) && match z with
  | pawn => nextRank black s.2 t.2 && one s.1 t.1
  | knight => (one s.1 t.1 && two s.2 t.2) || (two s.1 t.1 && one s.2 t.2)
  | bishop => diag s t
  | rook => orth s t
  | queen => orth s t || diag s t
  | king => near s.1 t.1 && near s.2 t.2

def allowedSource (key : List Int) (z : Kind) (s : Sq) : Bool :=
  !(survivors key).contains s &&
    !(reach z s (royalSquare key) &&
     (decide (z=pawn ∨ z=knight) || close s (royalSquare key)))

def covers (key : List Int) (z : Kind) (s : Sq) : Job → Bool
  | .block t => decide (s=t)
  | .defend t => reach z s t && !(barriers key).any (between s t)

def earns (key : List Int) (x : Job × Nat) (z : Kind) (s : Sq) : Nat :=
  if allowedSource key z s && covers key z s x.1 then x.2 else 0

def demand (xs : Plan) : Nat := (xs.map Prod.snd).sum

def reward (key : List Int) (xs : Plan) (z : Kind) (s : Sq) : Nat :=
  if allowedSource key z s then
    (xs.map (fun x => if covers key z s x.1 then x.2 else 0)).sum
  else 0

def sumB (q : Pos) (f : Kind → Sq → Nat) : Int :=
  Ledger.total (fun s => match q.board s with | some (false,z) => (f z s : Int) | _ => 0)

variable {s t : Sq} {q : Pos} {l : Labels} {z : Kind}

theorem reach_empty : reach z s t = attacks (fun _ => none) black z s t := by
  have clear0 : clear (fun _ => none) s t = true :=
    (clear_iff ..).mpr (fun _ _ _ => rfl)
  cases z <;> simp [reach,attacks,clear0]

theorem source_ok (g : Valid 5 q.board l) (h : Terminal q)
    (hs : s ∈ squares) (atS : q.board s=some (black,z)) :
    allowedSource (signature q l) z s = true := by
  have foreign : ¬Friendly q s := by
    rintro ⟨k,w⟩
    rw [atS] at w
    simp [white,black] at w
  have check := h.no_check hs atS
  unfold Unscreenable Near at check
  simp only [allowedSource,king_eq g h,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,
    survivor_iff g,foreign,and_false,not_false_eq_true,true_and,reach_empty,Bool.or_eq_true,
    close,decide_eq_true_eq]
  exact fun ⟨hit,how⟩ => check ⟨hit,or_assoc.mp how⟩

theorem barrier (g : Valid 5 q.board l) (h : Terminal q)
    (mem : s ∈ barriers (signature q l)) :
    s ∈ squares ∧ s ≠ q.royal white ∧ q.board s ≠ none := by
  simp only [barriers,List.mem_filter,List.mem_append,king_eq g h,decide_eq_true_eq] at mem
  rcases mem with ⟨own|foe,ne⟩
  · obtain ⟨hs,k,occ⟩ := (survivor_iff g s).mp own
    exact ⟨hs,ne,by rw [occ]; simp⟩
  · obtain ⟨hs,k,occ⟩ := strongFront_enemy g h foe
    exact ⟨hs,ne,by rw [occ]; simp⟩

theorem mask_hit {b : List Sq} (on : ∀ u ∈ b, u ∈ squares)
    (hit : attacks (maskBoard b.contains) black z s t = true) :
    reach z s t = true ∧ ¬ (b.any (between s t) = true) := by
  have shape : attacks (fun _ => none) black z s t = true := attacks_thinner hit (fun _ _ _ => rfl)
  refine ⟨reach_empty.trans shape,?_⟩
  intro anyB
  obtain ⟨u,mem,midU⟩ := List.any_eq_true.mp anyB
  have blocked : clear (maskBoard b.contains) s t ≠ true := by
    intro c
    have empty := (clear_iff ..).mp c u (on _ mem) midU
    simp [maskBoard,mem] at empty
  cases z <;> simp [attacks,blocked] at hit
  all_goals simp only [between,mid,decide_eq_true_eq] at midU
  all_goals simp [one,two,near,nextRank,black] at hit
  all_goals omega

theorem supplied (g : Valid 5 q.board l) (h : Terminal q) {j : Job}
    (ok : validJob (signature q l) j=true) :
    ∃ s ∈ squares, ∃ z, q.board s=some (black,z) ∧ covers (signature q l) z s j=true := by
  cases j with
  | block t =>
    obtain ⟨hs,z,hit⟩ := strongFront_enemy g h (List.contains_iff_mem.mp ok)
    exact ⟨t,hs,z,hit,by simp [covers]⟩
  | defend t =>
    simp only [validJob,Bool.and_eq_true,inside,king_eq g h,close,decide_eq_true_eq,
      Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at ok
    obtain ⟨⟨⟨on,ne⟩,closeBy⟩,foreign⟩ := ok
    have ht := (mem_squares t).mpr on
    have no : ¬ Friendly q t := fun own => foreign ((survivor_iff g _).mpr ⟨ht,own⟩)
    obtain ⟨a,ha,z,_,_,atA,_,via⟩ := h.mob_source ht ne closeBy no
    have sub : ObstacleMask q (barriers (signature q l)).contains :=
      fun _ _ b => (barrier g h (List.contains_iff_mem.mp b)).2
    have path := mask_hit (fun _ mem => (barrier g h mem).1) (via _ sub)
    refine ⟨a,ha,z,atA,?_⟩
    simpa only [covers,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true] using path

theorem sumB_add (q : Pos) (f u : Kind → Sq → Nat) :
    sumB q (fun z s => f z s + u z s) = sumB q f + sumB q u := by
  unfold sumB
  rw [add_total]
  congr 1
  funext t
  cases q.board t with
  | none => rfl
  | some man =>
    obtain ⟨c,k⟩ := man
    cases c <;> simp

theorem sumB_one (f : Kind → Sq → Nat)
    (hs : s ∈ squares) (atS : q.board s=some (black,z)) : (f z s : Int) ≤ sumB q f := by
  have zero : total (fun _ => 0) = 0 := by decide +kernel
  rw [←Int.zero_add (f z s : Int),←zero]
  unfold sumB
  apply excess _ hs
  · simp [atS,black]
  · intro a _
    cases q.board a with
    | none => exact Int.le_refl _
    | some man => obtain ⟨c,k⟩ := man; cases c <;> simp

theorem sumB_mono {f u : Kind → Sq → Nat}
    (le : ∀ s ∈ squares, ∀ z, q.board s=some (black,z) → f z s ≤ u z s) : sumB q f ≤ sumB q u := by
  apply mono_total
  intro s hs
  cases e : q.board s with
  | none => exact Int.le_refl _
  | some man =>
    obtain ⟨c,k⟩ := man
    cases c
    · exact Int.ofNat_le.mpr (le s hs k e)
    · exact Int.le_refl _

theorem reward_cons (key : List Int) (x : Job × Nat) (xs : Plan) :
    reward key (x::xs) = fun z s => earns key x z s + reward key xs z s := by
  funext z s
  cases e : allowedSource key z s <;> simp [earns,reward,e]

theorem demand_bound (g : Valid 5 q.board l) (h : Terminal q)
    {xs : Plan} (ok : validPlan (signature q l) xs=true) :
    (demand xs : Int) ≤ sumB q (reward (signature q l) xs) := by
  induction xs with
  | nil =>
    change (0:Int) ≤ _
    apply nonneg_total
    intro a _
    cases q.board a with
    | none => exact Int.le_refl _
    | some man => obtain ⟨c,k⟩ := man; cases c <;> simp
  | cons x xs ih =>
    simp only [validPlan,List.all_cons,Bool.and_eq_true] at ok
    have head : validJob (signature q l) x.1=true := ok.1
    obtain ⟨s,hs,z,occ,hit⟩ := supplied g h head
    have payment := sumB_one (earns (signature q l) x) hs occ
    have atS : earns (signature q l) x z s = x.2 := by simp [earns,hit,source_ok g h hs occ]
    rw [atS] at payment
    rw [reward_cons,sumB_add]
    change ((x.2 + demand xs : Nat) : Int) ≤ _
    rw [Int.natCast_add]
    exact Int.add_le_add payment (ih ok.2)

#print axioms demand_bound
end Chess.Keys
