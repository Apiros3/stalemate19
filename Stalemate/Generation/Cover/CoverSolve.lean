import Stalemate.Generation.Cover.CoverChoice
namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section

/- Witness semantics of need() and search(). The first target of
   need() may be chosen in any order. Mandatory groups are charged
   relative to the blocker prepayment. -/
def firstBit (m : Mask) [DecidablePred m] := Branch.bitOrder.find? (fun t => decide (m t))

inductive Need (i : Input) : Mask → Int → Prop where
  | clear {m : Mask} {b : Int} (ok : 0≤b) (done : ∀ t, ¬m t) : Need i m b
  | follow {m : Mask} {b : Int} {t : Sq} {op : Op} (ok : 0≤b)
      (first : ∃ d : DecidablePred m, @firstBit m d=some t)
      (legal : optional i op) (hit : op.hits t) (fits : op.delta≤b)
      (tail : Need i (removes m op.hits) (b-op.delta)) : Need i m b

inductive Search (i : Input) : List Job → Mask → Int → Prop where
  | extras {m : Mask} {b : Int} (tail : Need i m b) : Search i [] m b
  | group {m : Mask} {b : Int} {j : Job} {js : List Job} {op : Op}
      (legal : allowed i j op) (nonneg : 0≤op.delta) (fits : op.delta≤b)
      (tail : Search i js (removes m op.hits) (b-op.delta)) : Search i (j::js) m b

def canCover (i : Input) (budget : Int) :=
  0 ≤ budget-total (advance i) ∧ Search i (jobs i) i.escape (budget-total (advance i))

structure Backed (i : Input) (q : Pos) (js : List Job) (avail m : Mask) [DecidablePred avail] (b : Int) : Prop where
  cash : spend i avail (colourAt q) ≤ b
  relevant : ∀ t, m t → i.escape t
  defended : ∀ t, m t → ∃ a, avail a ∧ i.attack a (colourAt q a) t
  available : ∀ a, avail a → a ∈ squares ∧ Enemy q a
  intact : ∀ j ∈ js, ∀ a ∈ squares, Enemy q a → j.foot i a → avail a
  left : ∀ a, avail a → i.caps a → ∃ j ∈ js, j.foot i a

variable {q : Pos} {l : Labels} {cs : Option Bool} {s : State}
    {a t : Sq} {sub : List Sq} {i : Input} {js : List Job}
    {m avail : Mask} [DecidablePred avail] [DecidablePred m] {b : Int}

theorem spend_pos (i : Input) (avail : Mask) [DecidablePred avail] (z : Sq → Kind) :
    0 ≤ spend i avail z := by
  unfold spend sumAt; apply nonneg_total; intro a _
  split
  · exact nonneg _ _ _
  · arith

theorem spend_split (z : Sq → Kind) (inc : ∀ a, m a → avail a) :
    spend i avail z = spend i m z + spend i (removes avail m) z := by
  unfold spend sumAt; rw [add_total]; congr 1; funext a
  by_cases chosen : m a
  · simp [removes,chosen,inc a chosen]
  · simp [removes,chosen]

theorem singlePay (z : Sq → Kind) (ha : a ∈ squares) (no : ¬i.caps a) :
    spend i (fun u => u=a) z = (defenderPrice a (z a) : Int) := by
  have zero : total (fun _ => 0)=0 := by decide +kernel
  let f := fun u : Sq => if u=a then cost i u (z u) else 0
  have agree : spend i (fun u => u=a) z = total f := rfl
  rw [agree]
  have eq : total f =
      total (fun _ => 0) - 0 + (if a=a then cost i a (z a) else 0) :=
    replace_sum (f:=fun _ => 0) (g:=fun u : Sq => if u=a then cost i u (z u) else 0)
      squares_once ha (by intro _ ne; simp [ne])
  simpa [zero,cost,advance,no] using eq

theorem Backed.extras (v : Valid i q) (f : Backed i q [] avail m b) : Need i m b := by
  suffices gen : ∀ k : Nat, count avail ≤ k → Need i m b from
    gen (count avail).toNat (by arith)
  intro k
  induction k generalizing avail m b with
  | zero =>
    intro bound
    refine .clear (Int.le_trans (spend_pos ..) f.cash) ?_
    intro t ht
    obtain ⟨a,ha,_⟩ := f.defended _ ht
    have one := Branch.positive (p:=avail) (f.available _ ha).1 ha
    arith
  | succ k ih =>
    intro bound
    have chosen : (∀ t, ¬m t) ∨ ∃ t, firstBit m=some t ∧ m t := by
      cases e : firstBit m with
      | none =>
        left; intro t ht
        have on := (mem_squares _).mp (f.relevant _ ht).1
        have inBits : t ∈ Branch.bitOrder := List.mem_flatMap.mpr
          ⟨t.2,List.mem_range.mpr on.2,List.mem_map.mpr ⟨t.1,List.mem_range.mpr on.1,rfl⟩⟩
        exact List.find?_eq_none.mp e t inBits (decide_eq_true ht)
      | some t =>
        right; exact ⟨t,rfl,of_decide_eq_true (List.find?_some (l:=Branch.bitOrder)
          (p:=fun u => decide (m u)) e)⟩
    rcases chosen with done|⟨t,least,ht⟩
    · exact .clear (Int.le_trans (spend_pos ..) f.cash) done
    obtain ⟨a,ha,hit⟩ := f.defended _ ht
    obtain ⟨on,z,here⟩ := f.available _ ha
    obtain ⟨free,_,showing⟩ := v.enemy on ⟨z,here⟩
    have no : ¬i.caps a := by
      intro blocked; obtain ⟨_,gone,_⟩ := f.left a ha blocked; contradiction
    obtain ⟨ht',ne,near,_⟩ := f.relevant _ ht
    have raw : i.raw a := ⟨t,ht',ne,near,_,attacks_thinner hit (by intro _ _ _; rfl)⟩
    let fee := (defenderPrice a (colourAt q a) : Int)
    let next := removes avail (fun u => u=a)
    have eq : spend i avail (colourAt q) = fee + spend i next (colourAt q) := by
      rw [spend_split (m:=fun u => u=a) (colourAt q) (by intro u e; subst u; exact ha),
        singlePay _ on no]
    have funds := f.cash
    have positive := spend_pos i next (colourAt q)
    refine .follow (op:=⟨i.attack a (colourAt q a),fee⟩)
      (Int.le_trans (spend_pos ..) f.cash) ⟨inferInstance,least⟩ ⟨a,on,_,⟨free,no,showing,raw⟩,?_,rfl⟩
      hit (by dsimp only; arith) (ih (avail:=next) ?_ ?_)
    · simp only [colourAt,here,Option.getD_some,v.king]
      exact v.terminal.no_check on here
    · refine ⟨by dsimp only; arith,fun u hu => f.relevant u hu.1,?_,
        fun _ x => f.available _ x.1,by simp,fun _ x => f.left _ x.1⟩
      intro u hu
      obtain ⟨x,mem,step⟩ := f.defended _ hu.1
      exact ⟨x,⟨mem,fun e => hu.2 (by subst x; exact step)⟩,step⟩
    · have eq' : count avail = count next + count (fun u => u=a) := by
        unfold count; rw [add_total]; congr 1; funext u
        by_cases e : u=a
        · subst u; simp [next,removes,flag,ha]
        · simp [next,removes,flag,e]
      rw [Cpp.singleton on] at eq'; arith

theorem Backed.solve (v : Valid i q) (f : Backed i q js avail m b)
    (sublist : js.Sublist (jobs i)) : Search i js m b := by
  induction js generalizing avail m b with
  | nil => exact .extras (f.extras v)
  | cons j js ih =>
    have required := (v.jobsRequired j).mp (sublist.subset List.mem_cons_self)
    have apart := (List.pairwise_cons.mp (v.separate.sublist sublist)).1
    obtain ⟨part,partDec,legal,includeAll,paid⟩ := v.option required
    letI := decAttacksBy i part (colourAt q) (fun _ h => (includeAll _ h).2.1)
    have inc : ∀ a, part a → avail a := by
      intro a here
      obtain ⟨inGroup,on,enemy⟩ := includeAll _ here
      exact f.intact _ List.mem_cons_self _ on enemy inGroup
    have split := spend_split (i:=i) (colourAt q) inc
    have money := f.cash
    have pos := spend_pos i (removes avail part) (colourAt q)
    refine .group legal (spend_pos ..) (by dsimp; arith)
      (ih (avail:=removes avail part) ?_ ((List.Sublist.cons j (List.Sublist.refl js)).trans sublist))
    refine ⟨by dsimp; arith,fun _ h => f.relevant _ h.1,?_,
      fun _ h => f.available _ h.1,?_,?_⟩
    · intro t ht
      obtain ⟨a,ha,hit⟩ := f.defended _ ht.1
      exact ⟨a,⟨ha,fun e => ht.2 ⟨a,e,f.relevant _ ht.1,hit⟩⟩,hit⟩
    · intro k hk a on enemy foot
      exact ⟨f.intact k (List.mem_cons_of_mem _ hk) _ on enemy foot,
        fun e => apart k hk _ (includeAll _ e).1 foot⟩
    · intro a h cap
      obtain ⟨k,mem,foot⟩ := f.left _ h.1 cap
      rcases List.mem_cons.mp mem with e|tail
      · subst k; exact (h.2 (paid _ cap foot)).elim
      · exact ⟨k,tail,foot⟩

theorem beginSearch (v : Valid i q) {d : Int} (price : total (priceAt q) ≤ d) :
    canCover i d := by
  let avail := fun a => a ∈ squares ∧ Enemy q a
  have cash : spend i avail (colourAt q) ≤ d-total (advance i) := by
    have eq : spend i avail (colourAt q) + total (advance i) = total (priceAt q) := by
      unfold spend sumAt; rw [add_total]
      have both : ∀ a ∈ squares,
          (if avail a then cost i a (colourAt q a) else 0) + advance i a = priceAt q a := by
        intro a ha
        by_cases e : Enemy q a
        · have av : avail a := ⟨ha,e⟩
          obtain ⟨z,here⟩ := e
          simp [av,cost,priceAt,colourAt,here,black]
        have no : ¬i.caps a := fun x => e (v.caps _ x).2.2
        have away : priceAt q a=0 := by
          unfold priceAt; split
          · next eq => exact (e ⟨_,eq⟩).elim
          · rfl
        simp [avail,e,advance,no,away]
      unfold total; congr 1; apply List.map_congr_left
      intro u hu; by_cases e : avail u <;> simpa [e] using both u hu
    arith
  have ready : Backed i q (jobs i) avail i.escape (d-total (advance i)) := by
    refine ⟨cash,fun _ h => h,?_,fun _ h => h,fun _ _ _ on e _ => ⟨on,e⟩,
      fun _ _ h => v.allCaps h⟩
    rintro t ⟨on,ne,adj,no⟩
    rw [v.king] at ne adj
    obtain ⟨a,ha,z,_,_,here,_,hit⟩ := v.terminal.mob_source on ne adj
      (fun e => no ((v.friends _ on).mpr e))
    exact ⟨a,⟨ha,z,here⟩,by simpa [colourAt,here,Input.attack] using hit _ v.thinner⟩
  exact ⟨Int.le_trans (spend_pos ..) cash,ready.solve v (List.Sublist.refl _)⟩

theorem fromPlans {p : Pos} {ms : List Move} (h : ThroughPlans q l cs s sub)
    (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart) (length : ms.length ≤ 18) :
    canCover (input (q.royal white) s sub) (9-(drops true (signature q l):Int)) := by
  have lim := across tr first h.actual.ok.valid
  exact beginSearch (atCall h) (by arith)

#print axioms fromPlans
end
end Chess.Generator.Cpp.Cover
