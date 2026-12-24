import Stalemate.Bitboard.Refinement.StepRules
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- The fields below are ordinary effects of the move on the indexed board.
    White castling recomputes all three annotations without a delta. -/
structure Effects (r : Config) (b : Board) (c : Nat) (m : Move) : Prop where
  slide : c=0 → m.castle=32 → Slide b (b.make m (payment r m)) m.id m.dst m.pr
  rest : c=1 → SameExcept b (b.make m 0) m.cap
  dead : c=1 → m.cap<32 → m.cap<16 ∧ b.pos m.cap<64 ∧ (b.make m 0).pos m.cap=64
  lost : c=1 → ∀ p, broken r (b.make m 0) p=false → broken r b p=false

theorem proper_slide {r : Config} {b u : Board} {i t p : Nat}
    (hb : Proper r b) (h : Slide b u i t p) : Viable r u := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases e : j=i
    · rw [e,h.dst]; exact Nat.le_of_lt h.onboard
    · rw [←(h.others j hj e).1];exact hb.range j hj
  intro j hj tag
  by_cases e : j=i
  · rw [e,h.dst]; exact h.onboard
  · rw [←(h.others j hj e).1];exact hb.alive j hj tag

theorem proper_stable {r : Config} {b u : Board}
    (hb : Proper r b) (range : ∀ i, i<16 → u.pos i ≤ 64) (h : Unchanged r b u) : Viable r u := by
  refine ⟨range,?_⟩
  intro j hj tag
  rw [←(h j hj tag).1]
  exact hb.alive _ hj tag

def optimized (fn : Recurse) (opt : Run) (x : Frame) (ex sp : Nat) : VisitMove :=
  step fn opt.r x.b x.c x.pending x.dom x.slack ex sp
    (need opt.r x.b x.pending) (victimsAt opt.r x.b) (forcedAt opt.r x.b)

def callback (f : VisitMove) (b : Board) (m : Move) :=
  f m.id (b.kind m.id) (b.pos m.id) m.dst m.cap m.pr m.castle

theorem step_white (fn : Recurse) (opt : Run) (x : Frame)
    (ex sp : Nat) (m : Move) (s : Acc) (hc : x.c=0)
    (hr : RowMask opt.r) (hb : Proper opt.r x.b)
    (eff : Effects opt.r x.b x.c m) :
    callback (optimized fn opt x ex sp) x.b m s = compared fn opt x ex sp m s := by
  rw [compared_white _ _ _ _ _ _ _ hc]
  cases m with
  | mk i t cap pr rook =>
    simp only [callback,optimized,step,hc,beq_self_eq_true,if_true,make_eq,inCheck_eq]
    let m : Move := ⟨i,t,cap,pr,rook⟩
    let pay := payment opt.r m
    let next := nextW opt.r x.b m x.slack
    let u := x.b.make m pay
    let v := victimsAt opt.r x.b
    let f := forcedAt opt.r x.b
    let old := opt.r.cost x.b i (x.b.pos i)
    let finish := if pr==6 then opt.r.cost x.b i t else opt.r.cost u i t
    change (if !permit opt.r x.b x.pending m ex sp then s else
      if next<0 then s else if u.check opt.r.g 0 then s else
      if x.pending then canonical fn opt.r u (rook==32) (x.dom-pay) next s
      else if opt.r.tar[i]! == 64 then fn u false (x.dom-pay) next
        (need opt.r x.b x.pending) (v ^^^ (sq (x.b.pos i) ||| sq t)) f s
      else fn u false x.dom next (need opt.r x.b x.pending-old+finish) v
        ((f &&& (~~~sq (x.b.pos i))) ||| (if finish==0 then 0 else sq t)) s)
      = if !permit opt.r x.b x.pending m ex sp then s else
        finalW fn opt.r x.b x.pending x.dom m s pay next
    by_cases allow : (!permit opt.r x.b x.pending m ex sp)=true
    · rw [if_pos allow,if_pos allow]
    rw [if_neg allow,if_neg allow]
    have core : finalW fn opt.r x.b x.pending x.dom m s pay next =
        if next<0 then s else if u.check opt.r.g 0 then s else
          canonical fn opt.r u (x.pending && rook==32) (x.dom-pay) next s := rfl
    rw [core]
    split
    · rfl
    split
    · rfl
    cases hp : x.pending
    · have castle : rook=32 := by
        by_cases e : rook=32
        · exact e
        simp [permit,m,hp,e] at allow
      have sl := eff.slide hc castle
      have good : Viable opt.r u := proper_slide hb sl
      simp only [Bool.false_eq_true,if_false,Bool.false_and]
      by_cases miss : opt.r.tar[i]! = 64
      · rw [if_pos (beq_iff_eq.mpr miss),canonical]
        have same : Unchanged opt.r x.b u := by
          intro j hj ne
          exact sl.others j hj (by rintro rfl;contradiction)
        rw [held_need same false rfl,held_forced hb good same,slide_victim hr hb good sl miss]
      · rw [if_neg (fun h => miss (beq_iff_eq.mp h)),canonical]
        have z : pay=0 := by simp [pay,payment,m,miss]
        have d := delta opt.r x.b u i t pr sl.id miss sl.dst sl.kind sl.others
        have vv := Stable_victim hr hb good sl.others (fun _ he => (miss he).elim)
        have ff := slide_forced hb good sl miss
        rw [d,vv,ff]
        simp only [show x.dom - (pay:Int) = x.dom by simp [z]]
        <;> rfl
    · simp only [if_true,Bool.true_and]

theorem step_black (fn : Recurse) (opt : Run) (x : Frame)
    (ex sp : Nat) (m : Move) (s : Acc) (hc : x.c=1)
    (hr : RowMask opt.r) (hb : Proper opt.r x.b)
    (eff : Effects opt.r x.b x.c m) :
    callback (optimized fn opt x ex sp) x.b m s = compared fn opt x ex sp m s := by
  rw [compared_black _ _ _ _ _ _ _ hc]
  cases m with
  | mk i t cap pr rook =>
    simp only [callback,optimized,step,hc,show (1==0)=false by decide,
      Bool.false_eq_true,if_false,make_eq,inCheck_eq]
    let m : Move := ⟨i,t,cap,pr,rook⟩
    let next := nextB opt.r x.b m x.slack
    let u := x.b.make m 0
    let v := victimsAt opt.r x.b
    let f := forcedAt opt.r x.b
    change (if cap<32 && opt.r.tar[cap]! != 64 then s else
      if next<0 then s else if u.check opt.r.g 1 then s else
      fn u x.pending x.dom next (if broken opt.r u x.pending then 99 else need opt.r x.b x.pending)
        (if cap<32 then v &&& (~~~sq (x.b.pos cap)) else v) f s)
      = if cap<32 && opt.r.tar[cap]! != 64 then s else
        if next<0 then s else if u.check opt.r.g 1 then s else
          canonical fn opt.r u x.pending x.dom next s
    split
    · rfl
    rename_i no
    split
    · rfl
    split
    · rfl
    have hit (hc' : cap<32) : opt.r.tar[cap]! = 64 := by simpa [hc'] using no
    have rest := eff.rest hc
    have same : Unchanged opt.r x.b u := by
      intro j hj ne
      exact rest _ hj (by rintro rfl;exact ne (hit (by omega)))
    have hu (j : Nat) (hj : j<16) : u.pos j ≤ 64 := by
      by_cases ej : j=cap
      · subst j
        exact Nat.le_of_eq (eff.dead hc (by change cap < 32;omega)).2.2
      · rw [←show x.b.pos j = u.pos j from (rest j hj ej).1]
        exact hb.range _ hj
    have good : Viable opt.r u := proper_stable hb hu same
    have d : need opt.r u x.pending =
        if broken opt.r u x.pending then 99 else need opt.r x.b x.pending := by
      cases e : broken opt.r u x.pending
      · exact held_need same x.pending ((eff.lost hc _ e).trans e.symm)
      · simp only [need_sum,e,if_true,if_true]
    rw [canonical,d,held_forced hb good same]
    by_cases taken : cap<32
    · obtain ⟨id,src,dead⟩ := eff.dead hc taken
      rw [if_pos taken,del_victim hr hb good rest (hit taken) id src dead]
    · rw [if_neg taken,Stable_victim hr hb good rest (fun hi _ => (taken (by change cap<16 at hi; omega)).elim)]

#print axioms step_white
#print axioms step_black
end BitSearch.Fast
