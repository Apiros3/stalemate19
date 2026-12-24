import Stalemate.Generation.Filters.PostRook
import Stalemate.Search.Victims.DeathOpener
/-! Guarded versions of the weighted and opening bounds from DeathWeighted
    and DeathOpener. Both use only the original rook when castling. -/
namespace Chess.Post.Guard
open Ledger Cpp Cpp.Victim Cpp.Deaths Cpp.Survivor Reconstruct Generator.Cpp Endpoint Kind Groups
noncomputable section
attribute [local irreducible] levels prices

theorem next {p : Pos} {l : Labels} {k : Kind} {m : Move}
    (past : Past p l) (ok : allowed p k m=true) :
    Past (after p k m) (record 5 p l k m) := by
  obtain ⟨i,ms,first,moves⟩ := past
  exact ⟨i,ms++[m],first,extend moves ok⟩

section
variable {cs : Option Bool} {q : Pos} {l : Labels} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {row : Raw}
    {f : Surface} {price : Metric}

theorem zero_stock (tr : Safe f price) :
    stock (holdings price) start.board birth=0 := by
  change total (fun s => unit (holdings price) s (start.board s) (birth s))=0
  have all : ∀ s ∈ squares, unit (holdings price) s (start.board s) (birth s)=0 := by
    intro s hs
    cases hit : start.board s with
    | none => rfl
    | some u =>
      rcases u with ⟨c,k⟩
      cases c with
      | true => rfl
      | false =>
        simp [unit,holdings,black,birth,tr.start s hs k hit,zero_zone hit]
  change (squares.map (fun s => unit (holdings price) s (start.board s) (birth s))).sum=0
  rw [List.map_congr_left (g:=fun _ => (0:Int)) all]
  exact (show ((squares.map fun _ => (0:Int)).sum)=0 by decide +kernel)

theorem weighted (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (tr : Safe (surface cs q l (getF row 17)) price) :
    Cover.sumAt (fun a => a ∈ squares ∧ Enemy q a)
      (fun a => (price a (Cover.colourAt q a) (l a).origin : Int)) +
      st.d ≤ 2*(9-st.losses) + getF row 17 - (result cs q l (getF row 17)).base := by
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have bound := balance_trace (p:=startAt n) ⟨_,[],first,.nil⟩ tr (fun _ high => result_pos high) (initial_valid 5) pl.trace
    h.actual.mate.whiteTurn (corridor_ok size pl len limit h pr)
  obtain ⟨node,witness⟩ := h.ready.witness
  have endCost := fund price node.view h.actual.ok.valid
  rw [witness.faithful.gifts,←witness.gifts] at endCost
  have begin : balanceAt price (startAt n) birth = -32 := by
    change stock (holdings price) start.board birth + mass 5 .labor start.board birth +
      2 * mass 5 .losses start.board birth = _
    rw [zero_stock tr,initial_mass 5 (by decide),initial_mass 5 (by decide)]
    rfl
  rw [begin,balanceAt,loss_sum] at bound
  have miss := h.loss
  have paid := (result_ok size pl len limit h pr (fun _ => false)).2.1
  unfold surplus at paid
  have spare := pr.spare
  have whiteTime := h.white
  omega

#print axioms weighted
end

variable {f : Surface} {price : Metric} {p q : Pos} {l out : Labels} {ms : List Move}
  {k : Kind} {m : Move} {s : Sq} {cr : Nat}

theorem cap_triangle (tr : Safe f price) (cr : Nat) :
    Safe f (capped price cr) := by
  constructor
  · intro s hs k hit
    simp [capped,tr.start s hs k hit]
  · intro p k m ok side before next a
    have e := tr.edge _ _ _ ok side before next a
    unfold capped
    split <;> omega
  · intro sh
    have e := tr.joint sh
    unfold capped
    split <;> omega

theorem black_gain (past : Past p l) (tr : Safe f price)
    (ok : allowed p k m=true) (side : p.turn=black)
    {inc : Nat}
    (gain : price m.dst (bornKind p k m) (l m.src).origin ≤
      price m.src k (l m.src).origin + inc) :
    stock (blackRate price) (after p k m).board (record 5 p l k m) ≤
    stock (blackRate price) p.board l + inc := by
  have joint : (if isCastle k m then rookGain (blackRate price) p l m else 0) ≤ 0 := by
    split
    · next cast =>
      have same := original past ok cast side
      have free := tr.joint (short m)
      simp only [rookGain,side,blackRate,Label.add,same,if_true]
      omega
    · exact Int.le_refl _
  rw [stock_change _ ok]
  rcases enemy_only ok with h|⟨z,h⟩ <;>
    simp [blackRate,side,unit,h,Label.add,black] at joint ⊢ <;> omega

theorem black_step (past : Past p l) (tr : Safe f price)
    (v : Valid 5 p.board l) (ok : allowed p k m=true)
    (side : p.turn=black) (edge : RealEdge f p l k m) :
    pot price (after p k m) (record 5 p l k m) ≤ pot price p l + 2 := by
  have inc := tr.edge _ _ _ ok side edge.1 edge.2.1 (l m.src).origin
  have pay := Nat.le_trans (step_below f k m) (paid_edge v ok side edge).2
  have gain := black_gain past (l:=l) (inc:=Cpp.charge p l k m) tr ok side (by omega)
  unfold Victim.pot
  rw [master_change 5 .labor l ok,master_change 5 .losses l ok]
  rcases enemy_only ok with h|⟨z,h⟩ <;>
    simp only [Cpp.charge,side,h,value,Bool.not_false,Label.add,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,if_true,if_false,black] at gain ⊢ <;> omega

theorem opening_step (past : Past p l) (tr : Safe f price) (cr : Nat)
    (first : First p l) (ok : allowed p k m=true) :
    pot (capped price cr) (after p k m) (record 5 p l k m) ≤ pot (capped price cr) p l + cr := by
  obtain ⟨id,side,quiet⟩ := first_action first ok
  have gain := black_gain past (l:=l) (inc:=cr) (cap_triangle tr cr) ok side
    (by simp only [capped,if_pos id]; omega)
  unfold Victim.pot
  rw [master_change 5 .labor l ok,master_change 5 .losses l ok]
  simp only [side,quiet,value,black] at gain ⊢
  omega

theorem tail (past : Past p l) (tr : Safe f price) (v : Valid 5 p.board l)
    (played : Trace 5 p l ms q out) (turn : q.turn=white) (path : Corridor f p l ms) :
    pot price q out ≤ pot price p l + (ms.length/2:Nat) +
      2*(((ms.length+1)/2:Nat):Int) := by
  induction played with
  | nil => simp
  | @cons p q l out m ms k ok rest ih =>
    obtain ⟨edge,next⟩ := path.step ok
    have later := ih (Guard.next past ok) (valid_step v ok) turn next
    have parity := (history (.cons ok rest) v turn).2.1
    cases side : p.turn with
    | true =>
      have inc := white_step (l:=l) (price:=price) ok side
      simp [side,white] at parity ⊢; omega
    | false =>
      have inc := black_step past tr v ok side (edge side)
      simp [side,white] at parity ⊢; omega

theorem from_opening (past : Past p l) (tr : Safe f price) (cr : Nat) (first : First p l)
    (v : Valid 5 p.board l) (played : Trace 5 p l (m::ms) q out)
    (turn : q.turn=white) (path : Corridor f p l (m::ms)) :
    pot (capped price cr) q out + 2 - cr ≤ pot (capped price cr) p l +
      ((m::ms).length/2:Nat) + 2*((((m::ms).length+1)/2:Nat):Int) := by
  have parity := (history played v turn).2.1
  cases played with
  | cons ok rest =>
    have init := opening_step past tr cr first ok
    have later := tail (Guard.next past ok) (cap_triangle tr cr) (valid_step v ok) rest turn (path.step ok).2
    have side := (first_action first ok).2.1
    simp [side,white,black] at parity ⊢; omega

theorem reserved (tr : Safe f price) (cr : Nat) (first : p=start ∨ p=darkStart)
    (played : Trace 5 p birth ms q out) (turn : q.turn=white)
    (len : 2 ≤ ms.length) (path : Corridor f p birth ms) :
    pot (capped price cr) q out + 2 - cr ≤ pot (capped price cr) p birth +
      (ms.length/2:Nat) + 2*(((ms.length+1)/2:Nat):Int) := by
  cases ms with
  | nil => contradiction
  | cons m ms =>
    rcases first with rfl|rfl
    · cases ms with
      | nil => contradiction
      | cons next rest =>
        have parity := (history played (initial_valid 5) turn).2.1
        cases played with
        | cons ok tail =>
          have cost := white_step (l:=birth) (price:=capped price cr) ok (by rfl)
          have openCost := from_opening (Guard.next ⟨_,[],.inl rfl,.nil⟩ ok) tr cr (.inr ⟨_,_,ok,rfl,rfl⟩)
            (valid_step (initial_valid 5) ok) tail turn (path.step ok).2
          simp only [List.length_cons,show start.turn=white from rfl] at parity ⊢ openCost
          omega
    · exact from_opening ⟨_,[],.inr rfl,.nil⟩ tr cr (.inl ⟨rfl,rfl⟩) (initial_valid 5) played turn path

theorem initial_pot (tr : Safe f price) (n : Nat) :
    pot price (startAt n) birth ≤ -32 := by
  have stock_le : stock (blackRate price) start.board birth ≤ stock (holdings price) start.board birth := by
    apply mono_total
    intro t _
    cases start.board t with
    | none => exact Int.le_refl _
    | some u =>
      rcases u with ⟨c,z⟩
      cases c <;> simp [blackRate,holdings,unit,black] <;> omega
  change stock (blackRate price) start.board birth + mass 5 .labor start.board birth +
      2 * mass 5 .losses start.board birth ≤ _
  rw [zero_stock tr] at stock_le
  rw [initial_mass 5 (by decide),initial_mass 5 (by decide)]
  simp only [initial]; omega

theorem reserve {cs : Option Bool} {n : Nat} {st : GState} {sub : List Sq}
    {row : Raw} {chosen : Mask} [DecidablePred chosen] (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (tr : Safe (surface cs q l (getF row 17)) price)
    (men : ∀ t, chosen t → t ∈ squares ∧ Enemy q t)
    (cheap : ∀ t, chosen t → Opener (l t).origin → price t (Cover.colourAt q t) (l t).origin ≤ cr) :
    Cover.sumAt chosen (fun a => (price a (Cover.colourAt q a) (l a).origin : Int)) +
      (2-(cr:Int)) ≤ 2*(9-st.losses) + getF row 17 - (result cs q l (getF row 17)).base := by
  have firstPos : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have bound := reserved tr cr firstPos pl.trace h.actual.mate.whiteTurn len
    (corridor_ok size pl len limit h pr)
  have init := initial_pot (cap_triangle tr cr) n
  have endCost := cap_at_end men cheap
  have miss := h.loss
  have paid := (result_ok size pl len limit h pr (fun _ => false)).2.1
  unfold surplus at paid
  have spare := pr.spare
  have whiteTime := h.white
  unfold Victim.pot at bound init
  rw [loss_sum] at bound
  omega

#print axioms reserved
#print axioms reserve
end
end Chess.Post.Guard
