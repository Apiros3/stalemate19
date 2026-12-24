import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Filters.FilterLedger
namespace Chess.Post
open Ledger Endpoint Generator.Cpp Cpp Kind Reconstruct
noncomputable section
variable {p q : Pos} {l out r : Labels} {ms : List Move}
    {strong : Bool} {price : Victim.Metric} {d : Surface} {k : Kind} {m : Move}
    {cs : Option Bool} {n : Nat} {st : GState} {sub : List Sq} {f : Metric}

def within (strong : Bool) (price : Victim.Metric) (p : Pos) (l : Labels) :=
  ∀ a ∈ squares, ∀ z, p.board a=some (black,z) →
    price a z (l a).origin ≤ (1+strong.toNat)*(l a).paid

theorem bounded (tr : Edges strong d price) (v : Ledger.Valid 5 p.board l)
    (played : Trace 5 p l ms q out) (here : within strong price p l) :
    within strong price q out := by
  induction played with
  | nil => exact here
  | @cons p q l out m ms k ok _ ih =>
    apply ih (valid_step v ok)
    intro a ha z occ
    rcases occupied_record (roof:=5) (l:=l) ok occ with
      ⟨prev,_,_,same⟩|⟨rfl,unit,tag⟩|⟨joint,rfl,unit,tag⟩
    · rw [same]; exact here _ ha z prev
    · have side := (Prod.mk.inj unit).1.symm
      have kind : z=bornKind p k m := (Prod.mk.inj unit).2
      have src := (moveData ok).2.2.1
      rw [side] at src
      have h := here _ (moveData ok).1 _ src
      have e := tr.edge _ _ _ _ v ok side
      have lim := tr.small m.dst
      rw [tag,kind]
      simp only [Label.add,Nat.mul_add,Nat.mul_one]
      arith
    · have side := (Prod.mk.inj unit).1.symm
      have kind : z=rook := (Prod.mk.inj unit).2
      have cornerAt := (castle_info ok joint).2.2.2.1
      rw [side] at cornerAt
      have sq : corner black (short m) ∈ squares := by cases short m <;> decide
      rw [tag,side,kind]
      exact Nat.le_trans (tr.joint _ _) (here _ sq _ cornerAt)

def finalCost (price : Victim.Metric) (q : Pos) (l : Labels) :=
  Cover.sumAt (alive q) fun a => (price a (Cover.colourAt q a) (l a).origin:Int)

def ordinary (q : Pos) (l : Labels) :=
  Cover.sumAt (alive q) fun a => ((l a).paid:Int)

theorem ordinary_cost (v : Ledger.Valid 5 q.board l) :
    ordinary q l + Generator.drops true (signature q l) ≤ Generator.sum q.board l := by
  apply Int.le_trans (Int.add_le_add (Int.le_refl _) (Generator.pawn_budget v))
  unfold ordinary Cover.sumAt
  rw [add_total]
  apply mono_total
  intro a ha
  cases e : q.board a with
  | none => simp [Generator.pawnValue,Generator.val,e,alive,Enemy]
  | some u =>
    obtain ⟨c,z⟩ := u
    cases c <;> cases z <;> simp [Generator.pawnValue,Generator.val,e,alive,Enemy,ha,black]

theorem net_fund (strong : Bool) (price : Victim.Metric) (m : Placement q)
    (g : Ledger.Valid 5 q.board l) :
    finalCost price q l + total (offerAt m l) ≤ wallet strong price q l +
      (if strong then ordinary q l else 0) := by
  have zero : (0:Int)=total (fun _ => 0) := zero_sum.symm
  have adj : (if strong then ordinary q l else 0) =
      total (fun a => if alive q a then if strong then ((l a).paid:Int) else 0 else 0) := by
    cases strong <;> simp [ordinary,Cover.sumAt,zero_sum]
  rw [adj]
  unfold finalCost Cover.sumAt
  change _ ≤ total (fun a => unit (holding strong price) a (q.board a) (l a)) + _
  rw [add_total,add_total]
  apply mono_total
  intro t ht
  by_cases placed : m.occ t
  · obtain ⟨z,here⟩ := m.partialOcc _ placed
    have cost := gift_cost g (by decide) here (fun _ _ => Nat.min_le_left _ _)
    simp [offerAt,placed,alive,Enemy,here,unit,holding,black,white,cost]
  · simp only [offerAt,if_neg placed,Int.add_zero]
    cases e : q.board t with
    | none => simp [alive,Enemy,e,unit]
    | some man =>
      obtain ⟨c,z⟩ := man
      cases c <;> cases strong <;>
        simp [alive,Enemy,ht,e,Cover.colourAt,unit,holding,black] <;> arith

theorem at_most (h : within strong price q l) :
    finalCost price q l ≤ (1+(strong.toNat:Int))*ordinary q l := by
  cases strong with
  | false =>
    simp only [Bool.toNat_false,Int.natCast_zero,Int.add_zero,Int.one_mul]
    unfold finalCost ordinary Cover.sumAt
    apply mono_total
    intro a ha
    by_cases hit : alive q a
    · obtain ⟨z,occ⟩ := hit.2
      simpa [hit,Cover.colourAt,occ] using h a ha z occ
    · simp [hit]
  | true =>
    rw [show 1+((true.toNat):Int)=2 from rfl,show 2 * ordinary q l=ordinary q l+ordinary q l by arith]
    unfold finalCost ordinary Cover.sumAt
    rw [add_total]
    apply mono_total
    intro a ha
    by_cases hit : alive q a
    · obtain ⟨z,occ⟩ := hit.2
      have g := h a ha z occ
      simp [hit,Cover.colourAt,occ] at g ⊢
      arith
    · simp [hit]

def levy (strong : Bool) (st : GState) (drop w : Int) : Int :=
  if strong then 2*(9-drop)-max 0 (st.losses-w-(drop-st.d))
  else 9-st.d-max 0 (st.losses-w)

/-- The two forms of the home discount and the correction for nearby.
    w is the time left to missing White men after the survivor detour. -/
theorem budget_bound (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (limit : ms.length ≤ n)
    (h : ThroughPlans q l cs st sub)
    (tr : Edges strong (discount cs (actual q l)) price)
    {w : Int} (room : (n/2:Nat) ≤ mass 5 .labor q.board l + w) :
    finalCost price q l ≤ levy strong st (Generator.drops true (signature q l)) w := by
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have cap := Generator.bound pl.trace first
  have old := ordinary_cost h.actual.ok.valid
  have path := home_path pl (by arith) h
  have v : Ledger.Valid 5 (startAt n).board birth := initial_valid _
  have costs := total_cost tr v pl.trace h.actual.mate.whiteTurn path
  have z : wallet strong price (startAt n) birth=0 := zero tr
  have b : combined strong price (startAt n) birth= -16 := by
    change wallet strong price (startAt n) birth + mass 5 .labor start.board birth +
      mass 5 .losses start.board birth = _
    rw [z,initial_mass 5 (by decide),initial_mass 5 (by decide)]
    rfl
  rw [b,z,combined,loss_sum] at costs
  have miss := h.loss
  obtain ⟨node,witness⟩ := h.ready.witness
  have endCost := net_fund strong price node.view h.actual.ok.valid
  rw [witness.faithful.gifts,←witness.gifts] at endCost
  have startBound : within strong price (startAt n) birth := by
    intro x hx k occ
    simp [birth,tr.initial x hx k occ]
  have full := at_most (bounded tr v pl.trace startBound)
  cases strong <;> simp [levy] at full endCost ⊢ <;> arith

#print axioms budget_bound
end
end Chess.Post
