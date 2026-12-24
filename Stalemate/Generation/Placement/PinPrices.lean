import Stalemate.Generation.Placement.PinBudget
namespace Chess.Generator.Cpp
open Ledger Endpoint Kind Reconstruct
noncomputable section

/-- false = nonhome, true = total. -/
def rate (full : Bool) (z : Kind) (a : Sq) : Int :=
  if full then points z a else PinCost.units 5 z a

def defender (q : Pos) (full : Bool) (a : Sq) : Int :=
  match q.board a with
  | some (false,z) => rate full z a
  | _ => 0

def line (k t a : Sq) := a ∈ squares ∧ between a k t=true

def gratis (k t a : Sq) : Prop :=
  a=(3,7) ∨
    (if diag k t then (a=(2,7) ∨ a=(5,7)) else (a=(0,7) ∨ a=(7,7) ∨ a=(5,7)))

def dueLine (k t : Sq) (caps : Mask) : Prop :=
  ¬∃ a, line k t a ∧ (caps a ∨ gratis k t a)

def allCostly (k t : Sq) := ∀ a, line k t a → costly a
def allAway (k t : Sq) := ∀ a, line k t a → 2≤a.2

section
variable (k t : Sq) (p : Mask)
instance dGratis (a : Sq) : Decidable (gratis k t a) := by
  unfold gratis; split <;> infer_instance
instance dDue [DecidablePred p] : Decidable (dueLine k t p) :=
  decidable_of_iff (¬∃ a ∈ squares, between a k t=true ∧ (p a ∨ gratis k t a))
    (by simp only [dueLine,line,and_assoc])
instance dAllCostly : Decidable (allCostly k t) :=
  decidable_of_iff (∀ a ∈ squares, between a k t=true → costly a)
    (by simp only [allCostly,line,and_imp])
instance dAllAway : Decidable (allAway k t) :=
  decidable_of_iff (∀ a ∈ squares, between a k t=true → 2≤a.2)
    (by simp only [allAway,line,and_imp])

end


def pinBill (full : Bool) (k : Sq) (caps : Mask) [DecidablePred caps] (t : Sq) : Int :=
  if dueLine k t caps then
    if full then 1 + flag (allCostly k t) else flag (allAway k t)
  else 0

def blockBill (full : Bool) (caps : Mask) [DecidablePred caps] (a : Sq) : Int :=
  flag (caps a ∧ a.2<6) + if full then flag (caps a ∧ costly a) else 0

def pinDemand (full : Bool) (k : Sq) (caps need : Mask) [DecidablePred caps] [DecidablePred need] :=
  ((squares.filter fun t => decide (need t)).map (pinBill full k caps)).sum

def bill (full : Bool) (k : Sq) (caps need : Mask) [DecidablePred caps] [DecidablePred need] : Int :=
  cap caps + (if full then surcharge caps else 0) + pinDemand full k caps need

variable {q : Pos} {k a t : Sq} {z : Kind} {caps : Mask} [DecidablePred caps]

theorem defender_nonneg (q : Pos) (full : Bool) (a : Sq) : 0 ≤ defender q full a := by
  unfold defender; split
  · unfold rate; split <;> omega
  · omega

theorem block_rate (v : ValidCaps q caps) (full : Bool) (a : Sq) :
    blockBill full caps a ≤ defender q full a := by
  by_cases inside : caps a
  · obtain ⟨_,lo,z,here⟩ := v _ inside
    cases full
    · simp [blockBill,defender,rate,here,black,flag,inside,PinCost.units,zone,lo]
      split <;> split <;> omega
    · simp [blockBill,defender,rate,here,black,flag,inside,points,landing,costly,lo]
      by_cases e : cheap false a.1 a.2=false <;> simp [e] <;>
        repeat' first | omega | split
  · simpa [blockBill,flag,inside] using defender_nonneg q full a

theorem real_source (h : Terminal q) (pin : AbsolutePin q t a) :
    ∃ z, q.board a=some (black,z) ∧ PinCost.slider z ∧
    line (q.royal white) t a ∧
    (z=rook → diag (q.royal white) t=false) ∧ (z=bishop → diag (q.royal white) t=true) := by
  obtain ⟨on,⟨d,z,here,opp,kind,hit⟩,seg,_⟩ := pin
  rw [h.whiteTurn] at opp hit seg
  have side : d=black := by cases d <;> first | rfl | contradiction
  rw [side] at here
  refine ⟨z,here,kind,⟨on,seg⟩,?_,?_⟩
  · intro e; subst z
    simp only [attacks,Bool.and_eq_true,orth,decide_eq_true_eq] at hit
    simp only [diag,decide_eq_false_iff_not,between,mid,decide_eq_true_eq] at seg ⊢
    rcases seg with g|g|g|g <;> omega
  · intro e; subst z
    simp only [attacks,Bool.and_eq_true,diag,decide_eq_true_eq] at hit
    simp only [diag,decide_eq_true_eq,between,mid] at seg ⊢
    rcases seg with g|g|g|g <;> omega

theorem pay_source (aKind : PinCost.slider z) (on : line k t a)
    (rookLine : z=rook → diag k t=false) (bishopLine : z=bishop → diag k t=true)
    (notFree : ¬gratis k t a) :
    1 ≤ points z a ∧ (2≤a.2 → 1 ≤ PinCost.units 5 z a) := by
  have restrict : a.2=7 → ¬(z=baseKind a.1 ∨ (z=rook ∧ (a.1=3 ∨ a.1=5))) := by
    intro rank
    have eq (j : Nat) : (a=(j,7)) ↔ a.1=j := ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e rank⟩
    have range := ((mem_squares _).mp on.1).1
    simp only [gratis,eq] at notFree
    rcases aKind with rfl|rfl|rfl
    · rw [rookLine rfl] at notFree
      simp [baseKind] at notFree ⊢; repeat' first | omega | split | simp_all
    · rw [bishopLine rfl] at notFree
      simp [baseKind] at notFree ⊢; repeat' first | omega | split | simp_all
    · have noD : a.1≠3 := fun e => notFree (.inl e)
      simp [baseKind]; repeat' first | omega | split | simp_all
  have np : z≠pawn ∧ z≠king := by rcases aKind with rfl|rfl|rfl <;> decide
  constructor
  · unfold points; split
    · unfold landing; split <;> first | omega | split <;> omega
    · split
      · next why =>
        rcases why with ⟨rank,king|same⟩|⟨_,p⟩
        · exact (np.2 king).elim
        · exact (restrict rank (.inl same)).elim
        · exact (np.1 p).elim
      · omega
  · intro low
    have extra : ¬(a.2=7 ∧ (z=baseKind a.1 ∨ (z=rook ∧ (a.1=3 ∨ a.1=5)))) :=
      fun h => restrict h.1 h.2
    simp [PinCost.units,zone,PinCost.bonus,aKind,extra,low]
    split <;> split <;> omega

theorem pin_rate (h : Terminal q) (v : ValidCaps q caps) (full : Bool)
    (pin : AbsolutePin q t a) :
    pinBill full (q.royal white) caps t ≤ defender q full a - blockBill full caps a := by
  obtain ⟨z,here,slider,on,rookLine,bishopLine⟩ := real_source h pin
  have available := block_rate v full a
  rw [pinBill]; split
  · next due =>
    have no : ¬caps a := fun e => due ⟨a,on,.inl e⟩
    have paid := pay_source slider on rookLine bishopLine (fun e => due ⟨a,on,.inr e⟩)
    cases full
    · simp [blockBill,flag,no,defender,here,black,rate]
      split
      · next enough => have := paid.2 (enough _ on); omega
      · omega
    · simp [blockBill,flag,no,defender,here,black,rate]
      split
      · next enough =>
        have e := enough _ on
        unfold costly at e
        rcases e with ⟨r|r,c⟩ <;> rw [r] at c <;> simp [points,landing,r,c]
      · omega
  · omega

#print axioms pin_rate
end
end Chess.Generator.Cpp
