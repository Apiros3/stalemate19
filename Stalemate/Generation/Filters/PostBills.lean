import Stalemate.Generation.Filters.PostMoves
/-! Concrete matching.h flags and receipt construction. The payee of a
    capture is named by its White origin, independent of Black identities.
    The opening flag is effective only for a quiet payment. -/
namespace Chess.Post.Match
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section

variable {q : Pos} {l r : Labels} {row : Raw} {n : Nat} {cs : Option Bool}
  {s : Sq} {ms : List Move} {bills : Sq → Option Sq}

def fileDiff (x : Sq) (tag : Tag) := deltaCoord x.1 (tag.getD x).1

def canQuiet (x : Sq) (k : Kind) (tag : Tag) :=
  k≠pawn ∨ fileDiff x tag < 6-x.2

def canTake (x : Sq) (k : Kind) (tag : Tag) :=
  k≠pawn ∨ (1≤6-x.2 ∧ ¬(fileDiff x tag=0 ∧ 6-x.2=1))

def opening (x : Sq) (k : Kind) (tag : Tag) : Bool :=
  decide (moves x k tag=1 ∧ (k=knight ∨ (k=pawn ∧ fileDiff x tag=0)))

def linked (row : Raw) (x i : Sq) :=
  let walls := Victim.stationary (rowTargets row) (getF row 17)
  let d := build (modeOf row) (fun _ => walls)
  let c := d.reach i x
  if i.2=1 then min 6 c else c

def linkPrice (row : Raw) (x : Sq) (v : Option Sq) :=
  (v.map (linked row x)).getD 0

def route (row : Raw) (x : Sq) (k : Kind) (tag : Tag) : Option Sq → Prop
  | none => moves x k tag=0 ∨ canQuiet x k tag
  | some i => 0<moves x k tag ∧ canTake x k tag ∧ i∈origins ∧ getF row (index i)<0

def offer (row : Raw) (x : Sq) (k : Kind) (tag : Tag) (v : Option Sq) : Pay :=
  ⟨tag,x,k,moves x k tag,v,linkPrice row x v,v.isNone && opening x k tag⟩

def admitted (row : Raw) (a : Pay) :=
  a=offer row a.x a.kind a.who a.victim ∧ route row a.x a.kind a.who a.victim

def actualTable (row : Raw) := table row (admitted row)

def issue (row : Raw) (q : Pos) (r : Labels) (bills : Sq → Option Sq) (s : Sq) :=
  offer row s (Cover.colourAt q s) (man q r s) (bills s)

def eligible (row : Raw) (q : Pos) (r : Labels) (bills : Sq → Option Sq) :=
  ∀ s, alive q s → route row s (Cover.colourAt q s) (man q r s) (bills s)

theorem bill (v : Persons q l r) (ok : eligible row q r bills) (live : alive q s) :
    Bill (actualTable row) q r (issue row q r bills s) := by
  have allowed := ok _ live
  refine ⟨live,rfl,rfl,⟨rfl,allowed⟩,positive live.1 (v.genuine live),?_,?_,?_⟩
  · simp only [issue,offer,Pay.quiet,Bool.and_eq_true,Option.isNone_iff_eq_none,
      opening,decide_eq_true_eq]
    rintro ⟨no,one,_⟩; exact ⟨by omega,no⟩
  · simp only [issue,offer]
    cases h : bills s with
    | none => exact fun bad => (bad rfl).elim
    | some i => rw [h] at allowed; exact fun _ => allowed.1
  · simp only [issue,offer]
    intro no; rw [no]; rfl

def men (q : Pos) := squares.filter fun x => decide (alive q x)

theorem on_board : s∈men q ↔ alive q s := by
  rw [men,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (fun h => h.1)

def issued (row : Raw) (q : Pos) (r : Labels) (bills : Sq → Option Sq) :=
  (men q).map (issue row q r bills)

theorem member {a : Pay} (ha : a∈issued row q r bills) :
    ∃ t, alive q t ∧ a=issue row q r bills t := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ha
  exact ⟨_,on_board.mp mem,rfl⟩

theorem separate (ok : ∀ t, alive q t → ∀ u, alive q u → t≠u →
    ∀ i, bills t=some i → bills u≠some i) :
    (issued row q r bills).Pairwise fun a b => a.x≠b.x ∧ ∀ i, a.victim=some i → b.victim≠some i := by
  apply List.pairwise_map.mpr
  have once : (men q).Nodup := List.Pairwise.filter _ squares_once
  apply once.imp_of_mem
  exact fun {t u} ht hu ne => ⟨ne,ok t (on_board.mp ht) u (on_board.mp hu) ne⟩

theorem sum_men (f : Sq → Nat) :
    (↑((men q).map f).sum : Int) = Cover.sumAt (alive q) (fun a => (f a:Int)) := by
  unfold men Cover.sumAt Ledger.total
  generalize squares=xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases live : alive q a <;> simp [live,ih]

theorem cost_bound (pl : Plans cs (startAt n) birth ms q l) (people : Persons q l r) :
    (↑(total (issued row q r bills) Pay.moves):Int) ≤ ordinary q l := by
  simp only [total,issued,List.map_map,Function.comp_def,issue,offer]
  rw [sum_men]
  unfold ordinary Cover.sumAt
  apply mono_total
  intro t ht
  by_cases hit : alive q t
  · simp [hit,distance_bound pl people hit]
  simp [hit]

theorem black_budget (size : n=17 ∨ n=18) (pl : Plans cs (startAt n) birth ms q l)
    (lim : ms.length≤n) (people : Persons q l r) (v : Ledger.Valid 5 q.board l) :
    total (issued row q r bills) Pay.moves ≤ leftBlack q l := by
  have start : startAt n=Chess.start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have pressure := Generator.bound pl.trace start
  have price := ordinary_cost v
  have actual := cost_bound (row:=row) (bills:=bills) pl people
  unfold leftBlack; omega

#print axioms bill
#print axioms black_budget
end
end Chess.Post.Match
