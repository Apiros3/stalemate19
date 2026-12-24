import Stalemate.Search.Reference.SearchLayout
import Stalemate.Search.Reference.SearchFixed
import Stalemate.Search.Reference.SearchAlternatives
import Stalemate.Search.Memo.MemoRun
import Stalemate.Search.Captures.PeelAllowance
import Stalemate.Search.Captures.DeathBudget

/-! The actual 23-column record interface and the two calls in main().
    The row and the objective table have independent specifications. -/
namespace Chess.Cpp
open Ledger Kind Generator.Cpp
abbrev Raw := Array Int
def getF (row : Raw) (n : Nat) := row[n]?.getD (-1)
def modeOf (row : Raw) :=
  if getF row 16=0 then none else some (decide (getF row 16=1))
def rowTargets (row : Raw) : Targets := fun i => decodeTarget i (getF row (index i))
def pinList (row : Raw) := maskList (getF row 18).toNat
def blockList (row : Raw) := maskList (getF row 19).toNat

structure Printed (n : Nat) (st : GState) (sub : List Sq) (cs : Option Bool)
    (q : Pos) (l : Labels) (row : Raw) : Prop where
  size : row.size=23
  ids : row.toList.take 16=Reconstruct.signature q l
  mode : modeOf row=cs
  pin : MaskFor (pinList row) (requested st sub)
  blocks : MaskFor (blockList row) (block st sub)
  spare : getF row 17=(st.w:Int)-(18-(n:Int))
  detour : getF row 22 + Keys.spend (Reconstruct.signature q l) cs ≤ mass 5 .labor q.board l

/-- These are the remaining hypotheses on preprocessing, before DFS begins.
    In particular an impossible sentinel base may not be asserted as a tariff. -/
structure DataOK (r : Config) (p : Pos) (w : Nat) (q : Pos) (l : Labels) where
  f : Surface
  table : Deaths.Table
  extra : Sq → Bool
  room : Nat
  prices : Tariffs r f
  walls : WallRule f r.tg p r.castle w
  mode : table.mode=r.castle
  geom : Deaths.Geometry table
  selected : Deaths.Selected table q l
  departed : Deaths.Departed extra table.mode q l
  writes : Deaths.Writes f r.tg table room
  enough : w ≤ Deaths.survivorBill table extra r.tg + Deaths.leftOver table extra r.tg q l + room
  small : room ≤ 9

variable {p q : Pos} {l : Labels} {cs : Option Bool} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {r : Config} {row xs : Raw}
    {pot : Raw → Potential} {c : Side} {w : Nat}

theorem DataOK.safe (h : DataOK r {start with turn:=c} w q l)
    (fit : Fits r q l) (pl : Plans r.castle {start with turn:=c} birth ms q l)
    (clock : ms.length/2 ≤ w) (lim : w ≤ 9) :
    Corridor h.f {start with turn:=c} birth ms := by
  have wall := walls_of_rule pl fit.ends fit.turn clock h.walls
  rw [← h.mode] at pl
  exact Deaths.priced_with_peel pl fit.ends fit.kingLive fit.turn (Nat.le_trans clock lim)
    wall h.geom h.selected h.departed h.writes (Nat.le_trans clock h.enough) h.small

theorem chooseRow (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (pot : Raw → Potential) :
    ∃ xs ∈ Cpp.alternatives row,
      let r := fromInput xs (pot xs)
      Fits r q l ∧ r.castle=cs ∧ r.extra=getF row 17-getF row 22 ∧ Agrees r.tg q l := by
  have cap := h.actual.ok.limit .labor
  simp only [initial,budget,saving] at cap
  obtain ⟨x,mem,_,same,ok⟩ := signature_alternative h.actual.ok.valid
    (by omega) pr.size pr.ids
  have val (i : Nat) (hi : 16 ≤ i) : getF x i=getF row i := by simp [getF,same i hi]
  have eq : Agrees (rowTargets x) q l := ok
  have pins : pinList x=pinList row := by rw [pinList,pinList,val 18 (by decide)]
  have blocks : blockList x=blockList row := by rw [blockList,blockList,val 19 (by decide)]
  have sameMode : modeOf x=cs := by
    rw [←pr.mode,modeOf,modeOf,val 16 (by decide)]
  refine ⟨x,mem,?_,sameMode,?_,eq⟩
  · change Fits (setup (rowTargets x) (modeOf x) (pinList x) (blockList x)
      (getF x 17-getF x 22) (pot x)) q l
    rw [sameMode,pins,blocks]
    exact fits_setup h eq pr.pin pr.blocks _ _
  · change getF x 17-getF x 22=_
    rw [val 17 (by decide),val 22 (by decide)]

theorem loop_hit {ys : List Raw} (mem : xs ∈ ys) (hit : (run (fromInput xs (pot xs)) n).found=true) :
    (evaluate.loop pot n ys).found=true := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    rw [evaluate.loop,MemoDFS.or_found]
    rcases List.mem_cons.mp mem with e|later
    · subst y; simp [hit]
    · simp [ih later]

def startSide (n : Nat) := if n=18 then white else black
def startAt (n : Nat) : Pos := {start with turn:=startSide n}

def Tables (pot : Raw → Potential) (n : Nat) (q : Pos) (l : Labels) (row : Raw) :=
  ∀ x ∈ Cpp.alternatives row, Agrees (rowTargets x) q l →
    Nonempty (DataOK (fromInput x (pot x)) (startAt n) (n/2) q l)

theorem printed_complete (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ n)
    (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (tables : Tables pot n q l row) (hash : Node → Nat) :
    (MemoDFS.restart pot hash 15 1500000 row n).found=true := by
  rw [MemoDFS.cpp_restart]
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨x,mem,fit,mode,e,good⟩ := chooseRow h pr pot
  obtain ⟨data⟩ := tables x mem good
  have spare := (h.corrected pl.trace first len h.actual.mate.whiteTurn limit size).2.1
  have spent : (n/2:Nat) ≤ mass 5 .labor q.board l + (fromInput x (pot x)).extra := by
    have v := pr.detour
    rw [e,pr.spare]
    omega
  rw [←mode] at pl
  have path := data.safe (c:=startSide n) fit pl (by omega) (by omega)
  apply loop_hit mem
  rcases size with rfl|rfl
  · exact run17_complete fit data.prices pl path spent limit
  · exact run18_complete fit data.prices pl path spent limit

/-- Existence of a call to plans() is unconditional. A printed record
    requires the surviving generator checks and the subsequent filters.
    The conclusion quantifies over any such record and table. -/
theorem through_search (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (playOk : play (startAt n) ms=some q)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ n) (turn : q.turn=white)
    (mate : stale q=true) :
    ∃ st sub, ThroughPlans q l cs st sub ∧
      ∀ row pot hash, Printed n st sub cs q l row → Tables pot n q l row →
        (MemoDFS.restart pot hash 15 1500000 row n).found=true := by
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨s,sub,h⟩ := throughPlansTagged pl first len (by omega) playOk turn mate
  exact ⟨s,sub,h,fun _ _ hash pr tab => printed_complete size pl len limit h pr tab hash⟩

#print axioms printed_complete
#print axioms through_search
end Chess.Cpp
