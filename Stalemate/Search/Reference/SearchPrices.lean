import Stalemate.Search.Reference.SearchRelax
import Stalemate.Search.Reference.SearchSafe

/-! The weighted pruning argument of potential.h. No optimality of Hungarian
    prices or minimality of the distances is used. One-sided edge inequalities
    and the endpoint prices are the facts required of a computed table. -/
namespace Chess.Cpp
open Ledger Kind Groups

structure Surface where
  wall : Sq → Bool
  death : Sq → Nat

def Fixed (f : Surface) (p : Pos) :=
  ∀ s ∈ squares, f.wall s=true → ∃ z, p.board s=some (white,z)

def charge (p : Pos) (l : Labels) (k : Kind) (m : Move) : Nat :=
  if (p.board (victim p k m)).isSome then (l (victim p k m)).paid else 2

/-- A black capture is charged on the landing square, also for en passant.
    The graph takes the minimum with a quiet move for non-pawns. -/
def toll (f : Surface) (k : Kind) (m : Move) : Nat :=
  if isCastle k m then 5
  else if k=pawn then if m.src.1=m.dst.1 then 5 else 1+2*f.death m.dst
  else 1+2*min 2 (f.death m.dst)

def RealEdge (f : Surface) (p : Pos) (l : Labels) (k : Kind) (m : Move) :=
  Fixed f p ∧ Fixed f (after p k m) ∧
  ((p.board (victim p k m)).isSome=true →
    f.death m.dst ≤ (l (victim p k m)).paid ∧ f.death m.dst ≤ 9)

inductive Corridor (f : Surface) : Pos → Labels → List Move → Prop
  | nil {p l} : Corridor f p l []
  | cons {p l k m ms} (ok : allowed p k m=true)
      (clear : p.turn=black → RealEdge f p l k m)
      (tail : Corridor f (after p k m) (record 5 p l k m) ms) :
      Corridor f p l (m::ms)

def graph (f : Surface) (k : Kind) (m : Move) :=
  (k=pawn → m.src.2 ≤ 6) ∧
  ∃ p : Pos, p.turn=black ∧ allowed p k m=true ∧ Fixed f p ∧ Fixed f (after p k m) ∧
    (k=pawn → m.src.1≠m.dst.1 → f.death m.dst ≤ 9)

def arriving (k : Kind) (m : Move) :=
  if promotes black k m.dst then m.promote else k

structure Rates (r : Config) (f : Surface) : Prop where
  tollBound : ∀ k m, graph f k m →
    r.pot.val (arriving k m) m.dst ≤ r.pot.val k m.src + toll f k m
  rookFree : ∀ sh, r.pot.val rook (transit black sh) ≤ r.pot.val rook (corner black sh)

structure Price where
  u : Nat
  dist : Kind → Sq → Nat

def maxPrice (ts : List Price) (k : Kind) (s : Sq) :=
  ts.foldr (fun t a => max (t.u-t.dist k s) a) 0

structure Dual (r : Config) (f : Surface) (ts : List Price) : Prop where
  computed : ∀ k s, r.pot.val k s = maxPrice ts k s
  edge : ∀ t ∈ ts, ∀ k m, graph f k m →
    min t.u (t.dist k m.src) ≤ t.dist (arriving k m) m.dst + toll f k m
  joint : ∀ t ∈ ts, ∀ sh,
    min t.u (t.dist rook (corner black sh)) ≤ t.dist rook (transit black sh)

variable {f : Surface} {r : Config} {ts : List Price}
  {p q : Pos} {l out : Labels} {k : Kind} {m : Move} {ms : List Move} {n : Node}

theorem max_edge {a b : Kind} {s t : Sq} {z : Nat}
    (localBound : ∀ x ∈ ts, min x.u (x.dist a s) ≤ x.dist b t + z) :
    maxPrice ts b t ≤ maxPrice ts a s + z := by
  induction ts with
  | nil => simp [maxPrice]
  | cons x xs ih =>
    have h := localBound x List.mem_cons_self
    specialize ih (fun y hy => localBound _ (List.mem_cons_of_mem x hy))
    simp only [maxPrice,List.foldr_cons] at ih ⊢
    omega

theorem Dual.rates (d : Dual r f ts) : Rates r f := by
  constructor
  · intro k m edge
    rw [d.computed,d.computed]
    exact max_edge (fun x hx => d.edge x hx k m edge)
  · intro sh
    rw [d.computed,d.computed]
    exact max_edge (z:=0) (fun x hx => d.joint x hx sh)

theorem Dual.at_goal (d : Dual r f ts) {x : Price} (hx : x ∈ ts)
    {s : Sq} (goal : x.dist k s = 0) : x.u ≤ r.pot.val k s := by
  rw [d.computed]
  clear d
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    simp only [maxPrice,List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hx with eq|mem
    · subst t; omega
    · specialize ih mem; omega

theorem black_rank {s : Sq} {u : Man} {x : Label}
    (h : Journey 5 s u x) (tag : u=(black,pawn)) : s.2 ≤ 6 := by
  induction h with
  | @initial s u home =>
    obtain ⟨file,y⟩ := s
    rw [tag] at home
    simp only at home ⊢
    apply Nat.le_of_not_lt; intro high
    have e : y=(y-7)+7 := by omega
    rw [e] at home
    simp [start,black] at home
    have no : baseKind file ≠ pawn := by unfold baseKind; repeat first | split | decide
    split at home <;> simp [no] at home <;> omega
  | joint => simp at tag
  | @moved p k m l prev ok ih =>
    have side := (Prod.mk.inj tag).1
    have ty := (Prod.mk.inj tag).2
    have src := (mem_squares _).mp (moveData ok).1
    simp only [allowed,Bool.and_eq_true] at ok
    have kp : k=pawn := by
      split at ty
      · rename_i h
        have promo := ok.1.1.2
        simp [h,ty] at promo
      · exact ty
    have pa := ok.1.2
    simp [pseudo,kp,pawnOK,side,black,nextRank,front] at pa
    split at pa <;> omega

theorem paid_edge (good : Valid 5 p.board l) (ok : allowed p k m=true) (side : p.turn=black)
    (h : RealEdge f p l k m) :
    graph f k m ∧ toll f k m ≤ 1+2*charge p l k m := by
  have cap : k=pawn → m.src.1≠m.dst.1 → (p.board (victim p k m)).isSome=true := by
    rintro rfl ne
    have ps := ok
    simp only [allowed,Bool.and_eq_true] at ps
    have pa := ps.1.2
    by_cases ep : takeEP p pawn m=true
    · simp [victim,ep,(ep_facts ok ep).2.2.1]
    · simp [pseudo,pawnOK,ne,ep] at pa
      simp [victim,ep,pa.2]
  have rank : k=pawn → m.src.2 ≤ 6 := fun hp =>
    black_rank (good.path _ _ (moveData ok).2.2.1) (Prod.ext side hp)
  refine ⟨⟨rank,p,side,ok,h.1,h.2.1,fun hk ne => (h.2.2 (cap hk ne)).2⟩,?_⟩
  by_cases cs : isCastle k m=true
  · have emp := (castle_info ok cs)
    have noep : takeEP p k m=false := by simp [takeEP,emp.1]
    have empty : p.board m.dst=none := by
      have a := ok
      simp only [allowed,Bool.and_eq_true] at a
      have boardClear : castleOK p m=true := by
        have hk : k ≠ pawn := by rw [emp.1]; decide
        simpa only [pseudo,if_neg hk,if_pos cs] using a.1.2
      simp only [castleOK,Bool.and_eq_true] at boardClear
      have cl := boardClear.1.1.2
      have dest := emp.2.2.1
      have hs : m.dst ∈ squares := (mem_squares _).mpr (of_decide_eq_true a.1.1.1.1.1.2)
      have atDest := List.all_eq_true.mp cl m.dst hs
      have mid : between m.src (corner p.turn (short m)) m.dst=true := by
        rw [emp.2.1]
        generalize short m = z at dest ⊢
        rw [dest]; cases p.turn <;> cases z <;> decide
      simpa [mid] using atDest
    simp [toll,cs,charge,victim,noep,empty]
  · by_cases pawnP : k=pawn
    · subst k
      by_cases same : m.src.1=m.dst.1
      · have ps := ok
        simp only [allowed,Bool.and_eq_true] at ps
        have pa := ps.1.2
        simp [pseudo,pawnOK,same] at pa
        simp [toll,charge,victim,cs,takeEP,same,pa.1]
      · have taken := cap rfl same
        have lo := (h.2.2 taken).1
        simp [toll,cs,same,charge,taken]; omega
    · simp only [toll,if_neg cs,if_neg pawnP,charge]
      split
      · rename_i hit; have := (h.2.2 hit).1; omega
      · omega

theorem change_nonpos (rates : Rates r f) (good : Valid 5 n.p.board n.l)
    (ok : allowed n.p k m=true) (edge : n.p.turn=black → RealEdge f n.p n.l k m) :
    change r n k m ≤ 0 := by
  cases side : n.p.turn with
  | true => simp [change,side]
  | false =>
    obtain ⟨graphOK,le⟩ := paid_edge good ok side (edge side)
    have cost := rates.tollBound _ _ graphOK
    have rookCost := rates.rookFree (short m)
    change toll f k m ≤ 1+2*pay n k m at le
    simp only [arriving,black] at cost rookCost
    simp only [change,forward,bornKind,side,Bool.false_eq_true,if_false]
    cases joint : isCastle k m <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem Corridor.step (h : Corridor f p l (m::ms)) (ok : allowed p k m=true) :
    (p.turn=black → RealEdge f p l k m) ∧
    Corridor f (after p k m) (record 5 p l k m) ms := by
  cases h with
  | cons other a b =>
    have e := (mover ok).symm.trans (mover other)
    cases e
    exact ⟨a,b⟩

theorem prefix_nonnegative (rates : Rates r f)
    (path : Corridor f n.p n.l ms) (cash : Solvent r n ms q out)
    (tr : Trace 5 n.p n.l ms q out) (good : Valid 5 n.p.board n.l)
    (turn : q.turn=white) (w : ms.length/2 ≤ n.w) (a : (ms.length+1)/2 ≤ n.a) :
    0 ≤ n.slack := by
  induction ms generalizing n with
  | nil =>
    cases n
    cases tr
    exact cash.last
  | cons m ms ih =>
    cases tr with
    | cons ok tail =>
      obtain ⟨edge,next⟩ := path.step ok
      have down := change_nonpos rates good ok edge
      obtain ⟨tim,w',a'⟩ := clock_bound ok tail good turn r w a
      have h := ih (n:=advance r n _ m) next (cash.step ok tim) tail (valid_step good ok) w' a'
      change 0 ≤ n.slack + _ at h
      omega

end Chess.Cpp
