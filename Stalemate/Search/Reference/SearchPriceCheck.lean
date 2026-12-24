import Stalemate.Search.Reference.SearchCorrect
import Stalemate.Bounds.Travel.BlackMoves

/-! Check the numerical claims of potential.h using only finite lists.
    The full graph may give a piece a cheaper move than it could make in
    play. Every legal transition is covered by the checked inequalities. -/
namespace Chess.Cpp
open Kind Ledger Groups
variable {r : Config} {f : Surface} {k : Kind} {p : Pos} {m : Move}

def permit (f : Surface) (k : Kind) (s t : Sq) :=
  !f.wall s &&
  match k with
  | pawn => decide (s.2≤6) &&
      (if s.1=t.1 then decide (s.2≠t.2+2) || !f.wall (s.1,5)
       else decide (f.death t ≤ 9))
  | rook | bishop | queen => squares.all fun u => !between s t u || !f.wall u
  | _ => true

theorem shape_permit (edge : graph f k m) : permit f k m.src m.dst=true := by
  obtain ⟨rank,p,side,ok,walls,_,cap⟩ := edge
  have data := moveData ok
  have free : f.wall m.src=false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨_,occ⟩ := walls _ data.1 bad
    rw [data.2.2.1,side] at occ; simp [black,white] at occ
  have clearSq (s : Sq) (hs : s ∈ squares) (empty : p.board s=none) :
      f.wall s=false := by
    apply Bool.eq_false_iff.mpr
    intro yes; obtain ⟨_,here⟩ := walls _ hs yes; rw [empty] at here; contradiction
  have line : clear p.board m.src m.dst=true →
      (squares.all fun u => !between m.src m.dst u || !f.wall u)=true := by
    intro h
    apply List.all_eq_true.mpr
    intro u hu
    have v := List.all_eq_true.mp h u hu
    cases on : between m.src m.dst u
    · simp
    · simp [on] at v; simp [clearSq u hu v]
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [permit,free,Bool.not_false,Bool.true_and]
  cases k with
  | knight | king => rfl
  | pawn =>
    have bound := rank rfl
    simp only [decide_eq_true bound,Bool.true_and]
    split
    · rename_i same
      by_cases double : m.src.2=m.dst.2+2
      · simp [pseudo,pawnOK,side,same,black,nextRank,home,front,double] at ps
        obtain ⟨_,empty⟩ := ps
        have hs := (mem_squares (m.src.1,5)).mpr (show m.src.1 < 8 ∧ 5 < 8 from
          ⟨((mem_squares _).mp data.1).1,by decide⟩)
        have cleared : p.board (m.src.1,5)=none := by rw [same]; exact empty.1.2
        simp [clearSq _ hs cleared]
      · simp [double]
    · rename_i diagTake; exact decide_eq_true (cap rfl diagTake)
  | rook | bishop | queen =>
    all_goals
      simp [pseudo,isCastle,attacks] at ps
      exact line ps.2.2

def edgeCheck (r : Config) (f : Surface) :=
  Routes.rookFree r.pot.val && Routes.kinds.all fun k =>
    squares.all fun t =>
      let value := Routes.reward r.pot.val k t
      decide (value ≤ 1) || squares.all fun s =>
        !Routes.shape k s t || !permit f k s t ||
          decide (value ≤ r.pot.val k s + toll f k ⟨s,t,queen⟩)

theorem kind_mem (z : Kind) : z ∈ Routes.kinds := by cases z <;> simp [Routes.kinds]

theorem verified_rates (check : edgeCheck r f=true) : Rates r f := by
  have chk := (Bool.and_eq_true ..).mp check
  constructor
  · intro k m edge
    have pass := shape_permit edge
    obtain ⟨_,p,side,ok,_⟩ := edge
    have geometry := Routes.shape_of_move ok side
    have reward := Routes.reward_of_move r.pot.val ok side
    have hh := List.all_eq_true.mp (List.all_eq_true.mp chk.2 _ (kind_mem k)) _ (moveData ok).2.1
    have lo : 1 ≤ toll f k m := by
      unfold toll; split <;> try omega
      split <;> try omega
      split <;> omega
    have bound : Routes.reward r.pot.val k m.dst ≤ r.pot.val k m.src + toll f k m := by
      rcases (Bool.or_eq_true ..).mp hh with low|all
      · have v := of_decide_eq_true low; omega
      · have e := List.all_eq_true.mp all m.src (moveData ok).1
        simp only [geometry,pass,Bool.not_true,Bool.false_or,decide_eq_true_eq] at e
        exact e
    simp only [bornKind,side] at reward
    exact Nat.le_trans reward bound
  · exact Routes.rook_price chk.1

def crossed (r : Config) (x : OfferKey) :=
  decide (x.1 ∈ origins ∧ x.1.2=1) && (r.tg x.1).any fun g =>
    decide (g.kind=pawn ∧ ((x.1.1<x.2 ∧ x.2≤g.square.1) ∨
                          (g.square.1≤x.2 ∧ x.2<x.1.1)))

theorem crossed_sound {x : OfferKey} (h : crossed r x=true) : OfferDue r x := by
  simp only [crossed,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  cases a : r.tg x.1 with
  | none => simp [a] at h
  | some u =>
    obtain ⟨s,z⟩ := u
    have hit := h.2
    simp [a] at hit
    exact ⟨s,by rw [hit.1],hit.2⟩

def interval (r : Config) (x : OfferKey) (s : Sq) :=
  (r.tg x.1).any fun g =>
    let insideY := fun y => decide (1+deltaCoord x.1.1 x.2 ≤ y ∧ y+deltaCoord x.2 g.square.1 ≤ g.square.2)
    decide (s.1=x.2) && (insideY s.2 || (decide (s.2=4) && insideY 5))

theorem in_interval {x : OfferKey} {s : Sq} (h : OfferAt r x k s) :
    interval r x s=true := by
  obtain ⟨_,_,t,y,goal,low,hi,here⟩ := h
  rcases here with rfl|⟨rfl,rfl⟩ <;> simp [interval,goal,low,hi]

structure Bids where
  block : Group → Nat
  keys : List OfferKey
  offer : OfferKey → Nat

def endpoints (r : Config) (b : Bids) :=
  decide (b.keys.Nodup) && b.keys.all (crossed r) &&
  decide (r.pot.base + bank r start birth ≤
    ((r.groups.map b.block).sum:Int) + (b.keys.map b.offer).sum) &&
  (r.groups.all fun g => g.opt.all fun s => Routes.kinds.all fun k =>
     decide ((g.kind=none ∨ g.kind=some k ∨ k=queen) → b.block g ≤ r.pot.val k s)) &&
  (b.keys.all fun x => squares.all fun s =>
    !interval r x s || Routes.kinds.all fun k => decide (k=king ∨ b.offer x ≤ r.pot.val k s))

def audit (r : Config) (f : Surface) (b : Bids) := endpoints r b && edgeCheck r f

def fromAudit {b : Bids} (h : audit r f b=true) : Tariffs r f := by
  have checks := (Bool.and_eq_true ..).mp h
  have e := checks.1
  simp only [endpoints,Bool.and_eq_true,decide_eq_true_eq] at e
  refine ⟨b.block,b.keys,b.offer,e.1.1.1.1,?_,verified_rates checks.2,e.1.1.2,?_,?_⟩
  · exact fun _ hx => crossed_sound (List.all_eq_true.mp e.1.1.1.2 _ hx)
  · intro g hg s hs k
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp e.1.2 g hg) s hs) k (kind_mem k))
  · intro x hx k s atS
    have u := List.all_eq_true.mp (List.all_eq_true.mp e.2 x hx) s atS.2.1
    simp only [in_interval atS,Bool.not_true,Bool.false_or] at u
    exact (of_decide_eq_true (List.all_eq_true.mp u k (kind_mem k))).resolve_left atS.1

#print axioms fromAudit
end Chess.Cpp
