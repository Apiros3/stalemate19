import Stalemate.Search.Captures.DeathBudget
namespace Chess.Cpp.Deaths
open Kind Ledger Groups

/-- The unpeeled part of the C++ occupied mask. Entries already peeled
    no longer block the predecessor test. -/
structure Residual where
  keep : Sq → Bool
  castle : Bool
  allowance : Sq → Nat

def Held (r : Residual) (q : Pos) (s : Sq) (z : Kind) :=
  s ∈ squares ∧ r.keep s=true ∧ q.board s=some (white,z)

def Active (d : Table) (out : Labels) (s : Sq) :=
  refCost d.mode (out s).origin < (out s).paid

structure LegalMask (d : Table) (r : Residual) (q : Pos) (out : Labels) : Prop where
  unpromoted : ∀ s z, Held r q s z → (out s).origin.2=1 → z=pawn
  castleOn : r.castle=true → d.mode≠none
  pair : ∀ s z, Held r q s z → involved d.mode (out s).origin=true → r.castle=true
  budget : ∀ s z, Held r q s z →
    (out s).paid ≤ refCost d.mode (out s).origin + r.allowance (out s).origin

def Outstanding (d : Table) (r : Residual) (q : Pos) (out : Labels) :=
  r.castle=true ∨ ∃ s z, Held r q s z ∧ Active d out s

def NoMan (r : Residual) (q : Pos) (s : Sq) := ∀ z, ¬Held r q s z

def CanTravel (z : Kind) (s t : Sq) : Prop :=
  if z=pawn then
    ((s.1=t.1 ∨ one s.1 t.1=true) ∧ s.2+1=t.2) ∨ (s.2=1 ∧ t=(s.1,3))
  else OfficerStep z s t

def Predecessor (d : Table) (r : Residual) (q : Pos) (a : Sq) (z : Kind) (t : Sq) :=
  ∃ s ∈ squares, NoMan r q s ∧
    (∀ u ∈ squares, between s t u=true → NoMan r q u) ∧
    (if r.allowance a=1 then s=refSquare d.mode a
     else CanTravel z s t ∧ d.reach a s ≤ min 9 (r.allowance a-1))

def PeelOrdinary (d : Table) (r : Residual) (q : Pos) (out : Labels) :=
  ∃ s z, Held r q s z ∧ Active d out s ∧ Predecessor d r q (out s).origin z s

def Strip (mode : Option Bool) (s : Sq) :=
  ∃ sh, mode=some sh ∧ (s=(4,0) ∨ s=corner white sh ∨ lane mode s=true)

def PeelCastle (d : Table) (r : Residual) (q : Pos) (out : Labels) :=
  r.castle=true ∧ ∀ s z, Held r q s z →
    (involved d.mode (out s).origin=true ∧ s=refSquare d.mode (out s).origin ∧
      ¬Active d out s) ∨ (involved d.mode (out s).origin=false ∧ ¬Strip d.mode s)

def Present (r : Residual) (q : Pos) (out : Labels) (p : Pos) (l : Labels) :=
  ∀ s z, Held r q s z → p.board s=some (white,z) ∧ l s=out s

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending rem mode : Option Bool} {k z : Kind} {s a : Sq} {m : Move} {r : Residual}

theorem allowed_geometry (ok : allowed p k m=true) (side : p.turn=white)
    (normal : isCastle k m≠true) :
    CanTravel k m.src m.dst ∧ clear p.board m.src m.dst=true := by
  by_cases np : k=pawn
  · subst k
    simp only [allowed,Bool.and_eq_true] at ok
    have ps := ok.1.2
    simp only [pseudo,if_true,pawnOK,side,nextRank,home,front,white,one,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
    constructor
    · simp only [CanTravel,if_true,one,decide_eq_true_eq,Prod.ext_iff]
      split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> arith
    · apply (clear_iff ..).mpr
      intro u _ midu
      simp only [between,mid,decide_eq_true_eq] at midu
      split at ps
      · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
        rcases ps.2 with one|⟨⟨_,emp⟩,_⟩
        · arith
        · have e : u=(m.src.1,2) := by simp only [Prod.ext_iff]; arith
          rw [e];exact emp
      · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
        arith
  · have step := ordinary_step ok side np normal
    refine ⟨by rw [CanTravel,if_neg np];exact step,?_⟩
    simp only [allowed,Bool.and_eq_true] at ok
    have ps := ok.1.2
    simp only [pseudo,if_neg np,if_neg normal,attacks,Bool.and_eq_true] at ps
    cases k with
    | pawn => contradiction
    | rook | bishop | queen => exact ((Bool.and_eq_true ..).mp ps.2).2
    | knight | king =>
      apply (clear_iff ..).mpr
      intro u _ midu
      simp only [one,two,near,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
      simp only [between,mid,decide_eq_true_eq] at midu
      arith

theorem vacated (ok : allowed p k m=true) (normal : isCastle k m≠true)
    (s : Sq) (openSq : s=m.src ∨ (s ∈ squares ∧ between m.src m.dst s=true))
    (cl : clear p.board m.src m.dst=true) :
    (after p k m).board s=none := by
  have ne : s≠m.dst := by
    rcases openSq with e|⟨_,hit⟩
    · rw [e]; exact (moveData ok).2.2.2
    · intro e; subst s
      simp only [between,mid,decide_eq_true_eq] at hit
      arith
  have empty : shift p.board m.src m.dst (p.turn,bornKind p k m) s=none := by
    rw [shift,if_neg ne]
    rcases openSq with e|⟨hs,hit⟩
    · simp [e]
    · rw [(clear_iff ..).mp cl s hs hit];simp
  simp only [after,if_neg normal]
  by_cases ep : takeEP p k m=true
  · rw [if_pos ep];split
    · rfl
    · exact empty
  · rw [if_neg ep];exact empty

theorem pawn_distance (g : Valid 5 p.board l) (own : p.board s=some (white,pawn)) :
    distance pawn (l s).origin s ≤ (l s).paid := by
  obtain ⟨_,row,minrank,_,reachable,pay⟩ := journey_pawn_travel (g.path _ _ own)
  simp only [PawnPath.minMoves,PawnPath.dx] at reachable pay
  simp only [distance,pawnTravel,deltaCoord,row]
  split at pay <;> repeat first | split | arith

theorem original_ref (free : involved mode a=false) :
    refSquare mode a=a ∧ refCost mode a=0 := by
  cases mode with
  | none => exact ⟨rfl,rfl⟩
  | some sh =>
    simp [involved] at free
    simp [refSquare,refCost,free.1,free.2]

theorem previous_bounds (g : Valid 5 p.board l) (share : Shared (played d pending) p l)
    (tracks : Tracks d pending p l) (own : p.board s=some (white,k))
    (aligned : Aligned d pending) (no : involved pending (l s).origin=false)
    (unpromoted : (l s).origin.2=1 → k=pawn) (nine : (l s).paid≤9) :
    refCost d.mode (l s).origin + d.reach (l s).origin s ≤ (l s).paid ∧
    ((l s).paid=refCost d.mode (l s).origin → s=refSquare d.mode (l s).origin) := by
  rcases (birth_row (in_origins g own)).2 with officer|row
  · have price := (tracks _ _ own no).2 officer nine
    refine ⟨by rw [Table.reach,if_neg (by arith)];exact price,?_⟩
    intro eq
    obtain ⟨n,w,amount⟩ := share _ _ own officer
    have same : refSquare (played d pending) (l s).origin=refSquare d.mode (l s).origin ∧
        refCost (played d pending) (l s).origin=refCost d.mode (l s).origin := by
      rcases aligned with rfl|tag
      · exact ⟨rfl,rfl⟩
      · rw [tag] at no ⊢
        obtain ⟨home,fee⟩ := original_ref no
        rw [home,fee]
        unfold played
        split
        · exact ⟨rfl,rfl⟩
        · exact ⟨home,fee⟩
    rw [same.1] at w
    rw [same.2] at amount
    have zero : n=0 := by arith
    subst n
    have initial {a b : Sq} (walk : Walk k a b 0) : b=a := by cases walk;rfl
    exact initial w
  · have free : involved d.mode (l s).origin=false := by
      cases d.mode with
      | none => rfl
      | some sh =>
        rw [involved,decide_eq_false_iff_not]
        rintro (eq|eq) <;> rw [eq] at row <;> contradiction
    obtain ⟨home,zero⟩ := original_ref free
    rw [unpromoted row] at own
    have cost := pawn_distance g own
    rw [home,zero,Table.reach,if_pos row]
    refine ⟨by arith,?_⟩
    intro paid
    have hs : s ∈ squares := by
      obtain ⟨_,_,_,hi,valid,_⟩ := journey_pawn_travel (g.path _ _ own)
      have s_fst := (birth_row (in_origins g own)).1
      have eq := ((mem_squares _).mp s_fst).1
      simp only [PawnPath.dx] at valid
      simp only [distance,pawnTravel,deltaCoord,row] at cost
      apply (mem_squares _).mpr
      repeat first | split at cost | arith
    exact ((distance_zero (k:=pawn) (birth_row (in_origins g own)).1 hs).mp (by arith)).symm

end Chess.Cpp.Deaths
