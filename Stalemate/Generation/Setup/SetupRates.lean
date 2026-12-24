import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Setup.SetupCharge
import Stalemate.Bitboard.Traversal.BitFileCheck
/-! One geometry check serves every archive. All row-specific prices,
including advance to the promotion rank, are established by the setup
loop lemma, the shared check and the range of the target codes. -/
namespace BitSearch.Fast.Load
open BitSearch.Correct Chess Chess.Kind Chess.Cpp Chess.Ledger
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def boardPrices (g : Geo) :=
  [rook,knight,bishop,queen,king,pawn].all fun k =>
    squares.all fun s => squares.all fun t =>
      decide (BitSearch.distance g (pieceIndex k) (index s) (index t) =
        Chess.Cpp.distance k s t) &&
      decide ((BitSearch.distance g (pieceIndex k) (index s) (index t)).toUInt8.toNat =
        Chess.Cpp.distance k s t) &&
      (k==pawn || k==king ||
      decide ((promoting g (index t) (pieceIndex k) (index s)).toUInt8.toNat =
        promotionCost s ⟨t,k⟩))

def codes (xs : Array Int) :=
  origins.all fun o =>
    let v := xs[4+index o]!
    decide (v<320 ∧ (64≤v → o.2=1))

theorem grid (g : Geo) (check : boardPrices g=true) (k : Kind) {s t : Sq}
    (on : s∈squares) (dest : t∈squares) :
    BitSearch.distance g (pieceIndex k) (index s) (index t) = Chess.Cpp.distance k s t ∧
    (BitSearch.distance g (pieceIndex k) (index s) (index t)).toUInt8.toNat =
      Chess.Cpp.distance k s t ∧
    (k≠pawn → k≠king →
      (promoting g (index t) (pieceIndex k) (index s)).toUInt8.toNat =
        promotionCost s ⟨t,k⟩) := by
  unfold boardPrices at check
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check k
    (by cases k <;> decide)) s on) t dest
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  exact ⟨e.1.1,e.1.2,fun np nk => e.2.resolve_left (fun h => h.elim np nk)⟩

theorem code_at (xs : Array Int) (ok : codes xs=true) {o : Sq} (mem : o∈origins)
    {t : Target} (named : decodeTarget o xs[4+index o]! = some t) :
    t.square∈squares ∧ place xs (index o)=index t.square ∧ piece xs (index o)=pieceIndex t.kind ∧
    (xs[4+index o]!<64 ↔ ¬(o.2=1 ∧ t.kind≠pawn)) ∧
    (64≤xs[4+index o]! → t.kind≠pawn ∧ t.kind≠king) := by
  have range : xs[4+index o]!<320 ∧ (64≤xs[4+index o]! → o.2=1) :=
    of_decide_eq_true (List.all_eq_true.mp ok _ mem)
  have all : origins.all (fun a => decide
    (tp (index a) = pieceIndex (if a.2=1 then pawn else baseKind a.1)))=true := by decide +kernel
  have first := of_decide_eq_true (List.all_eq_true.mp all o mem)
  unfold decodeTarget at named
  split at named
  · contradiction
  next nonneg =>
    dsimp only at named
    obtain rfl := Option.some.inj named
    dsimp only
    constructor
    · rw [mem_squares]
      simp only [decodeSq]; arith
    constructor
    · rw [place,if_neg nonneg]
      simp only [index,decodeSq]
      arith
    generalize eq : xs[4+index o]! = x at *
    simp only [piece,eq]
    by_cases plain : x<64
    · have tag : x.toNat/64=0 := by arith
      simp [-Classical.not_imp, Decidable.not_imp_iff_and_not, tag,plain,show ¬x≥64 by arith,first]
      intro row; simp [-Classical.not_imp,Decidable.not_imp_iff_and_not,row]
    · have high : x≥64 := by arith
      have pawnID := range.2 high
      have tags : x.toNat/64=1 ∨ x.toNat/64=2 ∨ x.toNat/64=3 ∨ x.toNat/64=4 := by arith
      rcases tags with h|h|h|h <;> simp [-Classical.not_imp,high,h,pieceIndex,pawnID,plain,Decidable.not_imp_iff_and_not]

theorem setup_rates {g : Geo} {xs : Array Int} {tg : Targets}
    (shared : boardPrices g=true) (ok : codes xs=true)
    (read : ∀ o∈origins, tg o=decodeTarget o xs[4+index o]!) :
    Rates (BitSearch.setup g xs) tg := by
  have okSlots := maintained g xs
  have f := summary g xs (head g xs)
  have slots : ∀ i∈origins, index i<16 := by
    intro i hi
    exact List.mem_range.mp ((BitSearch.Correct.slots).symm ▸
      (show index i∈origins.map index from List.mem_map.mpr ⟨i,hi,rfl⟩))
  constructor
  · intro i hi no
    rw [split_eq,f.2.1,(okSlots.prices _ (slots _ hi)).1,place]
    rw [read i hi,decodeTarget] at no
    split at no
    · next neg => exact if_pos neg
    · contradiction
  · intro i hi t yes
    rw [read i hi] at yes
    obtain ⟨inside,p,k,_⟩ := code_at _ ok hi yes
    rw [split_eq,f.2.1,f.2.2.1,(okSlots.prices _ (slots _ hi)).1,
      (okSlots.prices _ (slots _ hi)).2]
    exact ⟨inside,p,k⟩
  · intro i hi t yes s hs
    rw [read i hi] at yes
    obtain ⟨inside,p,k,ordinary,later⟩ := code_at _ ok hi yes
    have dist := grid g shared t.kind hs inside
    rw [charge_at g xs (slots _ hi) (square_lt hs),price,p,k,if_pos (square_lt inside)]
    by_cases plain : xs[4+index i]!<64
    · rw [if_pos plain,if_neg (ordinary.mp plain)]
      exact dist.2.1
    · have due := later (by arith)
      rw [if_neg plain,if_pos (Decidable.byContradiction (fun bad => plain (ordinary.mpr bad)))]
      exact dist.2.2 due.1 due.2
  · intro k _ s hs t ht
    rw [split_eq,f.2.2.2.2.1]
    exact (grid g shared k hs ht).1

#print axioms setup_rates
end BitSearch.Fast.Load
