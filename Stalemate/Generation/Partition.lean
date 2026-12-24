import Stalemate.Generation.Signatures

/-! Exact reduction for any proposed case files. A residual row makes
    omissions explicit and preserves completeness even for empty or
    corrupted tables. The residual test is expensive. A separate proof
    of coverage of reachable cases can discharge it without traversal. -/
namespace Chess.Reconstruct
open Branch Ledger

def other (keys : List (List Int)) : Row :=
  ⟨fun q l => decide (signature q l ∉ keys), []⟩

def withResidual (keys : List (List Int)) : List Row :=
  other keys :: keys.map fromFields

theorem complete_partition (keys : List (List Int)) (W B : Nat) :
    Covers (withResidual keys) W B := by
  intro q l cs c
  by_cases mem : signature q l ∈ keys
  · refine ⟨fromFields (signature q l),?_,accepts_signature c.prices.valid⟩
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
  · exact ⟨other keys,List.mem_cons_self,simpResult mem⟩
where
  simpResult {q : Pos} {l : Labels} (mem : signature q l ∉ keys) :
      accepts (other keys) q l = true := by simp [accepts,other,mem]

theorem ruled_if_none {p : Pos} {n : Nat} (no : ¬whiteStuck p n) (rows : List Row) :
    ruledOut rows p n=true := by
  apply List.all_eq_true.mpr
  intro r _
  cases e : scan r n p birth with
  | false => rfl
  | true =>
    obtain ⟨ms,q,_,len,run,_,turn,st,_⟩ := scan_sound e
    exact (no ⟨ms,q,len,run,turn,st⟩).elim

/-- Crucially this equivalence has no hypothesis about the files. It does
    require evaluating the residual or proving its emptiness separately. -/
theorem minimum_iff (odd even : List (List Int)) :
    LeastStalemate 19 ↔ replayed (withResidual odd) (withResidual even)=true := by
  constructor
  · intro win
    obtain ⟨a,b,c,d⟩ := window_normalized.mp win
    simp only [replayed,ruled_if_none a,ruled_if_none b,ruled_if_none c,ruled_if_none d]
    rfl
  · exact suffices_for_nineteen (complete_partition odd _ _) (complete_partition even _ _)

/-- The residual only requires real terminal paths. Even if some impossible
    spatial patterns do not occur in the tables, they cause no obligation. -/
def InFile (keys : List (List Int)) (p : Pos) (n : Nat) :=
  ∀ (ms : List Move) (q : Pos) (l : Labels), ms.length=n →
    play p ms=some q → Trace 5 p birth ms q l → q.turn=white →
    stale q=true → signature q l ∈ keys

theorem residual_exact {keys : List (List Int)} {p : Pos} {n : Nat}
    (init : p=start ∨ p=darkStart) :
    scan (other keys) n p birth=false ↔ InFile keys p n := by
  constructor
  · intro no ms q l len _ tr turn st
    by_cases mem : signature q l ∈ keys
    · exact mem
    have good : Valid 5 p.board birth := by rcases init with rfl|rfl <;> exact initial_valid 5
    have found := scan_complete (r:=other keys) tr good turn st (by simp [accepts,other,mem])
    rw [len,no] at found; contradiction
  · intro cover
    cases run : scan (other keys) n p birth with
    | false => rfl
    | true =>
      obtain ⟨ms,q,l,len,game,tr,turn,st,accepted⟩ := scan_sound run
      have inList := cover ms q l len game tr turn st
      simp [accepts,other,inList] at accepted

theorem file_criterion (odd even : List (List Int)) :
    LeastStalemate 19 ↔
     (InFile odd darkStart 15 ∧ InFile even start 16 ∧
      InFile odd darkStart 17 ∧ InFile even start 18) ∧
      replayed (odd.map fromFields) (even.map fromFields)=true := by
  rw [minimum_iff odd even]
  have dark (k : List (List Int)) (n : Nat) :
      ruledOut (withResidual k) darkStart n = true ↔
      InFile k darkStart n ∧ ruledOut (k.map fromFields) darkStart n = true := by
    simp only [ruledOut,withResidual,List.all_cons,Bool.and_eq_true,Bool.not_eq_true',
      residual_exact (p:=darkStart) (.inr rfl)]
  have light (k : List (List Int)) (n : Nat) :
      ruledOut (withResidual k) start n = true ↔
      InFile k start n ∧ ruledOut (k.map fromFields) start n = true := by
    simp only [ruledOut,withResidual,List.all_cons,Bool.and_eq_true,Bool.not_eq_true',
      residual_exact (p:=start) (.inl rfl)]
  simp only [replayed,Bool.and_eq_true,dark,light]
  constructor
  · rintro ⟨⟨⟨⟨a,w⟩,b,x⟩,c,y⟩,d,z⟩
    exact ⟨⟨a,b,c,d⟩,⟨⟨w,x⟩,y⟩,z⟩
  · rintro ⟨⟨a,b,c,d⟩,⟨⟨w,x⟩,y⟩,z⟩
    exact ⟨⟨⟨⟨a,w⟩,b,x⟩,c,y⟩,d,z⟩

#check file_criterion
#print axioms minimum_iff
#print axioms file_criterion
end Chess.Reconstruct
