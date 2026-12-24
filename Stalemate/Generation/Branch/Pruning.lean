import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Branch.Guards
import Stalemate.Bounds.Ledger.Defence
namespace Chess.Branch
open Ledger Endpoint Kind
noncomputable section
variable {p q : Pos} {l r : Labels} {W B : Nat} {cs : Option Bool} {n : Node q}

theorem Faithful.transfer (f : Faithful n l cs officerDistance W) (a : Agreement l r) :
    Faithful n r cs officerDistance W := by
  have co : costAt n.view r cs officerDistance = costAt n.view l cs officerDistance := by
    funext s; simp only [costAt,(a s).1]
  have ofr : offerAt n.view r = offerAt n.view l := by
    funext s; simp only [offerAt,(a s).1]
  refine ⟨f.nodup,f.ids,?_,?_,f.books,co ▸ f.price,ofr ▸ f.gifts⟩
  · intro t ht own; rw [←(a t).1]; exact f.waiting t ht own
  · intro t ht z occ back; rw [←(a t).1] at back; exact f.rest t ht z occ back

theorem transfer_detours (e : Agreement l r) (long : Detour cs q l) (rD : RookDetour cs q l) :
    Detour cs q r ∧ RookDetour cs q r := by
  constructor
  · intro mode k occ orig
    rw [←(e _).1] at orig; rw [←(e _).2]
    exact long mode k occ orig
  · intro i x j z side a b c rx ri jx ji cross
    rw [←(e _).1] at ri ji
    rw [←(e _).2,←(e _).2]
    exact rD i x j z side a b c rx ri jx ji cross

theorem extra_same (e : Agreement l r) (m : Placement q) :
    extra m l cs = extra m r cs := by
  have eq : ∀ s, (l s).origin = (r s).origin := fun s => (e s).1
  have e : corridor m l cs = corridor m r cs := by simp only [corridor,eq]
  unfold extra; split <;> split <;> simp_all

/-- No W pawn needing file-changing captures finishes on rank 5 or higher.
    No counted pawn front lies on rank 5 or 6. -/
def low (n : Node q) (l : Labels) : Prop :=
  (∀ t ∈ squares, n.view.occ t → q.board t = some (white,pawn) →
    4 ≤ t.2 → (l t).origin.1=t.1) ∧
  (∀ t, n.view.Front t → t.2 ≠ 4 ∧ t.2 ≠ 5)

instance decLow : Decidable (low n l) :=
  decidable_of_iff ((∀ t ∈ squares, n.view.occ t → q.board t = some (white,pawn) →
      4 ≤ t.2 → (l t).origin.1=t.1) ∧
    (∀ t ∈ squares.map ahead, n.view.Front t → t.2 ≠ 4 ∧ t.2 ≠ 5))
    (and_congr Iff.rfl ⟨fun h t f => by
      obtain ⟨s,shown,eq,_⟩ := f.2
      exact h t (List.mem_map.mpr ⟨s,(n.view.located _ _ shown).1,eq.symm⟩) f,
      fun h t _ => h t⟩)


theorem low_fronts (small : low n l) : fronts n.view 3 = fronts n.view 5 := by
  funext t; apply propext
  by_cases f : n.view.Front t
  · obtain ⟨a,b⟩ := small.2 t f
    simp [-Classical.not_imp, Decidable.not_imp_iff_and_not,fronts,middle,zone,f]; arith
  · simp [fronts,f]

structure Guards (n : Node q) (l : Labels) (cs : Option Bool) (B : Nat) : Prop where
  base : Pass n 5 B (extra n.view l cs)
  opening : n.active=[] ∨ n.spare=0 →
    home n + extra n.view l cs + n.offers + count (fronts n.view 5) +
      (if low n l then 1 else 0) ≤ (B:Int)

structure Certified (q : Pos) (l : Labels) (cs : Option Bool) (W B : Nat) : Prop where
  terminal : Terminal q
  high : Bounds 5 q.board l W B
  shared : Shared cs q l
  net : total (priceAt q) + total (Defence.retained q l) ≤ (B : Int)
  every : ∀ n : Node q, Faithful n l cs officerDistance W → Guards n l cs B

theorem widen {w b roof : Nat} (lim : Bounds roof q.board l w b) (ew : w ≤ W) (eb : b ≤ B) :
    Bounds roof q.board l W B := by
  refine ⟨lim.valid,?_⟩
  intro mode
  have old := lim.limit mode
  cases mode <;> simp only [budget] at old ⊢ <;> arith

theorem from_totals {tags lowerTags : Labels} {mode : Option Bool}
    (h : Terminal q) (upper : Bounds 5 q.board tags W B)
    (lower : Bounds 3 q.board lowerTags W B) (same : Agreement tags lowerTags)
    (sh : Shared mode q tags) (long : Detour mode q tags) (rD : RookDetour mode q tags)
    (net : total (priceAt q) + total (Defence.retained q tags) ≤ (B:Int)) :
    Certified q tags mode W B := by
  obtain ⟨shortLong,shortR⟩ := transfer_detours same long rD
  refine ⟨h,upper,sh,net,?_⟩
  intro node faithful
  have pass := cuts upper sh long rD h (by decide) (n:=node)
    (fun _ _ _ _ _ => Nat.min_le_left _ _) faithful
  refine ⟨pass,?_⟩
  intro leaf
  split
  · next small =>
    have cheap : Cheap node.view 3 lowerTags := by
      intro t ht occ pawnAt ne
      rw [←(same _).1] at ne
      have bound : ¬4 ≤ t.2 := fun high => ne (small.1 _ ht occ pawnAt high)
      arith
    have leaf3 := (cuts lower (sh.transfer same) shortLong shortR h (by decide)
      cheap (faithful.transfer same)).leaf leaf
    rw [count_congr (low_fronts small),←extra_same same] at leaf3
    exact leaf3
  · exact pass.leaf leaf

theorem under_limits {ms : List Move} (enoughW : ms.length/2 ≤ W) (enoughB : (ms.length+1)/2 ≤ B) (init : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (run : play p ms=some q)
    (turn : q.turn=white) (stuck : stale q=true) :
    ∃ l cs, Certified q l cs W B := by
  have h := terminal init run turn stuck
  obtain ⟨tags,tr⟩ := trace_of_play 5 birth run
  obtain ⟨mode,sh,long,rD⟩ := tr.from_start_detours init
  have upper := widen (normalized tr init len turn (by decide)) enoughW enoughB
  obtain ⟨lowerTags,tr',same⟩ := tr.agree (b:=3) (r:=birth) (fun s => ⟨rfl,rfl⟩)
  have lower := widen (normalized tr' init len turn (by decide)) enoughW enoughB
  have net := Int.le_trans (Defence.combined tr init (by decide)) (Int.ofNat_le.mpr enoughB)
  exact ⟨tags,mode,from_totals h upper lower same sh long rD net⟩

theorem certify {ms : List Move} (init : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (run : play p ms=some q)
    (turn : q.turn=white) (stuck : stale q=true) :
    ∃ l cs, Certified q l cs (ms.length/2) ((ms.length+1)/2) :=
  under_limits (Nat.le_refl _) (Nat.le_refl _) init len run turn stuck

#print axioms certify
end
end Chess.Branch
