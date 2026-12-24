import Stalemate.Search.Memo.MemoSound

/-! Victim data retained in the actual cache: only the origin of each live
    White man and, for one designated missing, the number of charged moves.
    Ledger.gifts, labels of empty cells, Black labels and charges of survivors
    have no effect on the answer. -/
namespace Chess.Cpp.MemoDFS
open Ledger Groups Kind

def Linked (tg : Targets) (b : Board) (l a : Labels) :=
  ∀ s z, b s=some (white,z) →
    (l s).origin=(a s).origin ∧ (tg (l s).origin=none → (l s).paid=(a s).paid)

variable {tg : Targets} {r : Config} {p : Pos} {b : Board} {l a : Labels}
    {k : Kind} {m : Move} {pending : Option Bool} {w d ex sp : Nat} {due slack : Int}

theorem Linked.shift {s t : Sq} {c : Side} {z : Kind} (sync : Linked tg b l a)
    (occ : b s=some (c,k)) (u v : Nat) :
    Linked tg (Chess.shift b s t (c,z)) (write l s t u v) (write a s t u v) := by
  intro q j h
  by_cases eq : q=t
  · subst q
    simp [Chess.shift] at h
    rw [h.1] at occ
    obtain ⟨o,pay⟩ := sync s _ occ
    simp only [write,if_true,Label.add]
    exact ⟨o,fun h => congrArg (· + u) (pay h)⟩
  · simp [Chess.shift,eq] at h
    simpa only [write,if_neg eq] using sync q j h.2

theorem Linked.after (sync : Linked tg p.board l a) (ok : allowed p k m=true) :
    Linked tg (Chess.after p k m).board (record 5 p l k m) (record 5 p a k m) := by
  have h := ok
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  have src := h.1.1.1.1.2
  have reg := sync.shift (t:=m.dst) (z:=if promotes p.turn k m.dst then m.promote else k)
    src 1 (fee 5 p k m)
  simp only [Chess.after,record]
  by_cases cast : isCastle k m=true
  · simp only [cast,if_true]
    obtain ⟨_,s,t,old,_⟩ := castle_info ok cast
    have NE : corner p.turn (short m) ≠ m.dst := by
      rw [t]; cases p.turn <;> cases short m <;> decide
    have NS : corner p.turn (short m) ≠ m.src := by
      rw [s]; cases p.turn <;> cases short m <;> decide
    apply reg.shift (k:=rook)
    simp [Chess.shift,NE,NS,old]
  · simp only [cast,if_false]
    by_cases ep : takeEP p k m = true <;> simp only [ep,if_true,if_false]
    · intro q z occ
      change (if q=(m.dst.1,m.src.2) then none else _) = some (white,z) at occ
      by_cases gone : q=(m.dst.1,m.src.2) <;> simp only [gone,if_true,if_false] at occ
      · contradiction
      · exact reg _ _ occ
    · exact reg

theorem Linked.find (sync : Linked tg p.board l a) (i : Sq) :
    findWhite p l i=findWhite p a i := by
  unfold findWhite
  have eq : (fun s => decide ((l s).origin=i ∧ (p.board s).map Prod.fst=some white)) =
      (fun s => decide ((a s).origin=i ∧ (p.board s).map Prod.fst=some white)) := by
    funext s
    cases h : p.board s with
    | none => simp
    | some u =>
      rcases u with ⟨c,j⟩
      cases c
      · simp [white]
      · simp [(sync s j h).1]
  rw [eq]

theorem Linked.need (sync : Linked tg p.board l a) (pend : Option Bool) :
    Cpp.need tg p l pend = Cpp.need tg p a pend := by
  have eq : contribution tg p l pend = contribution tg p a pend := by
    funext i
    unfold contribution
    rw [sync.find i]
  unfold Cpp.need; rw [eq]

private theorem on_live {s : Sq} (h : s ∈ live p) : ∃ z, p.board s=some (white,z) := by
  have own := (List.mem_filter.mp h).2
  cases e : p.board s with
  | none => simp [owns,e] at own
  | some u => rcases u with ⟨c,z⟩; simp [owns,e] at own; exact ⟨z,by rw [own]⟩

theorem Linked.missing (sync : Linked tg p.board l a) :
    missingLive tg p l = missingLive tg p a := by
  apply List.filter_congr
  intro s h
  obtain ⟨_,occ⟩ := on_live h
  rw [(sync _ _ occ).1]

abbrev nodeWith (p : Pos) (l : Labels) (w d : Nat) (pending : Option Bool) (due slack : Int) :
    Node := ⟨p,l,w,d,pending,due,slack⟩

theorem Linked.reach (sync : Linked tg p.board l a) :
    canReach (nodeWith p l w d pending due slack) (missingLive tg p a) sp =
    canReach (nodeWith p a w d pending due slack) (missingLive tg p a) sp := by
  funext q
  unfold canReach
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor <;> rintro ⟨s,h,t⟩ <;> refine ⟨s,h,?_⟩ <;>
    obtain ⟨z,occ⟩ := on_live (List.mem_filter.mp h).1 <;>
    simpa only [nodeWith,(sync _ _ occ).1] using t

theorem Linked.masks (sync : Linked r.tg p.board l a) (cap sp : Nat) :
    Cpp.masks r (nodeWith p l w d pending due slack) cap sp =
    Cpp.masks r (nodeWith p a w d pending due slack) cap sp := by
  unfold Cpp.masks
  change tests p (missingLive r.tg p l) pending (canReach _ (missingLive r.tg p l) sp) _ _ _ _ _ = _
  rw [sync.missing,sync.reach]

theorem Linked.inspect (sync : Linked r.tg p.board l a) :
    Cpp.inspect r (nodeWith p l w d pending due slack) =
    Cpp.inspect r (nodeWith p a w d pending due slack) := by
  have nd : dNeed r (nodeWith p l w d pending due slack) =
      dNeed r (nodeWith p a w d pending due slack) := sync.need pending
  have ms := sync.masks (w:=w) (d:=d) (pending:=pending) (due:=due) (slack:=slack)
  simp only [Cpp.inspect,nd,ms]
  rfl

end Chess.Cpp.MemoDFS
