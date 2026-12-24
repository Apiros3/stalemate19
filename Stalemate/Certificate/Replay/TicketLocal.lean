import Stalemate.Certificate.Replay.TicketRange
/-! Each subtree may carry just the rows it needs. Only positive membership
    tests transfer. A traversal on an empty list proves an empty subtree. -/
namespace Chess.Generator.Scan.Ticket
open Chess.Cpp

theorem check_mono {a b : List Raw} (sub : a ⊆ b) (n : Nat) (p : Proposal)
    (ok : checkOffer n (index a) p=true) : checkOffer n (index b) p=true := by
  unfold checkOffer at *
  split <;> try rfl
  next accepted =>
    rw [if_pos accepted] at ok
    simpa [index] using sub (member ok)

theorem branch_mono {a b c d : List Raw} (ac : a ⊆ c) (bd : b ⊆ d)
    (z : Seed) (ok : Joint.branch (index a) (index b) z=true) :
    Joint.branch (index c) (index d) z=true := by
  rw [Joint.branch_eq] at ok ⊢
  simp only [visit_eq,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  exact ⟨fun x h => check_mono ac _ _ (ok.1 x h), fun x h => check_mono bd _ _ (ok.2 x h)⟩

theorem run_mono {a b c d : List Raw} (ac : a ⊆ c) (bd : b ⊆ d)
    (w : Split.Work) (ok : Split.run (index a) (index b) w=true) :
    Split.run (index c) (index d) w=true := by
  simp only [Split.run,scanCalls_eq,Split.finish,List.all_eq_true] at ok ⊢
  intro tail h cs mode k on
  specialize ok tail h cs mode k on
  unfold Joint.kingStep at ok ⊢
  split <;> try rfl
  next trigger =>
    rw [if_pos trigger] at ok
    apply List.all_eq_true.mpr
    intro z mem
    have test := List.all_eq_true.mp ok z mem
    unfold Joint.start at test ⊢
    dsimp only at test ⊢
    split <;> try rfl
    next guard =>
      rw [if_pos guard] at test
      exact branch_mono ac bd _ test

theorem liftPart {a b c d : List Raw} {i : Nat} {p : List Nat}
    (ac : a ⊆ c) (bd : b ⊆ d) (ok : part a b i p=true) : part c d i p=true := by
  unfold part at *
  cases e : Split.select i p with
  | none => simp [e] at ok
  | some w =>
    rw [e] at ok
    exact run_mono ac bd _ ok

theorem emptyPart {i : Nat} {p : List Nat} (ok : part [] [] i p=true) (c d : List Raw) :
    part c d i p=true := liftPart (List.nil_subset _) (List.nil_subset _) ok

theorem includeAll {a b : List Raw} (ok : a.all (index b)=true) : a ⊆ b :=
  fun _ h => member (List.all_eq_true.mp ok _ h)

#print axioms liftPart
#print axioms emptyPart
end Chess.Generator.Scan.Ticket
