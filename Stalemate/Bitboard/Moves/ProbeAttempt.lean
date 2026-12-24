import Stalemate.Bitboard.Moves.ProbeFields
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}

def slope (cfg : Config) (x : Frame) (m : BitSearch.Move) :=
  if x.c=0 then nextW cfg x.b m x.slack else nextB cfg x.b m x.slack

theorem accepted (made : attempt ⟨cfg,false,0⟩ x ex sp m=some y) :
    y.b=x.b.make m (nextPay cfg x.c m) ∧
    y.pending=(x.pending && (x.c==1 || m.castle==32)) ∧
    y.dom=x.dom-nextPay cfg x.c m ∧ y.slack=slope cfg x m ∧
    (x.c=1 → m.cap<32 → cfg.tar[m.cap]! = 64) := by
  have side : x.c=1 → m.cap<32 → cfg.tar[m.cap]! = 64 := by
    intro black cap
    exact (attempt_board (.inr black) made).2 black cap
  have he : ∀ z, attempt ⟨cfg,false,0⟩ x ex sp m = some z →
      z.b=x.b.make m (nextPay cfg x.c m) ∧
      z.pending=(x.pending && (x.c==1 || m.castle==32)) ∧
      z.dom=x.dom-nextPay cfg x.c m ∧ z.slack=slope cfg x m := by
    let P := fun o : Option Frame => ∀ z, o=some z →
      z.b=x.b.make m (nextPay cfg x.c m) ∧
      z.pending=(x.pending && (x.c==1 || m.castle==32)) ∧
      z.dom=x.dom-nextPay cfg x.c m ∧ z.slack=slope cfg x m
    change P _
    rw [attempt,choose_natural _ x ex sp m none some P]
    have no : P none = True := by simp [P]
    have yes : P (some ⟨x.b.make m (nextPay cfg x.c m),1-x.c,x.w-(1-x.c),
        x.a-x.c,x.depth+1,x.pending && (x.c==1 || m.castle==32),
        x.dom-nextPay cfg x.c m,slope cfg x m⟩) = True := by simp [P]
    clear made side
    cases x with
    | mk b c w a d p dom sl =>
      dsimp only [nextPay, Fast.payment,slope,nextW,nextB] at yes
      simp only [choose,Id.run,Id.bind_eq,Id.pure_eq]
      cases col : (c==0) <;> cases cs : (m.castle==32)
      all_goals
        have ec := beq_iff_eq (a:=c) (b:=0)
        rw [col] at ec
        have es := beq_iff_eq (a:=m.castle) (b:=32)
        rw [cs] at es
        simp only [col,cs,← ec,← es, bne, Bool.not_true, Bool.not_false,
          Bool.and_false, Bool.and_true, Bool.toNat_false, Bool.false_eq_true,
          if_true, if_false, no, ite_self] at yes ⊢
      all_goals try simp only [yes,no,ite_self]
      all_goals
        cases ch : (decide (m.cap<32) && (decide (m.id<8) || (!(cfg.kind[m.id]! == 5)) || cfg.tar[m.id]! == 64)) <;>
          simp only [ch] at yes <;> cases tag : (cfg.tar[m.id]! == 64) <;>
          simp only [ch,tag,Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,if_true,if_false] at yes ⊢ <;>
          try simp only [yes,no,ite_self]
  obtain ⟨b,p,d,s⟩ := he _ made
  exact ⟨b,p,d,s,side⟩
end BitSearch.Correct.Physical
