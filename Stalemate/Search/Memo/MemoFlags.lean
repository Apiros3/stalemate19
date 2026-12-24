import Stalemate.Search.Memo.MemoVictim

/-! Arithmetic interpretation of flags. Bytes and fields are named by
    bit significance, independent of the byte order used to store a word. -/
namespace Chess.Cpp.MemoDFS
open Ledger Groups Kind

def epDigit (ep : Option Sq) := (ep.map index).getD 0

def rightsDigit (p : Pos) :=
  (p.rights white false).toNat + 2*(p.rights white true).toNat +
    4*(p.rights black false).toNat + 8*(p.rights black true).toNat

def flagWord (g : Nat) (n : Node) :=
  g*4294967296 + n.slack.toNat*16777216 + n.doomed.toNat*1048576 +
  n.w*65536 + n.a*4096 + (!n.p.turn).toNat*2048 + n.pending.isSome.toNat*1024 +
  rightsDigit n.p*64 + epDigit n.p.ep

def Within (g : Nat) (n : Node) :=
  g < 2^32 ∧ 0 ≤ n.slack ∧ n.slack ≤ 255 ∧ 0 ≤ n.doomed ∧ n.doomed ≤ 15

variable {r : Config} {n u : Node} {v w : Victim} {g h : Nat}
  {ep ep' : Option Sq} {s t : Sq}

theorem within_of_ready {dep : Nat} (gen : g < 2^32) (yes : ready r n dep=true) :
    Within g n := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨gen,yes.1.2⟩

theorem square_index_bound (hs : s ∈ squares) : index s < 64 := by
  obtain ⟨x,y⟩ := (mem_squares s).mp hs
  unfold index; omega

theorem square_index_unique (hs : s ∈ squares) (ht : t ∈ squares) (eq : index s=index t) :
    s=t := by
  obtain ⟨x,y⟩ := (mem_squares s).mp hs
  obtain ⟨x',y'⟩ := (mem_squares t).mp ht
  unfold index at eq; apply Prod.ext <;> omega

theorem epBound (ok : validEP ep) : epDigit ep<64 := by
  cases ep with
  | none => decide
  | some s => exact square_index_bound ok.1

theorem epUnique (a : validEP ep) (b : validEP ep') (eq : epDigit ep=epDigit ep') :
    ep=ep' := by
  cases ep <;> cases ep' <;> simp [epDigit,validEP] at a b eq ⊢
  · omega
  · omega
  · exact square_index_unique a.1 b.1 eq

theorem rightsBound (p : Pos) : rightsDigit p < 16 := by
  have a := Bool.toNat_le (p.rights white false)
  have b := Bool.toNat_le (p.rights white true)
  have c := Bool.toNat_le (p.rights black false)
  have d := Bool.toNat_le (p.rights black true)
  unfold rightsDigit; omega

private theorem bitEq {x y : Bool} (h : x.toNat=y.toNat) : x=y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem rightsUnique {p q : Pos} (eq : rightsDigit p=rightsDigit q) :
    p.rights=q.rights := by
  have a := Bool.toNat_le (p.rights white false)
  have b := Bool.toNat_le (p.rights white true)
  have c := Bool.toNat_le (p.rights black false)
  have d := Bool.toNat_le (p.rights black true)
  have e := Bool.toNat_le (q.rights white false)
  have f := Bool.toNat_le (q.rights white true)
  have i := Bool.toNat_le (q.rights black false)
  have j := Bool.toNat_le (q.rights black true)
  unfold rightsDigit white black at *
  funext col sh
  cases col <;> cases sh <;> apply bitEq <;> omega

theorem flagBound (recn : Recorded r n v) (limit : Within g n) :
    flagWord g n < 2^64 := by
  have clock := recn.clock
  have ep := epBound recn.ep
  have rights := rightsBound n.p
  have side := Bool.toNat_le (!n.p.turn)
  have pend := Bool.toNat_le n.pending.isSome
  unfold Within at limit
  unfold flagWord
  omega

theorem flagUnique (recn : Recorded r n v) (recu : Recorded r u w)
    (a : Within g n) (b : Within h u) (eq : flagWord g n=flagWord h u) :
    g=h ∧ n.p.turn=u.p.turn ∧ n.p.rights=u.p.rights ∧ n.p.ep=u.p.ep ∧
      n.w=u.w ∧ n.a=u.a ∧ n.pending.isSome=u.pending.isSome ∧
      n.doomed=u.doomed ∧ n.slack=u.slack := by
  have c := recn.clock
  have d := recu.clock
  have en := epBound recn.ep
  have eu := epBound recu.ep
  have rn := rightsBound n.p
  have ru := rightsBound u.p
  have sn := Bool.toNat_le (!n.p.turn)
  have su := Bool.toNat_le (!u.p.turn)
  have pn := Bool.toNat_le n.pending.isSome
  have pu := Bool.toNat_le u.pending.isSome
  unfold Within at a b
  unfold flagWord at eq
  have side : (!n.p.turn)=(!u.p.turn) := bitEq (by omega)
  have side' : n.p.turn=u.p.turn := by simpa using side
  exact ⟨by omega,side',rightsUnique (by omega),epUnique recn.ep recu.ep (by omega),
    by omega,by omega,bitEq (by omega),by omega,by omega⟩

end Chess.Cpp.MemoDFS
