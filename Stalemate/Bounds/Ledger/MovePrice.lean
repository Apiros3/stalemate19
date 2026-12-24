import Stalemate.Bounds.Ledger.Delta
namespace Chess.Ledger
open Kind

def victim (p : Pos) (k : Kind) (m : Move) : Sq :=
  if takeEP p k m then (m.dst.1,m.src.2) else m.dst

theorem ep_facts {p : Pos} {m : Move} {k : Kind} (ok : allowed p k m = true)
    (ep : takeEP p k m = true) :
    k=pawn ∧ p.board m.dst=none ∧
    p.board (m.dst.1,m.src.2) = some (!p.turn,pawn) ∧
    (m.dst.1,m.src.2) ∈ squares ∧ (m.dst.1,m.src.2) ≠ m.src ∧
    (m.dst.1,m.src.2) ≠ m.dst ∧ (m.src.2=3 ∨ m.src.2=4) := by
  obtain ⟨hk,_,empty,ne,rank⟩ := of_decide_eq_true ep
  subst k
  simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
  have ps := ok.1.2
  simp [pseudo,pawnOK,empty,ne,ep] at ps
  have diff : (m.dst.1,m.src.2) ≠ m.dst := by
    intro eq; have taken := ps.2; rw [eq,empty] at taken; contradiction
  exact ⟨rfl,empty,ps.2,(mem_squares _).mpr ⟨ok.1.1.1.1.1.2.1,ok.1.1.1.1.1.1.2⟩,
    fun h => ne (show m.src.1 = (m.dst.1,m.src.2).1 from congrArg Prod.fst h.symm),diff,by split at rank <;> omega⟩

theorem payment (roof : Nat) {p : Pos} {k : Kind} {m : Move} :
    fee roof p k m = mark roof p.board (victim p k m) := by
  by_cases ep : takeEP p k m = true
  · have empty := (of_decide_eq_true ep).2.2.1
    simp only [fee,victim,ep,if_true]
    have no : mark roof p.board m.dst = 0 := by simp [mark,empty]
    rw [no,Nat.zero_add]
  · simp [fee,victim,ep]

theorem enemy_only {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true) :
    p.board (victim p k m) = none ∨ ∃ z, p.board (victim p k m) = some (!p.turn,z) := by
  unfold victim; split
  · next ep => exact .inr ⟨pawn,(ep_facts ok ep).2.2.1⟩
  · simp only [allowed,Bool.and_eq_true] at ok
    have land := ok.1.1.1.2
    cases e : p.board m.dst with
    | none => exact .inl rfl
    | some v =>
      obtain ⟨c,z⟩ := v
      simp [canLand,e] at land
      have cc : c=(!p.turn) := (by decide : ∀ a b : Bool, a≠b → a=(!b)) _ _ land.1
      exact .inr ⟨z,by rw [cc]⟩

theorem master_change {p : Pos} {k : Kind} {m : Move}
    (roof : Nat) (mode : Mode) (l : Labels) (ok : allowed p k m = true) :
    let v := victim p k m
    mass roof mode (after p k m).board (record roof p l k m) =
    mass roof mode p.board l - value roof mode m.src (some (p.turn,k)) (l m.src)
      - value roof mode v (p.board v) (l v)
      + value roof mode m.dst (some (p.turn,bornKind p k m))
        ((l m.src).add 1 (mark roof p.board v)) := by
  have h := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at h
  have src := h.1.1.1.1.2
  have hs := (mem_squares _).mpr h.1.1.1.1.1.1
  have ht := (mem_squares _).mpr h.1.1.1.1.1.2
  have ne : m.src ≠ m.dst := by
    intro eq; have land := h.1.1.1.2; simp [canLand,←eq,src] at land
  let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
  let u := write l m.src m.dst 1 (fee roof p k m)
  have reg := jump_sum roof mode p.board l (p.turn,bornKind p k m) 1 (fee roof p k m) hs ht ne
  change mass roof mode b u = _ at reg
  rw [src,payment] at reg
  intro v
  by_cases ep : takeEP p k m = true
  · obtain ⟨hk,empty,_,hv,ns,nt,_⟩ := ep_facts ok ep
    have noc : isCastle k m = false := by simp [isCastle,hk]
    simp only [after,record,noc,ep,if_true,Bool.false_eq_true,if_false]
    change mass roof mode (fun a => if a=(m.dst.1,m.src.2) then none else b a) u = _
    rw [erase_sum _ _ _ _ hv,reg,empty]
    have ee : v=(m.dst.1,m.src.2) := if_pos ep
    have bu : b (m.dst.1,m.src.2) = p.board (m.dst.1,m.src.2) := by simp [b,shift,ns,nt]
    have uu : u (m.dst.1,m.src.2) = l (m.dst.1,m.src.2) := by simp [u,write,nt]
    rw [bu,uu,←ee]
    have zero : value roof mode m.dst none (l m.dst) = 0 := rfl
    rw [zero]
    unfold v; omega
  · have actual : mass roof mode (after p k m).board (record roof p l k m) = mass roof mode b u := by
      simp only [after,record,if_neg ep]
      by_cases cs : isCastle k m = true
      · simp only [cs,if_true]; exact rook_delta ok cs roof mode u
      · simp only [if_neg cs]; rfl
    have eq : v=m.dst := if_neg ep
    rw [actual,eq]
    simpa only [victim,if_neg ep] using reg

end Chess.Ledger
