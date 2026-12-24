import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Matching.FilterGo
namespace Chess.Post.Match
open Ledger Endpoint Generator.Cpp Generator.Cpp.Cover Kind
noncomputable section

/-- C++ uses the possible pin ray and the clear region between pawn and
    king. The hypothetical attacker need not itself be a final enemy. -/
def possible (i : Input) (s : Sq) :=
  (∀ u ∈ squares, between i.king s u=true → i.obs u=false) ∧ ∃ a, i.ray s a

def forbidden (i : Input) (q : Pos) (t : Sq) :=
  ∃ s ∈ squares, q.board s=some (white,pawn) ∧
    t.2=s.2+1 ∧ one s.1 t.1=true ∧
    (¬possible i s ∨ (diag i.king s=true ∧ diag i.king t=true))

instance (i : Input) (s : Sq) : Decidable (possible i s) := by
  unfold possible
  exact decidable_of_iff ((∀ u ∈ squares, between i.king s u=true → i.obs u=false) ∧
      ∃ a ∈ squares, i.ray s a)
    (and_congr_right fun _ => ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,h.1.1,h⟩⟩)

instance (i : Input) (q : Pos) (t : Sq) : Decidable (forbidden i q t) := by
  unfold forbidden
  infer_instance

variable {p : Table} {i : Input} {q : Pos} {k s a t : Sq}

set_option maxHeartbeats 1000000 in
private theorem along (pin : between a k s=true)
    (rise : t.2=s.2+1) (file : one s.1 t.1=true)
    (d : diag k s=true) (e : diag k t=true) :
    t=k ∨ t=a ∨ between a k t=true := by
  simp only [between,Prod.ext_iff,mid,diag,one,decide_eq_true_eq] at pin file d e ⊢
  rcases pin with p|p|p|p
  · exfalso; arith
  · exfalso; arith
  · by_cases same : t.1=k.1 ∧ t.2=k.2
    · exact .inl same
    right
    by_cases other : t.1=a.1 ∧ t.2=a.2
    · exact .inl other
    right; right; right; left; rcases p with ⟨_,_,_|_⟩ <;> arith
  · by_cases same : t.1=k.1 ∧ t.2=k.2
    · exact .inl same
    right
    by_cases other : t.1=a.1 ∧ t.2=a.2
    · exact .inl other
    right; right; right; right; rcases p with ⟨_,_,_|_⟩ <;> arith

private theorem inner (pin : between a k s=true) (inside : between k s t=true) :
    between a k t=true ∧ t≠s := by
  have ne : t ≠ s := by
    intro eq; subst t
    simp only [between,mid,decide_eq_true_eq] at inside; arith
  refine ⟨?_,ne⟩
  simp only [between,mid,decide_eq_true_eq] at pin inside ⊢
  rcases pin with h|h|h|h
  · left; rcases inside with g|g|g|g <;> arith
  · right; left; rcases inside with g|g|g|g <;> arith
  · right; right; left; rcases inside with g|g|g|g <;> arith
  · right; right; right; rcases inside with g|g|g|g <;> arith

theorem safe (v : Cover.Valid i q) (live : alive q t) :
    ¬forbidden i q t := by
  rintro ⟨s,on,occ,rise,file,illegal⟩
  obtain ⟨a,pin,ne,out⟩ := v.terminal.capture_pin on live.1 occ rise file live.2
  have seg := pin.2.2.1
  rw [v.terminal.whiteTurn,←v.king] at seg
  rcases illegal with no|⟨d,e⟩
  · apply no
    refine ⟨?_,a,(v.source pin).1⟩
    intro u hu midway
    obtain ⟨line,ns⟩ := inner seg midway
    rw [v.king,←v.terminal.whiteTurn] at line
    have gap := pin.2.2.2 u hu line ns
    apply Bool.eq_false_iff.mpr
    intro seen
    have fixed := (v.thinner u hu seen).2
    contradiction
  · rcases along seg rise file d e with same|same|line
    · exact (v.enemy live.1 live.2).2.1 same
    · exact ne same
    · rw [v.king,out] at line; contradiction

theorem Geometry.free (g : Geometry p q) (h : alive q t) : p.available t :=
  ⟨(g.valid.enemy h.1 h.2).1,g.safe _ h,(g.valid.enemy h.1 h.2).2.2⟩

theorem Geometry.target (g : Geometry p q) {j : Request} (req : j ∈ p.jobs) :
    ∃ a, alive q a ∧ ∀ x : Pay, x.x=a → x.kind=colourAt q a → p.hit x j := by
  have h := (g.layout j).mp req
  have v := g.valid
  cases j with
  | block a =>
    have seat : p.i.caps a := h
    exact ⟨a,⟨(v.caps a seat).1,(v.caps a seat).2.2⟩,fun _ eq _ => eq⟩
  | pin y =>
    obtain ⟨_,_,a,pin⟩ := v.pins y h
    obtain ⟨ray,z,occ,align⟩ := v.source pin
    have yes : alive q a := ⟨pin.1,z,occ⟩
    refine ⟨a,yes,?_⟩
    intro x loc kind
    simp only [Table.hit,loc,kind,colourAt,occ,Option.getD_some]
    exact ⟨⟨ray,g.free yes⟩,align⟩
  | escape t =>
    have yes : p.i.escape t := h
    obtain ⟨inside,ne,near,empty⟩ := yes
    rw [v.king] at ne near
    obtain ⟨a,ha,z,_,_,here,_,hit⟩ := v.terminal.mob_source inside ne near
      (fun e => empty ((v.friends _ inside).mpr e))
    refine ⟨a,⟨ha,z,here⟩,?_⟩
    intro x loc kind
    rw [Table.hit,loc,kind,colourAt,here]
    exact hit _ v.thinner

#print axioms safe
#print axioms Geometry.target
end
end Chess.Post.Match
