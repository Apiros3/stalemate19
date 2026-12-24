import Stalemate.Search.Memo.MemoEntry

/-! Concrete finite keys and the invariant reached from any solver root.
    No assumption about key injectivity or the hash function is required. -/
namespace Chess.Cpp.MemoDFS
open Ledger Groups Kind

structure Key where
  men : List Cell
  turn : Side
  rights : Bool × Bool × Bool × Bool
  ep : Option Sq
  w : Nat
  a : Nat
  pending : Bool
  doomed : Int
  slack : Int
  deriving DecidableEq

def key (r : Config) (n : Node) : Key :=
  ⟨ids.map (cell r n),n.p.turn,
    (n.p.rights white false,n.p.rights white true,n.p.rights black false,n.p.rights black true),
    n.p.ep,n.w,n.a,n.pending.isSome,n.doomed,n.slack⟩

def policy (r : Config) (hash : Node → Nat) (bits : Nat) : Policy Key := ⟨key r,hash,bits⟩

structure Good (r : Config) (n : Node) : Prop where
  valid : Valid 5 n.p.board n.l
  royals : Royals n.p
  pending : n.pending=none ∨ n.pending=r.castle

variable {r : Config} {n u : Node} {m : Move}

theorem good_root (r : Config) (c : Side) (w a delta : Nat) :
    Good r (root r c w a delta) :=
  ⟨initial_valid 5,royals_start,.inr rfl⟩

theorem Good.step (g : Good r n) (h : allowed n.p (asKind n.p m.src) m=true) :
    Good r (child r n m) := by
  refine ⟨valid_step g.valid h,royals_after g.royals h,?_⟩
  simp only [child,advance,remaining]
  split <;> first | exact .inl rfl | exact g.pending

theorem live_equal (g : Good r n) (h : Good r u)
    (eq : ids.map (cell r n)=ids.map (cell r u)) :
    n.p.board=u.p.board ∧ n.p.royal=u.p.royal ∧ Linked r.tg n.p.board n.l u.l := by
  refine ⟨?_,?_,?_⟩
  · funext s
    cases a : n.p.board s with
    | some v => exact (move_across g.valid h.valid eq a).1.symm
    | none =>
      cases e : u.p.board s with
      | none => rfl
      | some v => rw [(move_across h.valid g.valid eq.symm e).1] at a; contradiction
  · funext c
    obtain ⟨occ,id,_⟩ := move_across g.valid h.valid eq (g.royals c)
    apply h.valid.distinct _ _ _ _ occ (h.royals c)
    rw [id,royal_id g.valid (g.royals c),royal_id h.valid (h.royals c)]
  · intro s z occ
    obtain ⟨_,id,pay⟩ := move_across g.valid h.valid eq occ
    refine ⟨id.symm,fun miss => ?_⟩
    simpa [tally,id,miss,white] using pay.symm

theorem equivalent_key (g : Good r n) (h : Good r u) (eq : key r n=key r u) :
    Equivalent r n u := by
  obtain ⟨p,l,w,a,b,d,z⟩ := n
  obtain ⟨q,v,w',a',b',d',z'⟩ := u
  simp only [key,Key.mk.injEq,Prod.mk.injEq] at eq
  obtain ⟨men,turn,⟨wf,wt,bf,bt⟩,ep,ew,ea,pending,ed,ez⟩ := eq
  obtain ⟨board,royal,sync⟩ := live_equal g h men
  have rights : p.rights=q.rights := by
    funext c sh
    cases c <;> cases sh <;> assumption
  have pos : p=q := by
    cases p; cases q
    congr
  have same : b=b' := by
    have gb : b=none ∨ b=r.castle := g.pending
    have hb : b'=none ∨ b'=r.castle := h.pending
    cases b <;> cases b' <;> simp_all
  subst q w' a' b' d' z'
  exact .intro sync

theorem concrete_law (r : Config) (hash : Node → Nat) (bits : Nat) :
    Law r (Good r) (policy r hash bits) := by
  refine ⟨fun _ g _ ok => g.step ok,?_⟩
  intro n u g h eq
  have same := equivalent_key g h eq
  have rank : n.rank=u.rank := by cases same; rfl
  refine ⟨rank,?_⟩
  rw [search,search,rank]
  exact same.answer _

theorem cached_root (r : Config) (hash : Node → Nat) (bits : Nat)
    (c : Side) (w a delta : Nat) :
    (cached r (policy r hash bits) (root r c w a delta)).found =
    (search r (root r c w a delta)).found :=
  cached_correct (concrete_law r hash bits) (good_root r c w a delta)

#print axioms cached_root
end Chess.Cpp.MemoDFS
