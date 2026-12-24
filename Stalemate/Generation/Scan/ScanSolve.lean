import Stalemate.Generation.Scan.ScanPlain
/-! The cover recursion always removes at least the selected escape when
    processing extras. Its fuel counts remaining squares, not legal plies. -/
namespace Chess.Generator.Scan.Plain
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo

structure Left where
  m : Mask
  dec : DecidablePred m
attribute [scoped instance] Left.dec

def Left.after (s : Left) (c : Choice) : Left :=
  ⟨removes s.m c.op.hits,fun _ => by unfold removes; infer_instance⟩
def Left.active (s : Left) := fun u => decide (s.m u)
def Left.pick (s : Left) := Branch.bitOrder.find? s.active
def Left.card (s : Left) := (Branch.bitOrder.filter s.active).length

theorem Left.pick_eq (s : Left) : s.pick=firstBit s.m := by
  rfl

theorem less {s : Left} {c : Choice} {t : Sq} (p : s.pick=some t) (hit : c.op.hits t) :
    (s.after c).card<s.card := by
  have mem : t ∈ Branch.bitOrder.filter s.active :=
    List.mem_filter.mpr ⟨List.mem_of_find?_eq_some p,List.find?_some p⟩
  have le : ((Branch.bitOrder.filter s.active).filter fun u => decide (¬c.op.hits u)).length <
      s.card := List.length_filter_lt_length_iff_exists.mpr ⟨t,mem,by simp [hit]⟩
  rw [List.filter_filter] at le
  have e : (s.after c).active = (fun a => decide (¬c.op.hits a) && s.active a) := by
    funext a; apply Bool.eq_iff_iff.mpr
    simp only [Left.active,decide_eq_true_eq,Left.after,removes,Bool.and_eq_true]
    exact and_comm
  unfold Left.card; rw [e]; exact le

def finish (row : Raw) : Nat → Left → Int → Bool
  | 0, _, _ => false
  | fuel+1, s, b =>
    if b<0 then false else
    match s.pick with
    | none => true
    | some t => (extras row).any fun c =>
      decide (c.op.hits t ∧ c.op.delta ≤ b) &&
      finish row fuel (s.after c) (b-c.op.delta)

def search (row : Raw) : List Job → Left → Int → Bool
  | [], s, b => finish row (s.card+1) s b
  | j::js, s, b => (pool row j).any fun c =>
    decide (0≤c.op.delta ∧ c.op.delta≤b) && search row js (s.after c) (b-c.op.delta)

def test (row : Raw) (budget : Int) :=
  let b := budget - total (debit row)
  decide (0≤b) && search row (Geo.jobs row)
    ⟨(Match.input row).escape,Geo.dEscape row⟩ b

variable {row : Raw} {q : Pos} {m : Mask} {b : Int} {js : List Job}

theorem finish_ok (h : Need (Match.input row) m b) :
    ∀ (s : Left) (fuel : Nat), s.m=m → s.card<fuel → finish row fuel s b=true := by
  induction h with
  | clear ok done =>
    rintro s (_|n) rfl amt
    · arith
    have no : s.pick=none := List.find?_eq_none.mpr fun t _ e => done t (of_decide_eq_true e)
    rw [finish,if_neg (Int.not_lt.mpr ok),no]
  | @follow m b t op ok first legal hit fits _ ih =>
    rintro s (_|n) rfl amt
    · arith
    obtain ⟨d,first⟩ := first
    rw [Subsingleton.elim d s.dec] at first
    have p := s.pick_eq.trans first
    rw [finish,if_neg (Int.not_lt.mpr ok),p]
    obtain ⟨c,hc,rfl⟩ := optional_mem legal
    have lt := less (c:=c) p hit
    exact List.any_eq_true.mpr ⟨c,hc,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨hit,fits⟩,ih (s.after c) n rfl (by arith)⟩⟩

theorem search_ok (v : Cover.Valid (Match.input row) q) (h : Search (Match.input row) js m b) :
    js ⊆ jobs (Match.input row) → ∀ s : Left, s.m=m → search row js s b=true := by
  induction h with
  | extras need =>
    rintro _ s rfl
    rw [search]
    exact finish_ok need s _ rfl (by arith)
  | @group m b j js op legal low fits _ ih =>
    rintro sub s rfl
    obtain ⟨c,hc,rfl⟩ := pooled v ((v.jobsRequired j).mp (sub List.mem_cons_self)) legal
    rw [search]
    exact List.any_eq_true.mpr ⟨c,hc,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨low,fits⟩,
       ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)) (s.after c) rfl⟩⟩

theorem test_ok (v : Cover.Valid (Match.input row) q)
    (h : canCover (Match.input row) b) : test row b=true := by
  rw [test,debit_eq,Geo.jobs_eq]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1,search_ok v h.2 (fun _ e => e) _ rfl⟩

#print axioms test_ok
end Chess.Generator.Scan.Plain
