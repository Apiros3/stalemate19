import Stalemate.Constructive.Lists
import Stalemate.Generation.Matching.FilterMatch

namespace Chess.Post.Match
open Ledger Endpoint Generator.Cpp
noncomputable section

def total (xs : List Pay) (f : Pay → Nat) := (xs.map f).sum

structure Funds (p : Table) (xs : List Pay) (w q b : Nat) (opened : Bool) : Prop where
  white : total xs Pay.cost ≤ w
  quiet : total xs Pay.quietCost ≤ q
  black : total xs Pay.moves ≤ b
  paid : total xs Pay.cost + total xs Pay.quietCost + p.drops ≤ q+w
  first : opened=true ∨ total xs Pay.quietCost < q ∨ ∃ a ∈ xs, a.opens=true

variable {p : Table} {a : Pay} {ts : List Request}
  {xs ys : List Pay} {t : Request} {w q b : Nat} {opened : Bool}

theorem total_perm (perm : xs.Perm ys) (f : Pay → Nat) : total xs f=total ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [total] at ih ⊢; omega
  | swap => simp [total]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem Funds.perm (h : Funds p xs w q b opened) (per : xs.Perm ys) :
    Funds p ys w q b opened := by
  constructor
  · rw [←total_perm per]; exact h.white
  · rw [←total_perm per]; exact h.quiet
  · rw [←total_perm per]; exact h.black
  · rw [←total_perm per,←total_perm per]; exact h.paid
  · rw [←total_perm per]
    exact h.first.imp_right (Or.imp_right fun ⟨a,m,k⟩ => ⟨a,per.subset m,k⟩)

theorem Funds.check (h : Funds p xs w q b opened) (v : ∀ a ∈ xs, Valid p a) :
    (opened=false → 0<q) ∧ p.drops ≤ q+w := by
  have paid := h.paid
  refine ⟨?_,by omega⟩
  intro no
  rcases h.first with yes|spare|⟨a,m,op⟩
  · simp [yes] at no
  · omega
  have charge := (h.perm (List.finite_perm_cons_erase m)).quiet
  have due := (v a m).opens op
  simp [total,Pay.quietCost,due] at charge
  omega

theorem Funds.pay (h : Funds p (a::xs) w q b opened) (v : ∀ y ∈ a::xs, Valid p y) :
    a.moves ≤ b ∧ a.cost ≤ w ∧
    (a.quiet → 0<q ∧ (1<q ∨ opened=true ∨ a.opens=true)) ∧
    Funds p xs (w-a.cost) (q-a.quietCost) (b-a.moves) (opened || a.opens) := by
  obtain ⟨white,cash,black,paid,op⟩ := h
  have head (f : Pay → Nat) : total (a::xs) f=f a+total xs f := by simp [total]
  simp only [head,List.mem_cons] at white cash black paid op
  refine ⟨by omega,by omega,?_,by omega,by omega,by omega,by omega,?_⟩
  · intro quiet
    have fee : a.quietCost=1 := by simp [Pay.quietCost,quiet]
    refine ⟨by omega,?_⟩
    rcases op with yes|spare|⟨x,mem,op⟩
    · exact .inr (.inl yes)
    · omega
    rcases mem with rfl|m
    · exact .inr (.inr op)
    have val := (v x (List.mem_cons_of_mem _ m)).opens op
    have tail : total xs Pay.quietCost=1+total (xs.erase x) Pay.quietCost := by
      rw [total_perm (List.finite_perm_cons_erase m)]
      simp [total,Pay.quietCost,val]
    omega
  · rcases op with yes|spare|⟨x,mem,op⟩
    · exact .inl (by simp [yes])
    · exact .inr (.inl (by omega))
    rcases mem with rfl|m
    · exact .inl (by simp [op])
    · exact .inr (.inr ⟨x,m,op⟩)

/-- Necessary dynamic tests in generate(), on top of location, legal
    man, static movement flags and the victim links of a payment. -/
def listed (p : Table) (w q b : Nat) (a : Pay) (t : Request) :=
  Valid p a ∧ p.hit a t ∧ a.moves≤b ∧
  a.moves + p.count (p.next a p.jobs) ≤ b ∧
  (a.quiet → 1<q ∨ a.opens=true) ∧ a.cost ≤ w

def Lists (p : Table) (w q b : Nat) (xs : List Pay) :=
  ∀ a ∈ xs, ∀ t ∈ p.jobs, p.hit a t → listed p w q b a t

def Covers.perm (cov : Covers p xs ts) (per : xs.Perm ys) : Covers p ys ts := by
  intro t h; obtain ⟨a,mem,ok⟩ := cov t h; exact ⟨a,per.subset mem,ok⟩

theorem generate {pos : Pos} (g : Geometry p pos) (v : ∀ a ∈ xs, Valid p a)
    (cov : Covers p xs p.jobs) (fund : Funds p xs w q b false) :
    Lists p w q b xs := by
  intro a mem t _ hit
  have per := List.finite_perm_cons_erase mem
  obtain ⟨limit,white,quiet,tail⟩ := (fund.perm per).pay (fun x h => v x (per.symm.subset h))
  have support := remove (cov.perm per)
  have bcost := charge g (xs:=xs.erase a) (ts:=p.next a p.jobs)
    (fun x hx => v x (List.mem_of_mem_erase hx)) (fun _ h => (List.mem_filter.mp h).1)
    (g.once.sublist List.filter_sublist) support
  have available := tail.black
  unfold total at available
  exact ⟨v _ mem,hit,limit,by omega,fun h => by simpa using (quiet h).2,white⟩

/-- go(). Even without the retain-on-overflow exit, every next request
    chosen by the smallest-list heuristic must have a successful branch. -/
def Go (p : Table) (W Q B : Nat) :
    Nat → List Request → List Pay → Nat → Nat → Nat → Bool → Prop
  | 0,ts,_,w,q,_,opened => (opened=false → 0<q) ∧ p.drops≤q+w ∧ ts=[]
  | fuel+1,ts,used,w,q,b,opened =>
    (opened=false → 0<q) ∧ p.drops≤q+w ∧
    ∀ t ∈ ts, ∃ a, listed p W Q B a t ∧
        (∀ x ∈ used, a.separate x) ∧ a.moves≤b ∧ p.count (p.next a ts)≤b-a.moves ∧
        a.cost≤w ∧ (a.quiet → 0<q ∧ (1<q ∨ opened=true ∨ a.opens=true)) ∧
        Go p W Q B fuel (p.next a ts) (a::used) (w-a.cost) (q-a.quietCost) (b-a.moves)
          (opened || a.opens)

theorem complete {pos : Pos} {W Q B : Nat} (g : Geometry p pos)
    (v : ∀ a ∈ xs, Valid p a) (cov : Covers p xs ts)
    (fund : Funds p xs w q b opened) (sub : ts ⊆ p.jobs) (nd : ts.Nodup)
    (ok : xs.Pairwise Pay.separate) (old : ∀ a ∈ xs, ∀ x ∈ ys, a.separate x)
    (lists : Lists p W Q B xs) : ∀ n : Nat, xs.length ≤ n → Go p W Q B n ts ys w q b opened := by
  intro n
  induction n generalizing xs ts ys w q b opened with
  | zero =>
    intro bound
    rw [Go]
    refine ⟨(fund.check v).1,(fund.check v).2,?_⟩
    cases ts with
    | nil => rfl
    | cons t ts =>
      obtain ⟨a,mem,_⟩ := cov t List.mem_cons_self
      have pos := List.length_pos_of_mem mem
      omega
  | succ n ih =>
    intro bound
    rw [Go]
    refine ⟨(fund.check v).1,(fund.check v).2,?_⟩
    intro t ht
    obtain ⟨a,mem,hit⟩ := cov t ht
    have per := List.finite_perm_cons_erase mem
    obtain ⟨moves,white,quiet,tail⟩ := (fund.perm per).pay (fun x h => v x (per.symm.subset h))
    have support := remove (cov.perm per)
    have next : p.next a ts ⊆ p.jobs := fun _ h => sub (List.mem_filter.mp h).1
    have noDup : (p.next a ts).Nodup := nd.sublist List.filter_sublist
    have legal : ∀ x ∈ xs.erase a, Valid p x := fun x hx => v _ (List.mem_of_mem_erase hx)
    have bcost := charge g legal next noDup support
    obtain ⟨apart,disjoint⟩ := List.pairwise_cons.mp (per.pairwise ok symmetric)
    refine ⟨a,lists a mem t (sub ht) hit,old a mem,moves,Nat.le_trans bcost tail.black,
      white,quiet,ih legal support tail next noDup disjoint ?_ ?_ ?_⟩
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl|before
      · exact symmetric (apart x hx)
      · exact old x (List.mem_of_mem_erase hx) y before
    · exact fun x hx => lists x (List.mem_of_mem_erase hx)
    · rw [List.finite_length_erase_of_mem mem]; omega

#print axioms complete
end
end Chess.Post.Match
