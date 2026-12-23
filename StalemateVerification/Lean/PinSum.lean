import PinPrices
namespace Chess.Generator.Cpp
open Ledger Endpoint Kind Reconstruct
noncomputable section
open scoped Classical

variable {q : Pos} {l : Labels} {cs : Option Bool} {s : State}
    {a t u : Sq} {sub : List Sq}

private theorem inSubset {xs : List Sq} (inc : sub ∈ Endpos.subsets xs) : sub ⊆ xs := by
  induction xs generalizing sub with
  | nil =>
    have empty : sub=[] := by simpa [Endpos.subsets] using inc
    simp [empty]
  | cons x xs ih =>
    rw [Endpos.subsets] at inc
    intro u hu
    rcases List.mem_append.mp inc with old|new
    · exact List.mem_cons_of_mem _ (ih old hu)
    · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp new
      rcases List.mem_cons.mp hu with rfl|mem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hy mem)

theorem ThroughPlans.asked (h : ThroughPlans q l cs s sub) (r : requested s sub t) :
    t ∈ squares ∧ Friendly q t := by
  rcases r with (⟨i,live,_⟩|⟨_,i,live,_⟩)|mem|⟨p,_⟩
  · obtain ⟨on,_,atT⟩ := h.ready.atIssued live
    exact ⟨on,atT⟩
  · obtain ⟨on,_,atT⟩ := h.ready.atIssued live
    exact ⟨on,atT⟩
  · have opt := List.mem_filter.mp (inSubset h.reached.pick mem)
    have a : choice s (q.royal Chess.white) t := of_decide_eq_true opt.2
    exact ⟨opt.1,_,(h.ready.pawnAt h.actual a.1.1).2⟩
  · obtain ⟨on,here⟩ := h.ready.pawnAt h.actual p
    exact ⟨on,_,here⟩

theorem ThroughPlans.single (h : ThroughPlans q l cs s sub) (r : requested s sub t)
    (a₁ : AbsolutePin q t a) (a₂ : AbsolutePin q u a) : t=u := by
  by_cases d : t=u
  · exact d
  obtain ⟨ht,_,here⟩ := h.asked r
  rw [a₂.2.2.2 t ht a₁.2.2.1 d] at here
  contradiction

private theorem byItem {xs : List Sq} {f g : Sq → Int}
    (le : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    exact Int.add_le_add (le a (by simp)) (ih (fun u hu => le u (by simp [hu])))

theorem ThroughPlans.funded (h : ThroughPlans q l cs s sub) (full : Bool) :
    bill full (q.royal Chess.white) (block s sub) (requested s sub) ≤ total (defender q full) := by
  let need := requested s sub
  let caps := block s sub
  let k := q.royal Chess.white
  let jobs := squares.filter fun t => decide (need t)
  let pick := fun t => if pin : need t then Classical.choose (h.pins t pin) else (0,0)
  let spare := fun a => defender q full a - blockBill full caps a
  have marked (t : Sq) (ht : t ∈ jobs) : need t :=
    of_decide_eq_true (List.mem_filter.mp ht).2
  have actual (t : Sq) (ht : t ∈ jobs) : AbsolutePin q t (pick t) := by
    rw [show pick t = _ from dif_pos (marked t ht)]
    exact Classical.choose_spec (h.pins t (marked t ht))
  have nd : (jobs.map pick).Nodup := by
    apply List.pairwise_map.mpr
    have on : jobs.Nodup := List.Pairwise.filter _ squares_once
    apply List.Pairwise.imp_of_mem _ on
    intro t u ht hu ne tie
    exact ne (h.single (marked t ht) (actual t ht) (by rw [tie]; exact actual u hu))
  have subPay : ((jobs.map pick).map spare).sum ≤ total spare := by
    apply subset_cost nd _ (fun _ _ => Int.le_refl _)
    · intro a
      have := block_rate h.enemies full a; unfold spare caps; omega
    · intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      exact (actual t ht).1
  rw [List.map_map] at subPay
  have allocated : pinDemand full k caps need ≤ total spare :=
    Int.le_trans (byItem (fun t ht => pin_rate h.actual.mate h.enemies full (actual t ht))) subPay
  have price : total spare = total (defender q full) - total (blockBill full caps) :=
    (sub_total _ _).symm
  have eq : total (blockBill full caps) =
      cap caps + (if full then surcharge caps else 0) := by
    cases full
    · simp [blockBill,cap,count]; congr 1; funext u; simp [blockBill]
    · unfold cap surcharge count
      simp only [if_true,add_total,blockBill]; rfl
  change cap caps + (if full then surcharge caps else 0) + pinDemand full k caps need ≤ _
  omega
private theorem inside_screen {s a k v : Sq} (seg : between a k s = true)
    (line : between s k v = true) : between a k v = true ∧ v ≠ s := by
  have ne : v ≠ s := by
    intro eq
    subst v
    simp only [between,mid,decide_eq_true_eq] at line
    omega
  refine ⟨?_,ne⟩
  simp only [between,mid,decide_eq_true_eq] at seg line ⊢
  rcases seg with g|g|g|g
  · left; rcases line with h|h|h|h <;> omega
  · right; left; rcases line with h|h|h|h <;> omega
  · right; right; left; rcases line with h|h|h|h <;> omega
  · right; right; right; rcases line with h|h|h|h <;> omega

def Hidden (k : Sq) (need : Mask) (u : Sq) := ∃ t, need t ∧ between t k u=true

theorem ThroughPlans.clear (h : ThroughPlans q l cs s sub) :
    ∀ u, Hidden (q.royal Chess.white) (requested s sub) u → ¬block s sub u := by
  rintro u ⟨t,req,gap⟩ present
  obtain ⟨x,pin⟩ := h.pins _ req
  obtain ⟨on,_,_,atU⟩ := h.enemies _ present
  rw [←h.actual.mate.whiteTurn] at gap
  obtain ⟨line,ne⟩ := inside_screen pin.2.2.1 gap
  rw [pin.2.2.2 _ on line ne] at atU
  contradiction

#print axioms ThroughPlans.funded
#print axioms ThroughPlans.clear
end
end Chess.Generator.Cpp
