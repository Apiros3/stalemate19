import Stalemate.Constructive.Lists
import Stalemate.Search.Reference.SearchTarget
import Stalemate.Search.Reference.SearchCorrect
import Stalemate.Search.Reference.SearchSetup
import Stalemate.Generation.Pawns.ThroughPlans
attribute [local simp high] List.finite_filter_eq_nil_iff
namespace Chess.Cpp
open Ledger Kind Groups Endpoint
abbrev GState := Generator.Cpp.State

def Agrees (tg : Targets) (q : Pos) (l : Labels) :=
  ∀ i ∈ origins, tg i = actual q l i

variable {q : Pos} {l : Labels} {tg : Targets} {s i : Sq} {z : Kind}

theorem Agrees.ends (eq : Agrees tg q l) : EndsAt tg q l := by
  intro i hi t h
  rw [eq i hi,actual] at h
  cases e : findWhite q l i with
  | none => simp [e] at h
  | some a => simp [e] at h; subst t; rfl

theorem Agrees.loc (eq : Agrees tg q l) (v : Valid 5 q.board l)
    (here : s ∈ squares) (own : q.board s=some (white,z)) :
    tg (l s).origin = some ⟨s,z⟩ := by
  rw [eq _ (in_origins v own),actual,findWhite_exact v here own]; rfl

theorem mine_iff : owns q white s=true ↔ Friendly q s := by
  unfold owns Friendly
  cases q.board s with
  | none => simp
  | some x => cases x; simp

theorem live_mem : s ∈ live q ↔ s ∈ squares ∧ Friendly q s := by
  rw [live,List.mem_filter,mem_bits,mine_iff]

def homeList (tg : Targets) :=
  bits.filter fun s => origins.any fun i => (tg i).any fun g => decide (s=g.square)

theorem Agrees.home (eq : Agrees tg q l) (v : Valid 5 q.board l) :
    homeList tg = live q := by
  unfold homeList live
  apply List.filter_congr
  intro t ht
  apply Bool.eq_iff_iff.mpr
  rw [mine_iff,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,h⟩
    cases e : tg i with
    | none => simp [e] at h
    | some u =>
      simp [e] at h
      subst t
      exact ⟨_,(findWhite_info (eq.ends _ hi _ e)).2.1⟩
  · rintro ⟨z,occ⟩
    exact ⟨_,in_origins v occ,by simp [eq.loc v ((mem_bits _).mp ht) occ]⟩

def names (tg : Targets) := origins.filter fun a => (tg a).isSome

theorem Agrees.total (eq : Agrees tg q l) (v : Valid 5 q.board l) :
    (live q).length + (origins.filter fun a => (tg a).isNone).length = 16 := by
  have nd : (live q).Nodup := List.Pairwise.filter _ (bits_perm.symm.nodup squares_once)
  have ne : (names tg).Nodup := List.Pairwise.filter _ origins_once
  have cover : ∀ x ∈ live q, (l x).origin ∈ names tg := by
    intro x hx
    obtain ⟨on,z,occ⟩ := live_mem.mp hx
    exact List.mem_filter.mpr ⟨in_origins v occ,by simp [eq.loc v on occ]⟩
  have inverse : ∀ a ∈ names tg, ∃ x ∈ live q, (l x).origin=a := by
    intro a ha
    obtain ⟨ha,yes⟩ := List.mem_filter.mp ha
    cases e : tg a with
    | none => simp [e] at yes
    | some t =>
      obtain ⟨mem,occ,id⟩ := findWhite_info (eq.ends _ ha _ e)
      exact ⟨_,live_mem.mpr ⟨mem,_,occ⟩,id⟩
  have lower : (names tg).length ≤ (live q).length :=
    inject_count (rel:=fun a x => (l x).origin=a)
      (ne.imp (fun h _ e f => h (e.symm.trans f))) inverse
  have upper : (live q).length ≤ (names tg).length := by
    apply inject_count (rel:=fun x a => (l x).origin=a) _ (fun x hx => ⟨_,cover x hx,rfl⟩)
    apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy diff a ha hb
    obtain ⟨_,_,u⟩ := live_mem.mp hx
    obtain ⟨_,_,w⟩ := live_mem.mp hy
    exact diff (v.distinct _ _ _ _ u w (ha.trans hb.symm))
  have partition (xs : List Sq) :
      (xs.filter (fun a => (tg a).isSome)).length +
        (xs.filter (fun a => (tg a).isNone)).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : tg x <;> simp [h] <;> omega
  have sum := partition origins
  rw [origins_length] at sum
  unfold names at lower upper
  omega

def MaskFor (xs : List Sq) (m : Generator.Cpp.Mask) :=
  xs.Nodup ∧ ∀ t, t ∈ xs ↔ t ∈ squares ∧ m t

theorem sub_member {a : List Sq} {b : List Sq} (sel : a ∈ Generator.Endpos.subsets b) :
    a ⊆ b := by
  induction b generalizing a with
  | nil => simp [Generator.Endpos.subsets] at sel; simp [sel]
  | cons x xs ih =>
    rw [Generator.Endpos.subsets] at sel
    rcases List.mem_append.mp sel with same|picked
    · exact fun _ ht => List.mem_cons_of_mem _ (ih same ht)
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp picked
      exact List.cons_subset_cons x (ih hw)

open Generator.Cpp in
theorem pin_friendly {st : GState} {sub : List Sq} {cs : Option Bool}
    (h : ThroughPlans q l cs st sub) (t : Sq) (g : requested st sub t) : Friendly q t := by
  have pawnHere (p : pawnOn st t) : Friendly q t :=
    ⟨_,(h.ready.pawnAt h.actual p).2⟩
  rcases g with (⟨i,a,_⟩|⟨z,i,a,_⟩)|mem|⟨p,_⟩
  · exact (h.ready.atIssued a).2.2
  · exact (h.ready.atIssued a).2.2
  · have take := h.reached.pick
    unfold Generator.Cpp.alternatives at take
    have yes := (List.mem_filter.mp (sub_member take mem)).2
    simp only [decide_eq_true_eq] at yes
    exact pawnHere yes.1.1
  · exact pawnHere p

open Generator.Cpp
variable {st : GState} {sub pins bl : List Sq} {cs : Option Bool}

theorem no_fallback (h : ThroughPlans q l cs st sub) (eq : Agrees tg q l)
    (pin : MaskFor [] (requested st sub)) (block : MaskFor [] (Generator.Cpp.block st sub))
    (k : Sq) : fallback tg k (live q)=[] := by
  have v := h.actual.ok.valid
  apply List.finite_filter_eq_nil_iff.mpr
  intro t mem yes
  obtain ⟨free,any⟩ := (Bool.and_eq_true ..).mp yes
  obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp any
  obtain ⟨rank,goal⟩ := (Bool.and_eq_true ..).mp hit
  have row : a.2=1 := beq_iff_eq.mp rank
  cases target : tg a with
  | none => simp [target] at goal
  | some u =>
    rw [target] at goal
    obtain ⟨x,z⟩ := u
    simp only [Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at goal
    have pos := findWhite_info (eq.ends _ ha _ target)
    obtain ⟨rfl,et⟩ := goal.1
    have issuedHere : issued st a x := by
      rw [issued,h.fields,←pos.2.2,Reconstruct.encoded v pos.1 pos.2.1]
      exact ⟨pos.2.2.symm ▸ ha,by simp [Reconstruct.encode]; omega,Keys.dest_encode _ _ pos.1⟩
    have pawnHere : pawnOn st x := by
      refine ⟨_,issuedHere,row,?_⟩
      rw [h.fields,←pos.2.2,Reconstruct.encoded v pos.1 pos.2.1]
      exact (code pos.1 (pos.2.2.symm ▸ row) pawn).1.mpr rfl
    have closed : ¬st.occ (ahead x) := by
      intro occ
      obtain ⟨n,f⟩ := h.ready.witness
      rw [f.occ] at occ
      have fr := n.view.partialOcc _ occ
      have owned : t ∈ live q := live_mem.mpr ⟨(mem_bits _).mp mem,by rw [et]; exact fr⟩
      simp [owned] at free
    by_cases picked : x ∈ sub
    · have bad := (pin.2 x).mpr ⟨pos.1,.inr (.inl picked)⟩; contradiction
    · have bad := (block.2 t).mpr ⟨(mem_bits _).mp mem,x,⟨pawnHere,closed⟩,picked,et⟩
      contradiction

theorem fits_setup (h : ThroughPlans q l cs st sub) (eq : Agrees tg q l)
    (pin : MaskFor pins (requested st sub)) (blocks : MaskFor bl (block st sub))
    (e : Int) (pot : Potential) :
    Fits (setup tg cs pins bl e pot) q l := by
  have v := h.actual.ok.valid
  have term := h.actual.mate
  have kingAt : tg (4,0) = some ⟨q.royal white,king⟩ := by
    have key := eq.loc v (term.bounds white) (term.royals white)
    rwa [royal_origin v term] at key
  have homeEq := eq.home v
  have blEq : (if bl.isEmpty && pins.isEmpty then
       fallback tg (q.royal white) (live q) else bl) = bl := by
    cases bl <;> cases pins
    · exact no_fallback h eq pin blocks _
    all_goals rfl
  have cfg : setup tg cs pins bl e pot =
      ⟨tg,live q,bl,fromMasks (q.royal white) (live q) bl pins,cs,e,pot⟩ := by
    unfold setup
    unfold homeList at homeEq
    simp only [homeEq,kingAt,Option.getD_some,blEq]
  rw [cfg]
  refine ⟨term.whiteTurn,term.mate,eq.ends,?_,?_,eq.total v,rfl,?_,blocks.1,?_,
      pins,rfl,pin.1,?_,?_⟩
  · intro t ht k own
    change tg _ ≠ none
    rw [eq.loc v ht own]; simp
  · change tg (4,0)≠none
    simp [kingAt]
  · intro t mem
    exact live_mem.mp mem
  · intro t mem
    exact (h.enemies _ ((blocks.2 t).mp mem).2).2.2
  · intro t mem
    obtain ⟨on,req⟩ := (pin.2 t).mp mem
    exact live_mem.mpr ⟨on,pin_friendly h t req⟩
  · intro t mem
    exact h.pins _ ((pin.2 t).mp mem).2

#print axioms fits_setup
end Chess.Cpp
