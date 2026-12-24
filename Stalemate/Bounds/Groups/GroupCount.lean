import Stalemate.Constructive.Lists
import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Groups.Groups
namespace Chess.Groups
open Kind

/-- Each event records the king's own destination for a castle and
    the landing square, rather than the victim square, for en passant. -/
structure Arrival where
  dst : Sq
  hit : Option Sq
  deriving DecidableEq, Repr

def disjoint (g h : Group) : Prop := ∀ s ∈ g.opt, s ∉ h.opt

def covers (arrivals : List Arrival) (gs : List Group) : Prop :=
  ∀ g ∈ gs, ∃ b ∈ arrivals, b.dst ∈ g.opt

theorem inject_count {α β : Type} [DecidableEq β] {xs : List α} {ys : List β}
    {rel : α → β → Prop}
    (apart : xs.Pairwise fun a b => ∀ y, rel a y → ¬rel b y)
    (cover : ∀ x ∈ xs, ∃ y ∈ ys, rel x y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,pairs⟩ := List.pairwise_cons.mp apart
    obtain ⟨y,mem,ok⟩ := cover x List.mem_cons_self
    have bound := ih (ys:=ys.erase y) pairs (by
      intro a ha
      obtain ⟨b,hb,here⟩ := cover a (List.mem_cons_of_mem _ ha)
      have ne : b ≠ y := by intro eq; subst b; exact fresh _ ha y ok here
      exact ⟨b,(List.finite_mem_erase_of_ne ne).mpr hb,here⟩)
    rw [List.finite_length_erase_of_mem mem] at bound
    have positive : 0 < ys.length := List.length_pos_of_mem mem
    simp only [List.length_cons]; arith

variable {arrivals : List Arrival} {gs : List Group} {p : Pos} {sites : List Sq}
  {a sp captures : Nat} {canReach : Sq → Bool}

theorem group_count (apart : gs.Pairwise disjoint) (cover : covers arrivals gs) :
    gs.length ≤ arrivals.length := by
  exact inject_count (rel:=fun g b => b.dst ∈ g.opt)
    (List.Pairwise.imp (fun h (b : Arrival) => h b.dst) apart) cover

theorem forced (apart : gs.Pairwise disjoint) (cover : covers arrivals gs)
    (tight : arrivals.length ≤ gs.length) :
    ∀ b ∈ arrivals, b.dst ∈ gs.flatMap Group.opt := by
  let keep := fun b : Arrival => (gs.flatMap Group.opt).contains b.dst
  have h : covers (arrivals.filter keep) gs := by
    intro g hg
    obtain ⟨b,hb,e⟩ := cover g hg
    exact ⟨b,List.mem_filter.mpr ⟨hb,List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨g,hg,e⟩)⟩,e⟩
  have same := (List.filter_sublist (p:=keep)).eq_of_length_le (Nat.le_trans tight (group_count apart h))
  exact fun b hb => List.contains_iff_mem.mp (List.filter_eq_self.mp same _ hb)

theorem singleton_apart (nd : sites.Nodup) :
    (sites.map single).Pairwise disjoint := by
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ nd
  intro x y ne s mem here
  simp [single] at mem here
  exact ne (mem.symm.trans here)

theorem singleton_cover (h : ∀ s ∈ sites, ∃ b ∈ arrivals, b.dst=s) :
    covers arrivals (sites.map single) := by
  intro g hg
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨b,hb,eq⟩ := h _ hs
  exact ⟨b,hb,by simp [single,eq]⟩

def quiet (bs : List Arrival) := bs.filter fun b => b.hit.isNone
def hits (bs : List Arrival) := bs.filter fun b => b.hit.isSome
def charged (vs : List Sq) (bs : List Arrival) :=
  bs.filter fun b => !(vs.contains b.dst)
def costly (vs : List Sq) (bs : List Arrival) := charged vs (hits bs)

theorem split_sizes (bs : List Arrival) :
    (quiet bs).length + (hits bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold quiet hits at *
    cases e : b.hit <;> simp [e,List.filter_cons] <;> arith

theorem charged_size (vs : List Sq) (bs : List Arrival) :
    (charged vs bs).length ≤ (quiet bs).length + (costly vs bs).length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    unfold costly charged quiet hits at *
    cases e : b.hit <;> cases c : vs.contains b.dst <;>
      simp only [List.filter_cons,e,c,Option.isNone_none,Option.isSome_none,Option.isSome_some,Option.isNone_some,Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false,List.length_cons] <;> arith

theorem extra_cover {vs : List Sq} (cover : covers arrivals gs) :
    covers (charged vs arrivals) (uncovered vs gs) := by
  intro g hg
  obtain ⟨mem,no⟩ := List.mem_filter.mp hg
  obtain ⟨b,hb,hit⟩ := cover _ mem
  have none := List.any_eq_false.mp (show g.opt.any vs.contains=false by simpa only [Bool.not_eq_true'] using no) _ hit
  exact ⟨b,List.mem_filter.mpr ⟨hb,by simpa only [Bool.not_eq_true',← Bool.not_eq_true] using none⟩,hit⟩

theorem needs_subset {free : Nat} {s : Sq}
    (h : s ∈ needs canReach free sites) : s ∈ sites ∧ canReach s=false := by
  unfold needs at h
  split at h
  · exact ⟨(List.mem_filter.mp h).1,by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp h).2⟩
  · contradiction

theorem needs_apart (free : Nat) (can : Sq → Bool) (nd : sites.Nodup) :
    (needs can free sites).Nodup := by
  unfold needs
  split
  · exact nd.filter _
  · simp

def reaches (can : Sq → Bool) (bs : List Arrival) :=
  ∀ b ∈ bs, b.hit.isSome=true → can b.dst=true

theorem absent_cover {free : Nat}
    (cover : ∀ s ∈ sites, ∃ b ∈ arrivals, b.dst=s)
    (safe : reaches canReach arrivals) :
    ∀ s ∈ needs canReach free sites, ∃ b ∈ quiet arrivals, b.dst=s := by
  intro s h
  obtain ⟨here,no⟩ := needs_subset h
  obtain ⟨b,hb,rfl⟩ := cover s here
  have miss : b.hit.isNone=true := by
    cases e : b.hit with
    | none => rfl
    | some z =>
      have y := safe _ hb (by rw [e]; rfl)
      rw [no] at y
      contradiction
  exact ⟨b,List.mem_filter.mpr ⟨hb,miss⟩,rfl⟩

/-- The accounting hypotheses independent of the encoding of moves. -/
structure Accounting (p : Pos) (block : List Sq) (gs : List Group)
    (vs : List Sq) (can : Sq → Bool) (a captures sp : Nat) (bs : List Arrival) : Prop where
  blocks : block.Nodup
  apart : gs.Pairwise disjoint
  fill : ∀ s ∈ required p block, ∃ b ∈ bs, b.dst=s
  groups : covers bs (unmet p gs)
  moves : bs.length ≤ a
  taken : (hits bs).length = captures
  budget : (costly vs bs).length ≤ sp
  reach : reaches can bs


variable {block live : List Sq} {pending : Option Bool}
  {b : Arrival}

theorem Accounting.basic {vs : List Sq}
    (acc : Accounting p block gs vs canReach a captures sp arrivals) :
    captures ≤ a ∧ (quiet arrivals).length ≤ a-captures ∧
      (charged vs arrivals).length ≤ sp+(a-captures) := by
  have l := acc.moves
  have h := split_sizes arrivals
  rw [acc.taken] at h
  have u := charged_size vs arrivals
  have bound := acc.budget
  arith

theorem Accounting.pass (acc : Accounting p block gs (victimMask p live pending)
    canReach a captures sp arrivals) :
    (tests p live pending canReach block gs a captures sp).pass a captures sp=true := by
  obtain ⟨cap,q,c⟩ := acc.basic
  have nd : (required p block).Nodup := acc.blocks.filter _
  have pair : (unmet p gs).Pairwise disjoint := acc.apart.filter _
  have fill := group_count (singleton_apart nd) (singleton_cover acc.fill)
  have needed := group_count (singleton_apart (needs_apart (a-captures) canReach nd))
    (singleton_cover (absent_cover acc.fill acc.reach))
  rw [List.length_map] at fill needed
  have g := group_count pair acc.groups
  have e := group_count (pair.filter _) (extra_cover (vs:=victimMask p live pending) acc.groups)
  apply decide_eq_true
  exact ⟨cap,Nat.le_trans fill acc.moves,Nat.le_trans g acc.moves,Nat.le_trans e c,Nat.le_trans needed q⟩

theorem Accounting.dst (acc : Accounting p block gs (victimMask p live pending)
    canReach a captures sp arrivals)
    (mem : b ∈ arrivals)
    (taken : b.hit.isSome=true → owns p white b.dst=true ∨ p.ep=some b.dst) :
    (tests p live pending canReach block gs a captures sp).dst p a sp b.dst=true := by
  obtain ⟨_,q,c⟩ := acc.basic
  have nd : (required p block).Nodup := acc.blocks.filter _
  have pair : (unmet p gs).Pairwise disjoint := acc.apart.filter _
  simp only [Tests.dst,tests,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.contains_iff_mem]
  right
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases he : a-captures = (needs canReach (a-captures) (required p block)).length
    · cases h : b.hit with
      | none =>
        have here := forced (singleton_apart (needs_apart (a-captures) canReach nd))
          (singleton_cover (absent_cover acc.fill acc.reach))
          (by rw [List.length_map,←he]; exact q)
          b (List.mem_filter.mpr ⟨mem,by rw [h]; rfl⟩)
        obtain ⟨g,hg,hit⟩ := List.mem_flatMap.mp here
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
        have eq : b.dst=s := List.mem_singleton.mp hit
        exact .inl (.inr (eq.symm ▸ hs))
      | some _ =>
        rcases taken (by rw [h]; rfl) with e|e
        · exact .inl (.inl (.inr e))
        · exact .inr e
    · exact .inl (.inl (.inl he))
  · by_cases h : (unmet p gs).length=a
    · exact .inr (forced pair acc.groups (by rw [h]; exact acc.moves) b mem)
    · exact .inl h
  · let vs := victimMask p live pending
    by_cases v : b.dst ∈ vs
    · exact .inr v
    · by_cases h : (uncovered vs (unmet p gs)).length = sp+(a-captures)
      · have inCharge : b ∈ charged vs arrivals := List.mem_filter.mpr ⟨mem,by simpa using v⟩
        have here := forced (pair.filter _) (extra_cover (vs:=vs) acc.groups)
          (Nat.le_trans c (Nat.le_of_eq h.symm)) b inCharge
        obtain ⟨g,hg,hit⟩ := List.mem_flatMap.mp here
        exact .inl (.inr (List.mem_flatMap.mpr ⟨g,(List.mem_filter.mp hg).1,hit⟩))
      · exact .inl (.inl h)

#print axioms Accounting.pass
#print axioms Accounting.dst
end Chess.Groups
