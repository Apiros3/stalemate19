import Stalemate.Generation.Pawns.PawnCalls
namespace Chess.Generator.Pawnset
open Kind Ledger PawnPath Keys Reconstruct Endpoint

def project (q : Pos) (l : Labels) := pawns.map (fun a => compress (field q l a))
def taken (slots : List Int) := (slots.filter fun c => decide (0≤c)).map dest

/-- Each shard calls kings with a pawn assignment. The search takes the
    three castling modes and every king square that is free and affordable. -/
def kings (sh : Bool × Nat) : List (List Int × Option Bool × Sq) :=
  (calls sh.1 pawns {rem:=sh.2}).flatMap fun slots =>
    modes.flatMap fun cs =>
      (squares.filter fun k => decide
        (k ∉ taken slots ∧ sh.2 + trip officerDistance cs k (4,0) king ≤ 9)).map
          (fun k => (slots,cs,k))

theorem plus (f : Sq → Int) (c : Sq → Int → Nat) :
    account f c = account f c pawns + account f c officers := by
  have add (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  rw [account,order,List.map_append,add]
  rfl

theorem pawn_only (f : Sq → Int) (c : Sq → Int → Nat) (none : ∀ x y, c (x,0) y = 0) :
    account f c = account f c pawns := by
  have zero : account f c officers = 0 := by
    rw [account,officers,List.map_map]
    change (files.map (fun x => c (x,0) (f (x,0)))).sum = 0
    simp only [none]
    decide
  rw [plus,zero,Nat.add_zero]

theorem partitions (f : Sq → Int) : account f pawnPart = account f pawnPart pawns :=
  pawn_only _ _ (by intro x y; simp [pawnPart])

theorem payments (q : Pos) (l : Labels) (allowF : Bool) :
    account (field q l) (price allowF) pawns = drops allowF (signature q l) := by
  rw [←price_eq]
  exact (pawn_only _ _ (by intro x y; simp [price,dropAt])).symm

variable {p q : Pos} {l : Labels} {ms : List Move} {mode : Option Bool}

theorem no_overlap (g : Valid 5 q.board l) (h : Terminal q) :
    q.royal white ∉ taken (project q l) := by
  intro mem
  obtain ⟨c,hc,king⟩ := List.mem_map.mp mem
  obtain ⟨inProj,live⟩ := List.mem_filter.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp inProj
  have active := of_decide_eq_true live
  by_cases big : 64 ≤ field q l a
  · simp [compress,big] at active
  rw [compress,if_neg big] at active king
  have origin : a ∈ origins := List.mem_append_right _ ha
  have placed := located (q:=q) (l:=l) (a:=a)
    (active_iff.mpr ⟨origin,by rw [reading q l origin]; exact active⟩)
  have id := placed.2.1
  rw [endpoint,reading q l origin,king,royal_origin g h] at id
  obtain ⟨x,_,e⟩ := List.mem_map.mp ha
  rw [←id] at e
  simp at e

theorem king_budget (g : Valid 5 q.board l) (h : Terminal q)
    (m : account (field q l) (effort mode) ≤ 9) :
    account (field q l) pawnPart + trip officerDistance mode (q.royal white) (4,0) king ≤ 9 := by
  have cost := fare_at (cs:=mode) g (h.bounds white) (h.royals white)
  rw [royal_origin g h] at cost
  have placed := (endpoint_origin g (h.bounds white) (h.royals white)).1
  rw [royal_origin g h,active_iff] at placed
  have live := placed.2
  rw [reading q l placed.1] at live
  have eq : effort mode (4,0) (field q l (4,0)) =
      trip officerDistance mode (q.royal white) (4,0) king := by
    rw [effort,if_pos live,←cost,fare,endpoint,reading q l placed.1]
  have part : account (field q l) pawnPart pawns ≤ account (field q l) (effort mode) pawns := by
    unfold account; generalize pawns = ids
    induction ids with
    | nil => exact Nat.le_refl _
    | cons a ids ih => exact Nat.add_le_add (pawn_le mode a _) ih
  have item : effort mode (4,0) (field q l (4,0)) ≤ account (field q l) (effort mode) officers := by
    suffices aux : ∀ ids, (4,0) ∈ ids → effort mode (4,0) (field q l (4,0)) ≤
        account (field q l) (effort mode) ids from aux _ (by decide)
    intro ids; induction ids with
    | nil => simp
    | cons a ids ih =>
      intro live
      simp only [account,List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp live with rfl|here
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih here) (Nat.le_add_left _ _)
  rw [partitions,←eq]
  rw [plus] at m
  exact Nat.le_trans (Nat.add_le_add part item) m

/-- From any real normalized stalemate obtain an actual pawnset shard,
    its compressed survivor assignment, one compatible castling mode,
    and the chosen square in the initial loop of kings. -/
theorem complete (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ 18) (run : play p ms=some q)
    (turn : q.turn=white) (st : stale q=true) :
    ∃ sh ∈ batches, ∃ cs, Shared cs q l ∧
      (project q l,cs,q.royal white) ∈ kings sh := by
  have h := terminal first run turn st
  have caps := normalized tr first len turn (by decide)
  have g := caps.valid
  obtain ⟨_,cs,shared⟩ := tr.from_start first
  have upper := caps.limit .labor
  have gone := caps.limit .losses
  simp only [initial,budget,saving] at upper gone
  have spent := spend_le g shared
  have counts := loss_eq q l
  have kills := loss_exact g
  unfold lossTarget at kills
  have travelCap : account (field q l) (effort cs) ≤ 9 := by rw [effort_eq]; omega
  have lossCap : account (field q l) (fun _ => loss) pawns ≤ 9 := by rw [plus] at counts; omega
  have final := priced tr first g h (by omega)
  have priceCap : drops true (signature q l) ≤ 9 := by unfold finalCost at final; omega
  let part := account (field q l) pawnPart
  have pc : part ≤ 9 := Nat.le_trans (part_le _ cs) travelCap
  have choose : ∃ allowF, (allowF,part) ∈ batches ∧
      drops allowF (signature q l) ≤ 9 ∧
      (allowF=true → drops false (signature q l)≠drops allowF (signature q l)) := by
    by_cases eq : drops false (signature q l)=drops true (signature q l)
    · exact ⟨false,List.mem_append_left _ (List.mem_map.mpr ⟨part,List.mem_range.mpr (by omega),rfl⟩),
       by rw [eq]; exact priceCap,by simp⟩
    · have positive : part≠0 := by
        intro zero
        exact eq ((zero_part g zero false).trans (zero_part g zero true).symm)
      exact ⟨true,List.mem_append_right _ (List.mem_map.mpr
        ⟨part-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel (by omega : 1 ≤ part)]⟩),
        priceCap,fun _ => eq⟩
  obtain ⟨allowF,shardMem,priceOk,ne⟩ := choose
  have unique : (sitting (field q l) pawns).Nodup := by
    have nd := sitting_once q l
    rw [sitting,order,List.filter_append,List.map_append] at nd
    exact (List.pairwise_append.mp nd).1
  have input : project q l ∈ calls allowF pawns {rem:=part} := by
    exact carries g (fun _ h => h) (partitions _).symm pc (by simp)
      (by simp [payments]; omega) (by simp [lossCap]) (by simp [payments]; intro eq; have := ne eq; omega)
      unique (by simp)
  have option : cs ∈ modes := by rcases cs with _|(_|_) <;> decide
  exact ⟨_,shardMem,cs,shared,List.mem_flatMap.mpr ⟨_,input,List.mem_flatMap.mpr
    ⟨_,option,List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨h.bounds white,decide_eq_true ⟨no_overlap g h,king_budget g h travelCap⟩⟩,rfl⟩⟩⟩⟩

#check complete
#print axioms complete
end Chess.Generator.Pawnset
