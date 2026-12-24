import Stalemate.Generation.Placement.PlacementStage
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

abbrev rootNode (q : Pos) (l : Labels) (cs : Option Bool) :=
  seedNode q l cs officerDistance 9

abbrev Prepared (q : Pos) (l : Labels) (cs : Option Bool) (n : Node q) :=
  Staged q l cs (rootNode q l cs) n

def isPawn (q : Pos) (t : Sq) := t ∈ squares ∧ q.board t=some (white,pawn)
def restingMan (q : Pos) (l : Labels) (cs : Option Bool) (t : Sq) (z : Kind) :=
  (seed q l cs).occ t ∧ (l t).origin.2=0 ∧ z≠king ∧ q.board t=some (white,z)
def rest (q : Pos) (l : Labels) (cs : Option Bool) (t : Sq) :=
  t=q.royal white ∨ ∃ z, restingMan q l cs t z
def before (q : Pos) (l : Labels) (cs : Option Bool) (t : Sq) :=
  rest q l cs t ∨ isPawn q t
def promotion (q : Pos) (l : Labels) (t : Sq) (z : Kind) :=
  t ∈ squares ∧ q.board t=some (white,z) ∧ (l t).origin.2=1 ∧ z≠pawn

instance decIsPawn (q : Pos) : DecidablePred (isPawn q) := fun _ => by unfold isPawn; infer_instance
instance decRestingMan (q : Pos) (l : Labels) (cs : Option Bool) (s : Sq) (z : Kind) :
    Decidable (restingMan q l cs s z) := by unfold restingMan; infer_instance
instance decRest (q : Pos) (l : Labels) (cs : Option Bool) :
    DecidablePred (rest q l cs) := fun _ => by unfold rest; infer_instance
instance decBefore (q : Pos) (l : Labels) (cs : Option Bool) :
    DecidablePred (before q l cs) := fun _ => by unfold before; infer_instance
instance decPromotion (q : Pos) (l : Labels) (s : Sq) (z : Kind) :
    Decidable (promotion q l s z) := by unfold promotion; infer_instance


variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {i t : Sq} {z : Kind}

theorem Real.notKing (v : Real q l cs allDrops) (p : promotion q l t z) : z≠king := by
  intro e; have here := p.2.1; rw [e] at here
  have row := p.2.2.1
  rw [king_identity v.ok.valid here] at row
  contradiction

theorem Real.unique (v : Real q l cs allDrops) {u : Sq} {x : Kind}
    (a : promotion q l t z) (b : promotion q l u x) : t=u := by
  have lab := v.ok.limit .labor
  simp only [initial,budget,saving] at lab
  exact promotion_unique v.ok.valid lab a.1 b.1 a.2.1 b.2.1 a.2.2.1 b.2.2.1 a.2.2.2 b.2.2.2

theorem Real.free (v : Real q l cs allDrops) (p : promotion q l t z) :
    ¬before q l cs t := by
  obtain ⟨_,here,row,np⟩ := p
  rintro ((atK|⟨_,_,base,_⟩)|⟨_,here'⟩)
  · have eq := (royal_exclusive v.ok.valid v.mate here).mpr atK
    rw [eq] at row; contradiction
  · omega
  · rw [here] at here'; exact np (Prod.mk.inj (Option.some.inj here')).2

theorem stageOfficers (b : Prepared q l cs n) :
    ∀ a ∈ n.active, a.2=0 := by
  rw [b.act]
  exact fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2

theorem stageOcc (b : Prepared q l cs n) (v : Real q l cs allDrops) (t : Sq) :
    n.view.occ t ↔ before q l cs t ∨ ∃ z, promotion q l t z := by
  have found : ∀ z, t ∈ squares → q.board t=some (white,z) → (l t).origin.2=1 → n.view.occ t := by
    intro z ht here row
    have known : (seed q l cs).occ t ∨ ¬(seed q l cs).occ t := by
      simp only [seed,ht,here,true_and,Option.some.injEq,Prod.mk.injEq,exists_eq_left',resting]
      exact Decidable.em _
    rcases b.decided t known with occ | free
    · exact occ
    exfalso
    have base := stageOfficers b _ ((b.faith.waiting t ht ⟨z,here⟩).mpr free)
    omega
  constructor
  · intro occ
    obtain ⟨z,here⟩ := n.view.partialOcc _ occ
    have old := b.changed t occ
    have ht : t ∈ squares := by rcases old with a|a <;> exact a.1
    by_cases plain : z=pawn
    · exact .inl (.inr ⟨ht,plain ▸ here⟩)
    rcases (white_base (v.ok.valid.path _ _ here)).2 with base|row
    · left; left
      by_cases king : z=Kind.king
      · rw [king] at here
        exact .inl ((royal_exclusive v.ok.valid v.mate here).mp (king_identity v.ok.valid here))
      · exact .inr ⟨z,old.resolve_right (fun a => by have := a.2; omega),base,king,here⟩
    · exact .inr ⟨z,ht,here,row,plain⟩
  · rintro (((eq|⟨z,old,_,_,here⟩)|⟨ht,here⟩)|⟨z,ht,here,row,_⟩)
    · subst t
      rcases b.decided _ (.inl (seed_king v.mate)) with occ | free
      · exact occ
      exfalso
      have hi := (b.faith.waiting _ (v.mate.bounds white) ⟨_,v.mate.royals white⟩).mpr free
      exact (b.faith.ids _ hi).2.2 (royal_origin v.ok.valid v.mate)
    · rcases b.decided t (.inl old) with occ | free
      · exact occ
      exfalso
      have hi := (b.faith.waiting _ old.1 ⟨_,here⟩).mpr free
      rw [b.act] at hi
      exact (seed_active_mem.mp (List.mem_filter.mp hi).1).2
        (placed_mem.mpr ⟨t,old.1,old,rfl⟩)
    · exact found _ ht here (journey_pawn_travel (v.ok.valid.path _ _ here)).2.1
    · exact found _ ht here row

theorem feeAtSeed (v : Real q l cs allDrops) (fee : Fee)
    (zero : ∀ i ∈ pawns, fee i (encode i i pawn) = 0) :
    due q l (rootNode q l cs) fee = account (field q l) fee pawns := by
  let live := fun a => decide (a ∉ placedOrigins (seed q l cs) l)
  have mask : pawnsDue (rootNode q l cs).active = pawns.filter live := by
    change ((officers ++ pawns).filter live).filter (fun i => decide (i.2=1)) = _
    have eq : (officers ++ pawns).filter (fun i => decide (i.2=1)) = pawns := by decide +kernel
    conv => rhs; rw [←eq]
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr; intro _ _; exact Bool.and_comm .. 
  have no (i : Sq) (hi : i ∈ pawns) (gone : live i≠true) : fee i (field q l i) = 0 := by
    have placed : i ∈ placedOrigins (seed q l cs) l := by simpa [live] using gone
    have row : i.2=1 := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl
    obtain ⟨t,ht,⟨_,z,here,restingAt⟩,rfl⟩ := placed_mem.mp placed
    rw [encoded v.ok.valid ht here]
    rcases restingAt with king|⟨base,_⟩|⟨_,rfl,same⟩
    · have eq := (royal_exclusive v.ok.valid v.mate here).mpr king
      rw [eq] at row; contradiction
    · omega
    · exact (congrArg (fun x => fee (l t).origin (encode (l t).origin x pawn)) same).trans
        (zero _ hi)
  rw [due,mask]
  suffices gen : ∀ ids : List Sq, ids ⊆ pawns →
      account (field q l) fee (ids.filter live) = account (field q l) fee ids from gen _ (fun _ h => h)
  intro ids
  induction ids with
  | nil => intro; rfl
  | cons a ids ih =>
    intro sub
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    simp only [account,List.filter_cons,List.map_cons,List.sum_cons] at tail ⊢
    split
    · simp [tail]
    · next skip => rw [no _ (sub (by simp)) skip,Nat.zero_add]; exact tail

theorem chargesAtRoot (b : Prepared q l cs n) (v : Real q l cs allDrops) :
    n.lost = account (field q l) missingPay pawns ∧
    n.offers = account (field q l) dd pawns ∧
    n.spare + account (field q l) pawnTime pawns =
      9 - trip officerDistance cs (q.royal white) (4,0) king := by
  have m := feeAtSeed v missingPay (by intro i _; simp [missingPay,loss,encode]; omega)
  have zero (i : Sq) (hi : i ∈ pawns) : dd i (encode i i pawn)=0 ∧ pawnTime i (encode i i pawn)=0 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have file := List.mem_range.mp hx
    have on : (x,1) ∈ squares := (mem_squares _).mpr ⟨file,by simp⟩
    have low := (code (i:=(x,1)) on rfl pawn).1.mpr rfl
    have nonneg : 0 ≤ encode (x,1) (x,1) pawn := Int.ofNat_nonneg _
    simp [dd,pawnTime,lowerPromo,pawnPart,Keys.dest_encode _ _ on,nonneg,low,
      show ¬64 ≤ encode (x,1) (x,1) pawn by omega,minOffers,minMoves,dx]
  have d := feeAtSeed v dd (fun i h => (zero i h).1)
  have w := feeAtSeed v pawnTime (fun i h => (zero i h).2)
  rw [←m,←d,←w]
  exact ⟨by simpa [rootNode,seedNode] using b.lost,
    by simpa [rootNode,seedNode] using b.gifts,b.time⟩

#print axioms stageOcc
#print axioms chargesAtRoot
end
end Chess.Generator.Cpp
