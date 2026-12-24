import Stalemate.Generation.Signatures

/-! White survivor identities and the travel budget obtained directly
    from the first sixteen integers of a normalized case record. -/
namespace Chess.Keys
open Kind Ledger Endpoint Reconstruct

def get (key : List Int) (a : Sq) : Int := key[a.2*8+a.1]?.getD (-1)
def dest (x : Int) := xy (x.toNat%64)
def active (key : List Int) : List Sq := origins.filter fun a => decide (0 ≤ get key a)
def endpoint (key : List Int) (a : Sq) := dest (get key a)
def survivors (key : List Int) := (active key).map (endpoint key)
def piece (a : Sq) (x : Int) : Kind :=
  if a.2=0 then baseKind a.1 else if x<64 then pawn
  else if x<128 then rook else if x<192 then knight else bishop
def fare (key : List Int) (cs : Option Bool) (a : Sq) :=
  trip officerDistance cs (endpoint key a) a (piece a (get key a))
def spend (key : List Int) (cs : Option Bool) : Nat :=
  ((active key).map (fare key cs)).sum

variable {a s : Sq} {z : Kind} {q : Pos} {l : Labels} {cs : Option Bool}

theorem at_origin (ha : a ∈ origins) : origins[a.2*8+a.1]? = some a := by
  have all : (origins.all fun x => decide (origins[x.2*8+x.1]? = some x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all a ha)

theorem reading (q : Pos) (l : Labels) (ha : a ∈ origins) :
    get (signature q l) a = field q l a := by
  simp only [get,signature,List.getElem?_map,at_origin ha]; rfl

theorem position (g : Valid 5 q.board l) (hs : s ∈ squares) (own : q.board s=some (white,z)) :
    get (signature q l) (l s).origin = encode (l s).origin s z := by
  rw [reading q l (in_origins g own),encoded g hs own]

theorem dest_encode (a : Sq) (z : Kind) (hs : s ∈ squares) :
    dest (encode a s z) = s := by
  obtain ⟨x,y⟩ := (mem_squares _).mp hs
  simp only [dest,encode,Int.toNat_ofNat,xy]
  apply Prod.ext <;> simp only <;> split <;> repeat first | omega | split

theorem survivor (ha : a ∈ origins) (live : 0 ≤ get (signature q l) a) :
    ∃ t ∈ squares, ∃ k, q.board t = some (white,k) ∧ (l t).origin=a ∧ dest (get (signature q l) a) = t := by
  rw [reading q l ha] at live ⊢
  unfold field at live ⊢
  split at live
  · exfalso; omega
  · next t e =>
    have here := List.find?_some e
    obtain ⟨same,colour⟩ := of_decide_eq_true here
    have ht := List.mem_of_find?_eq_some e
    cases o : q.board t with
    | none => simp [o] at colour
    | some u =>
      obtain ⟨c,k⟩ := u
      have eq : c=white := by simpa [o] using colour
      subst c
      exact ⟨t,ht,k,o,same,dest_encode _ _ ht⟩

theorem active_iff {key : List Int} : a ∈ active key ↔ a ∈ origins ∧ 0 ≤ get key a := by
  simp [active]

theorem located (ha : a ∈ active (signature q l)) :
    let s := endpoint (signature q l) a
    s ∈ squares ∧ (l s).origin=a ∧ Friendly q s := by
  obtain ⟨h,p⟩ := active_iff.mp ha
  obtain ⟨t,ht,z,own,orig,eq⟩ := survivor h p
  simp only [endpoint,eq]
  exact ⟨ht,orig,z,own⟩

theorem endpoint_origin (g : Valid 5 q.board l) (hs : s ∈ squares)
    (own : q.board s=some (white,z)) :
    (l s).origin ∈ active (signature q l) ∧ endpoint (signature q l) (l s).origin=s := by
  rw [active_iff,endpoint,position g hs own]
  exact ⟨⟨in_origins g own,Int.ofNat_nonneg _⟩,dest_encode _ _ hs⟩

theorem survivor_iff (g : Valid 5 q.board l) (s : Sq) :
    s ∈ survivors (signature q l) ↔ s ∈ squares ∧ Friendly q s := by
  simp only [survivors,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(located ha).1,(located ha).2.2⟩
  · rintro ⟨hs,z,own⟩
    exact ⟨_,endpoint_origin g hs own⟩

theorem survivors_nodup (q : Pos) (l : Labels) : (survivors (signature q l)).Nodup := by
  unfold survivors List.Nodup
  apply List.pairwise_map.mpr
  have nodup : (active (signature q l)).Nodup := List.Pairwise.filter _ origins_once
  apply List.Pairwise.imp_of_mem _ nodup
  intro a b ha hb ne eq
  have aa := (located ha).2.1
  rw [eq,(located hb).2.1] at aa
  exact ne aa.symm

theorem fare_at (g : Valid 5 q.board l) (hs : s ∈ squares) (own : q.board s=some (white,z)) :
    fare (signature q l) cs (l s).origin = trip officerDistance cs s (l s).origin z := by
  have path := g.path _ _ own
  obtain ⟨hf,hr⟩ := white_base path
  rw [fare,(endpoint_origin g hs own).2,position g hs own]
  rcases hr with h|h
  · have same := (officer_journey path h).2.1
    simp only [piece,h,if_true,←same]
  · by_cases plain : z=pawn
    · have small : encode (l s).origin s z < 64 := by
        have limits := (mem_squares _).mp hs
        simp [encode,plain]; omega
      simp only [piece,h,if_true,show ¬ (1:Nat)=0 by decide,if_false,small]
      rw [plain]
    · have big : ¬ encode (l s).origin s z < 64 := by
        simp only [encode,if_pos (show (l s).origin.2=1 ∧ z≠pawn from ⟨h,plain⟩)]
        split <;> repeat first | split | omega | contradiction
      simp only [piece,h,show ¬ (1:Nat)=0 by decide,if_false,big,trip,plain]
      split <;> simp
      split <;> simp

theorem fare_bound (g : Valid 5 q.board l) (sh : Shared cs q l)
    (ha : a ∈ active (signature q l)) :
    fare (signature q l) cs a ≤ (l (endpoint (signature q l) a)).paid := by
  obtain ⟨hs,orig,z,own⟩ := located ha
  have fare_bound := fare_at (cs:=cs) g hs own
  have lower := labor_cost g sh officerDistance_admissible own
  rw [orig] at fare_bound lower
  exact fare_bound ▸ lower

private theorem sum_int {xs : List Sq} {f : Sq → Nat} :
    ((xs.map f).sum : Int) = (xs.map (fun a => (f a : Int))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

private theorem sum_mono {xs : List Sq} {f h : Sq → Int}
    (small : ∀ a ∈ xs, f a ≤ h a) : (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_le_add (small a (by simp)) (ih (fun x mem => small x (by simp [mem])))

theorem spend_le (g : Valid 5 q.board l) (sh : Shared cs q l) :
    (spend (signature q l) cs : Int) ≤ mass 5 .labor q.board l := by
  let labor := fun t => value 5 .labor t (q.board t) (l t)
  have pos : ∀ t, 0 ≤ labor t := by
    intro t
    unfold labor
    cases q.board t with
    | none => exact Int.le_refl _
    | some u => obtain ⟨c,k⟩ := u; cases c <;> simp [value]
  have sub := subset_cost (u:=labor) (v:=labor) (survivors_nodup q l)
    (fun t ht => ((survivor_iff g t).mp ht).1) (fun _ _ => Int.le_refl _) pos
  unfold survivors at sub
  rw [List.map_map] at sub
  rw [spend,sum_int]
  apply Int.le_trans _ sub
  apply sum_mono
  intro a ha
  obtain ⟨z,own⟩ := (located ha).2.2
  simp only [Function.comp_apply,labor,own,value,white]
  exact Int.ofNat_le.mpr (fare_bound g sh ha)

private theorem ones (xs : List Sq) : (xs.map fun _ => (1:Int)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega

theorem loss_exact (g : Valid 5 q.board l) :
    lossTarget (signature q l) = mass 5 .losses q.board l := by
  have letBound := signature_loss g
  apply Int.le_antisymm letBound
  rw [loss_sum]
  have eq : active (signature q l) = origins.filter (fun a => decide (0≤field q l a)) := by
    apply List.filter_congr
    intro a ha
    simp [reading q l ha]
  have pos (t : Sq) : 0 ≤ flag (Friendly q t) := by
    unfold flag; split <;> decide
  have sub := subset_cost (u:=fun _ => (1:Int)) (v:=fun t => flag (Friendly q t)) (survivors_nodup q l)
    (fun t ht => ((survivor_iff g t).mp ht).1) (fun t ht => by
      have own := ((survivor_iff g t).mp ht).2
      simp [flag,own]) pos
  rw [ones,survivors,List.length_map,eq] at sub
  unfold lossTarget signature
  rw [List.filter_map,List.length_map]
  unfold count total
  change 0 - _ ≤ 0 - ((origins.filter (fun a => decide (0≤field q l a))).length : Int)
  omega

#print axioms spend_le
#print axioms loss_exact

end Chess.Keys
