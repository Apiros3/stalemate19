import Stalemate.Chess.Rules
/-! Weighted waves for mob/capture.h. Each label is the first bucket
    containing its square. Labels 28 and above are indistinguishable
    at budgets through 27. Empty buckets are skipped. At each step
    an entire least-price wave is settled, including on a tie caused
    by a zero-weight arc. At most 64 nonempty waves are required.
    `visit_exact` proves both the edge inequalities and optimality. -/
namespace Chess.Post.Wave

abbrev top : Nat := 28
abbrev Labels := Sq → Nat
abbrev Arc := Sq → Sq → Nat

def best {α : Type} (f : α → Nat) : List α → Nat → Nat
  | [], b => b
  | a::xs,b => min (f a) (best f xs b)

section
variable {α : Type} {xs : List α} {f : α → Nat} {a : α} {b v : Nat}

theorem old : best f xs b ≤ b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => rw [best]; omega

theorem pick (h : a ∈ xs) : best f xs b ≤ f a := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    rw [best]
    rcases List.mem_cons.mp h with rfl|later
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih later)

theorem below (h : v ≤ b) (hs : ∀ t ∈ xs, v ≤ f t) : v ≤ best f xs b := by
  induction xs with
  | nil => exact h
  | cons z xs ih =>
    rw [best]
    exact Nat.le_min.mpr ⟨hs _ List.mem_cons_self,ih (fun t m => hs _ (List.mem_cons_of_mem _ m))⟩

theorem attained (h : best f xs b < b) : ∃ t ∈ xs, f t = best f xs b := by
  induction xs with
  | nil => simp [best] at h
  | cons z xs ih =>
    rw [best] at h ⊢
    by_cases le : f z ≤ best f xs b
    · exact ⟨_,List.mem_cons_self,(Nat.min_eq_left le).symm⟩
    obtain ⟨t,m,e⟩ := ih (by omega)
    exact ⟨_,List.mem_cons_of_mem _ m,by omega⟩
end

/-- Materialize the 64 labels, retaining the meaning of the function
    on arbitrary (including off-board) inputs. -/
@[noinline] def store (f : Labels) : Labels :=
  let a := ((List.range 64).map fun i => f (i%8,i/8)).toArray
  fun s => if s.1<8 ∧ s.2<8 then
    match a[s.1+8*s.2]? with
    | some y => y
    | none => f s
  else f s

theorem stored (f : Labels) : store f=f := by
  funext s
  unfold store
  split
  · next h =>
    have lt : s.1+8*s.2<64 := by omega
    simp [List.getElem?_range lt,Nat.mod_eq_of_lt h.1]
    have div : (s.1+8*s.2)/8=s.2 := by omega
    rw [div]
  · rfl

def front (xs : List Sq) (d : Labels) (c : Nat) :=
  xs.filter fun x => decide (d x = c)

def rest (xs : List Sq) (d : Labels) (c : Nat) :=
  xs.filter fun x => decide (d x ≠ c)

def relax (e : Arc) (d : Labels) (c : Nat) (wave : List Sq) : Labels :=
  store fun t => best (fun s => c + e s t) wave (d t)

def sweep (e : Arc) : Nat → List Sq → Labels → Labels
  | 0,_,d => d
  | n+1,xs,d =>
    let c := best d xs top
    if c<top then
      sweep e n (rest xs d c) (relax e d c (front xs d c))
    else d

def visit (e : Arc) (seed : Labels) : Labels :=
  sweep e 64 squares (store (fun s => min top (seed s)))

def Closed (e : Arc) (d : Labels) :=
  ∀ x ∈ squares, ∀ y ∈ squares, d y ≤ d x + e x y

structure Fits (e : Arc) (seed : Labels) (d : Labels) : Prop where
  seeded : ∀ s ∈ squares, d s ≤ min top (seed s)
  closed : Closed e d

structure Inv (e : Arc) (xs : List Sq) (d : Labels) : Prop where
  board : xs ⊆ squares
  bounded : ∀ x ∈ squares, d x ≤ top
  settled : ∀ x ∈ squares, x ∉ xs → d x ≤ best d xs top
  edges : ∀ x ∈ squares, x ∉ xs → ∀ y ∈ squares, d y ≤ d x + e x y

variable {e : Arc} {xs : List Sq} {d a : Labels} {x y : Sq} {c : Nat}

theorem in_front (h : x ∈ front xs d c) : x ∈ xs ∧ d x = c := by
  simpa [front] using h

theorem in_rest (h : x ∈ rest xs d c) : x ∈ xs ∧ d x ≠ c := by
  simpa [rest] using h

theorem smaller (h : best d xs top < top) :
    (rest xs d (best d xs top)).length < xs.length := by
  obtain ⟨t,m,eq⟩ := attained h
  exact List.length_filter_lt_length_iff_exists.mpr ⟨t,m,by simp [eq]⟩

theorem monotone (e : Arc) (d : Labels) (c : Nat) (wave : List Sq) (t : Sq) :
    relax e d c wave t ≤ d t := by
  rw [relax,stored]
  exact old

theorem freeze (e : Arc) (wave : List Sq) (h : d x ≤ c) :
    relax e d c wave x = d x := by
  apply Nat.le_antisymm (monotone ..)
  rw [relax,stored]
  exact below (Nat.le_refl _) (fun _ _ => Nat.le_trans h (Nat.le_add_right _ _))

theorem Inv.next (v : Inv e xs d) (eq : c=best d xs top) :
    Inv e (rest xs d c) (relax e d c (front xs d c)) := by
  have stopped {s : Sq} (h : s ∈ squares) (m : s ∉ rest xs d c) :
      d s ≤ c ∧ (s ∉ xs ∨ (s ∈ front xs d c ∧ d s=c)) := by
    by_cases member : s ∈ xs
    · have same : d s=c := by
        apply Decidable.byContradiction
        intro ne
        exact m (List.mem_filter.mpr ⟨member,decide_eq_true ne⟩)
      exact ⟨Nat.le_of_eq same,.inr ⟨List.mem_filter.mpr ⟨member,decide_eq_true same⟩,same⟩⟩
    · exact ⟨eq.symm ▸ v.settled _ h member,.inl member⟩
  refine ⟨fun _ m => v.board (in_rest m).1,fun t h =>
    Nat.le_trans (monotone ..) (v.bounded t h),?_,?_⟩
  · intro s h m
    have le := (stopped h m).1
    rw [freeze _ _ le]
    apply below (v.bounded _ h)
    intro t tr
    rw [relax,stored]
    have low : c ≤ d t := eq.symm ▸ pick (b:=top) (f:=d) (in_rest tr).1
    exact below (Nat.le_trans le low) (fun _ _ => Nat.le_trans le (Nat.le_add_right _ _))
  · intro s h m t ht
    obtain ⟨le,r⟩ := stopped h m
    rw [freeze _ _ le]
    rcases r with past|⟨current,same⟩
    · exact Nat.le_trans (monotone ..) (v.edges _ h past _ ht)
    · rw [relax,stored,same]
      exact pick current

theorem Inv.lower (v : Inv e xs d) (ha : Closed e a)
    (h : ∀ x ∈ squares, a x ≤ d x) (c : Nat) :
    ∀ y ∈ squares, a y ≤ relax e d c (front xs d c) y := by
  intro t ht
  rw [relax,stored]
  apply below (h t ht)
  intro s hs
  obtain ⟨member,same⟩ := in_front hs
  have on := v.board member
  have key := ha _ on _ ht
  have small := h _ on
  omega

theorem Inv.finished (v : Inv e xs d) (h : top ≤ best d xs top) : Closed e d := by
  intro s hs t ht
  by_cases m : s ∈ xs
  · have big : top ≤ d s := Nat.le_trans h (pick m)
    have small := v.bounded t ht
    omega
  exact v.edges _ hs m _ ht

theorem Inv.complete (v : Inv e xs d) {n : Nat} (fuel : xs.length ≤ n)
    (ha : Closed e a) (h : ∀ x ∈ squares, a x ≤ d x) :
    Closed e (sweep e n xs d) ∧
    ∀ t ∈ squares, a t ≤ sweep e n xs d t ∧ sweep e n xs d t ≤ d t := by
  induction n generalizing d xs with
  | zero =>
    have emp := List.length_eq_zero_iff.mp (by omega : xs.length=0)
    subst xs
    exact ⟨v.finished (Nat.le_refl _),fun _ ht => ⟨h _ ht,Nat.le_refl _⟩⟩
  | succ n ih =>
    rw [sweep]
    split
    · next cheap =>
      obtain ⟨cl,lim⟩ := ih (v.next rfl) (by have len := smaller cheap; omega)
        (v.lower ha h _)
      exact ⟨cl,fun t ht => ⟨(lim _ ht).1,Nat.le_trans (lim _ ht).2 (monotone ..)⟩⟩
    · next high =>
      exact ⟨v.finished (by omega),fun _ ht => ⟨h _ ht,Nat.le_refl _⟩⟩

theorem visit_exact (e : Arc) (seed : Labels) :
    Fits e seed (visit e seed) ∧
    ∀ d, Fits e seed d → ∀ t ∈ squares, d t ≤ visit e seed t := by
  have v : Inv e squares (store (fun s => min top (seed s))) := by
    rw [stored]
    exact ⟨fun _ h => h,fun _ _ => Nat.min_le_left _ _,fun _ h m => (m h).elim,
      fun _ h m => (m h).elim⟩
  have fuel : squares.length ≤ 64 := by decide
  have zero : Closed e (fun _ => 0) := fun _ _ _ _ => Nat.zero_le _
  obtain ⟨cl,lim⟩ := v.complete fuel zero (fun _ _ => Nat.zero_le _)
  refine ⟨⟨?_,cl⟩,?_⟩
  · intro s h
    have bound := (lim s h).2
    rw [stored] at bound
    simpa only [visit,stored] using bound
  · intro d w s h
    exact ((v.complete fuel w.closed (by rw [stored]; exact w.seeded)).2 s h).1

#print axioms visit_exact
end Chess.Post.Wave
