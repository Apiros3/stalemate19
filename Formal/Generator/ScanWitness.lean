import ScanStream
/-! Targeted witnesses that a particular row really belongs to the generated
    set. Skipping a nonmatching branch here only affects the diagnostic,
    never candidate coverage or the certificate. -/
namespace Chess.Generator.Scan.Witness
open Chess.Cpp Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp

def step (supp : Bool) : List Sq → Pawnset.State → List Int → Bool
  | [], s, xs => decide (xs=[] ∧ s.rem=0 ∧ s.miss≤9 ∧ s.d+s.e≤9 ∧ (supp=true → ↑s.saved≠s.d+s.e))
  | _::_, _, [] => false
  | a::ids, s, c::cs =>
    decide (s.miss≤9 ∧ s.d+s.e≤9 ∧ c ∈ Pawnset.choices a s.rem s.prom ∧
        Pawnset.pcost a c ≤ s.rem ∧ (0≤c → Keys.dest c ∉ s.used)) &&
    step supp ids (s.next supp a c) cs

theorem step_ok {supp : Bool} {ids : List Sq} {s : Pawnset.State} {xs : List Int}
    (h : step supp ids s xs=true) : xs ∈ Pawnset.calls supp ids s := by
  induction ids generalizing s xs with
  | nil =>
    rw [step,decide_eq_true_eq] at h
    rw [Pawnset.calls,if_pos h.2,h.1]
    exact List.mem_cons_self
  | cons a ids ih =>
    cases xs with
    | nil => contradiction
    | cons c cs =>
      rw [step,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [Pawnset.calls,if_pos (And.intro h.1.1 h.1.2.1)]
      refine List.mem_flatMap.mpr ⟨c,h.1.2.2.1,?_⟩
      rw [if_pos h.1.2.2.2]
      exact List.mem_map.mpr ⟨_,ih h.2,rfl⟩

def valid (b : Seed) : Bool :=
  decide (b.sh ∈ batches ∧ b.cs ∈ modes ∧ b.k ∈ squares ∧ b.k ∉ Pawnset.taken b.slots ∧
    b.sh.2 + trip officerDistance b.cs b.k (4,0) king ≤ 9 ∧ b.act ∈ Endpos.subsets officers) &&
  step b.sh.1 pawns {rem:=b.sh.2} b.slots

theorem valid_ok {b : Seed} (h : valid b=true) :
    b.sh ∈ batches ∧ (b.slots,b.cs,b.k) ∈ Pawnset.kings b.sh ∧ b.act ∈ Endpos.subsets officers := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨batch,mode,sq,free,travel,set⟩,start⟩ := h
  exact ⟨batch,List.mem_flatMap.mpr ⟨_,step_ok start,List.mem_flatMap.mpr ⟨_,mode,
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨sq,decide_eq_true ⟨free,travel⟩⟩,rfl⟩⟩⟩,set⟩

def compatible (row : Raw) (x : Run) :=
  origins.all fun a => decide (a ∉ x.s.act → x.s.output a=getF row (index a))

def follow (row : Raw) (b : Seed) : Nat → Run → List Run
  | 0, _ => []
  | f+1, y =>
    if compatible row y then
      if y.s.act=[] ∨ y.s.w=0 then
        if y.pick=none then [y] else []
      else if y.check b.totalPrice then
        (y.branches b.cs b.k).flatMap (follow row b f)
      else []
    else []

theorem follow_ok (row : Raw) (b : Seed) (m : Nat) (y : Run) :
    follow row b m y ⊆ Run.walk b.cs b.k b.totalPrice m y := by
  induction m generalizing y with
  | zero => simp [follow]
  | succ n ih =>
    rw [follow,Run.walk]
    split
    · split
      · exact fun _ h => h
      · split
        · intro t h
          obtain ⟨x,hx,inPath⟩ := List.mem_flatMap.mp h
          exact List.mem_flatMap.mpr ⟨_,hx,ih x inPath⟩
        · exact fun _ h => h
    · simp

def locate (row : Raw) : Seed :=
  let f := fun i => getF row (index i)
  let price := drops false (origins.map f)
  let sh := (decide (price≠drops true (origins.map f)),account f pawnPart)
  ⟨sh,pawns.map (fun i => Pawnset.compress (f i)),modeOf row,Keys.dest (f (4,0)),
    Pawnset.activeOfficers (modeOf row) f⟩

def reaches (n : Nat) (row : Raw) : Bool :=
  let b := locate row
  valid b && b.entries.any fun y =>
    (follow row b (y.s.act.length+1) y).any fun x =>
      (x.offer n b.cs b.k b.totalPrice).any fun p =>
        decide (p.raw n=row) && p.accept n

theorem member {n : Nat} {row : Raw} (ok : reaches n row=true) : row ∈ generatedRows n := by
  simp only [reaches,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨v,y,hy,x,hx,p,hp,out,yes⟩ := ok
  obtain ⟨batch,kings,sets⟩ := valid_ok v
  refine List.mem_flatMap.mpr ⟨_,batch,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨?_,yes⟩,out⟩⟩
  exact List.mem_flatMap.mpr ⟨_,kings,List.mem_flatMap.mpr ⟨_,sets,
    List.mem_flatMap.mpr ⟨_,hy,List.mem_flatMap.mpr ⟨_,follow_ok _ _ _ _ hx,hp⟩⟩⟩⟩

#print axioms member
end Chess.Generator.Scan.Witness
