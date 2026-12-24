import Stalemate.Generation.Placement.PlacementDescent
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

/- C++ uses the same code for a promoted queen and a promoted rook.
   The smaller set of rook obligations suffices in the former case. -/
def reduced (z : Kind) : Kind := if z=queen then rook else z
def issued (s : State) (i t : Sq) :=
  i ∈ origins ∧ 0 ≤ s.output i ∧ Keys.dest (s.output i)=t
def pawnOn (s : State) (t : Sq) :=
  ∃ i, issued s i t ∧ i.2=1 ∧ s.output i < 64
def exposed (s : State) (t : Sq) (z : Kind) :=
  ∃ u ∈ squares, Nearby z t u ∧ ¬s.occ u
def askOfficer (s : State) (t : Sq) :=
  ∃ i, issued s i t ∧ i.2=0 ∧ s.maybe t ∧ exposed s t (baseKind i.1)
def askPromo (s : State) (t : Sq) (z : Kind) :=
  ∃ i, issued s i t ∧ i.2=1 ∧ 64 ≤ s.output i ∧ Keys.piece i (s.output i)=z ∧ exposed s t z
def ask (s : State) (t : Sq) := askOfficer s t ∨ ∃ z, askPromo s t z
def EndOfficers (s : State) (k : Sq) :=
  (∀ t, askOfficer s t → Endpoint.Screen s.occ k t) ∧
  (∀ t z, askPromo s t z → MayIgnore s.occ k t z)

def endsFor (s : State) := origins.map fun i => Keys.dest (s.output i)
def frontsFor (s : State) := (endsFor s).map ahead
section
theorem onList (p : Sq → Prop) (xs : List Sq) (w : ∀ s, p s → s ∈ xs) :
    (∃ s ∈ xs, p s) ↔ ∃ s, p s := ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨s,w s h,h⟩⟩

theorem pawn_end {s : State} {t : Sq} (h : pawnOn s t) : t ∈ (endsFor s) := by
  obtain ⟨i,⟨mem,_,eq⟩,_⟩ := h
  exact List.mem_map.mpr ⟨i,mem,eq⟩

variable (s : State) (k t : Sq) (z : Kind) (sub : List Sq)

instance dIssued (s : State) (i t : Sq) : Decidable (issued s i t) :=
  by unfold issued; infer_instance
instance dPawn (s : State) (t : Sq) : Decidable (pawnOn s t) :=
  decidable_of_iff (∃ i ∈ origins, issued s i t ∧ i.2=1 ∧ s.output i < 64)
    (onList _ _ (fun _ h => h.1.1))
instance dExposed : Decidable (exposed s t z) := by unfold exposed; infer_instance
instance dAskO : Decidable (askOfficer s t) :=
  decidable_of_iff (∃ i ∈ origins, issued s i t ∧ i.2=0 ∧ s.maybe t ∧ exposed s t (baseKind i.1))
    (onList _ _ (fun _ h => h.1.1))
instance dAskP : Decidable (askPromo s t z) :=
  decidable_of_iff (∃ i ∈ origins, issued s i t ∧ i.2=1 ∧ 64 ≤ s.output i ∧
    Keys.piece i (s.output i)=z ∧ exposed s t z) (onList _ _ (fun _ h => h.1.1))

private def kinds := [pawn,knight,bishop,rook,queen,king]
private theorem all_kinds (a : Kind) : a ∈ kinds := by cases a <;> decide
instance dAsk : Decidable (ask s t) :=
  decidable_of_iff (askOfficer s t ∨ ∃ a ∈ kinds, askPromo s t a)
    (or_congr Iff.rfl ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,all_kinds a,h⟩⟩)
end


variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {s : State} {k i t : Sq} {z : Kind}

theorem Ready.atIssued (r : Ready q l cs s) (a : issued s i t) :
    t ∈ squares ∧ (l t).origin=i ∧ Friendly q t := by
  obtain ⟨orig,pos,ds⟩ := a
  rw [r.exactFields,←Keys.reading q l orig] at pos ds
  obtain ⟨u,hu,w,atU,eq,target⟩ := Keys.survivor orig pos
  rw [←ds,target]; exact ⟨hu,eq,w,atU⟩

theorem code (ht : t ∈ squares) (id : i.2=1) (z : Kind) :
    (encode i t z < 64 ↔ z=pawn) ∧
    (z≠pawn → z≠king → Keys.piece i (encode i t z)=reduced z) := by
  obtain ⟨x,y⟩ := (mem_squares _).mp ht
  cases z <;> simp [encode,Keys.piece,id,reduced] <;> repeat' first | rfl | omega | split | constructor

theorem Ready.pawnAt (r : Ready q l cs s) (v : Real q l cs allDrops) (a : pawnOn s t) :
    t ∈ squares ∧ q.board t=some (white,Kind.pawn) := by
  obtain ⟨i,b,row,small⟩ := a
  obtain ⟨on,orig,z,here⟩ := r.atIssued b
  subst i
  rw [r.exactFields,encoded v.ok.valid on here] at small
  exact ⟨on,by rw [(code on row z).1.mp small] at here; exact here⟩

theorem Ready.forced (r : Ready q l cs s) (v : Real q l cs allDrops)
    (ht : t ∈ squares) (here : q.board t=some (white,z)) (np : z≠pawn) (nk : z≠king)
    (move : exposed s t z) : ∃ a, AbsolutePin q t a := by
  obtain ⟨u,hu,near,no⟩ := move
  have real := near.reach q.board
  have h := v.mate
  have land : canLand q u=true := by
    cases occ : q.board u with
    | none => simp [canLand,occ]
    | some m =>
      obtain ⟨c,x⟩ := m
      cases c
      · have enemy : x≠king := by intro eqK; subst x; exact h.kingSafe ht hu here real occ
        simp [canLand,occ,h.whiteTurn,white,enemy]
      · exact (no (r.all _ hu ⟨_,occ⟩)).elim
  rw [←h.whiteTurn] at here real
  obtain ⟨a,pin,_⟩ := officer_pin h.mate ht hu here np nk real land
  exact ⟨a,pin⟩

theorem reduced_step {u : Sq} (a : Nearby (reduced z) t u) : Nearby z t u := by
  by_cases eq : z=queen
  · subst z
    simp [Nearby,reduced,attacks] at a ⊢
    exact ⟨⟨a.1.1,.inl a.1.2.1,a.1.2.2⟩,a.2⟩
  · simpa [reduced,eq] using a

theorem Ready.checkOfficer (r : Ready q l cs s) (v : Real q l cs allDrops)
    (a : askOfficer s t) :
    Endpoint.Screen s.occ (q.royal white) t ∧ ∃ a, AbsolutePin q t a := by
  obtain ⟨i,b,row,marker,move⟩ := a
  obtain ⟨on,orig,z,here⟩ := r.atIssued b
  subst i
  obtain ⟨_,same,np,_⟩ := officer_journey (v.ok.valid.path _ _ here) row
  rw [←same] at move
  obtain ⟨n,f⟩ := r.witness
  have nk : z≠king := by
    intro isKing
    rw [isKing] at here
    have atK := (royal_exclusive v.ok.valid v.mate here).mp (king_identity v.ok.valid here)
    exact f.clean (atK ▸ marker)
  obtain ⟨a,pin⟩ := r.forced v on here np nk move
  exact ⟨v.mate.screen f.partialOcc on pin,a,pin⟩

theorem Ready.checkPromo (r : Ready q l cs s) (v : Real q l cs allDrops)
    (a : askPromo s t z) :
    MayIgnore s.occ (q.royal white) t z ∧ ∃ a, AbsolutePin q t a := by
  obtain ⟨i,b,row,large,kind,move⟩ := a
  obtain ⟨on,orig,x,here⟩ := r.atIssued b
  subst i
  rw [r.exactFields,encoded v.ok.valid on here] at large kind
  have np : x≠pawn := fun e => (by have := (code on row x).1.mpr e; omega)
  have nk : x≠king := by
    intro e
    rw [e] at here
    rw [king_identity v.ok.valid here] at row; contradiction
  rw [(code on row x).2 np nk] at kind
  rw [←kind] at move ⊢
  obtain ⟨u,hu,near,no⟩ := move
  obtain ⟨a,pin⟩ := r.forced v on here np nk ⟨u,hu,reduced_step near,no⟩
  obtain ⟨_,f⟩ := r.witness
  have screen := v.mate.possibleOfficerPin f.partialOcc on here np nk pin
  rw [reduced,if_neg screen.2.1]
  exact ⟨screen,a,pin⟩

theorem Ready.officers (r : Ready q l cs s) (v : Real q l cs allDrops) :
    EndOfficers s (q.royal white) ∧ (∀ t, ask s t → ∃ a, AbsolutePin q t a) := by
  refine ⟨⟨fun _ a => (r.checkOfficer v a).1,fun _ _ a => (r.checkPromo v a).1⟩,?_⟩
  rintro t (off|⟨z,prom⟩)
  · exact (r.checkOfficer v off).2
  · exact (r.checkPromo v prom).2

#print axioms Ready.officers
end
end Chess.Generator.Cpp
