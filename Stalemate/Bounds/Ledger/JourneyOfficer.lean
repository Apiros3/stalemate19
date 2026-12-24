import Stalemate.Bounds.Ledger.Ledger

/-! From the actual legal journey of an original White officer to an
    empty-board walk. The reference square is the initial square, or
    the square occupied just after a castle involving this officer.
    This is a per-officer lemma. The shared castling decision for all
    surviving men needs the common board history. -/

namespace Chess.Ledger
open Kind

/-- One ordinary empty-board move. The king's move does not include castling. -/
def OfficerStep (k : Kind) (s t : Sq) : Prop :=
  s ∈ squares ∧ t ∈ squares ∧ k ≠ pawn ∧ attacks (fun _ => none) white k s t = true

inductive Walk (k : Kind) (origin : Sq) : Sq → Nat → Prop where
  | initial (hs : origin ∈ squares) : Walk k origin origin 0
  | last {s t : Sq} {n : Nat} (before : Walk k origin s n) (step : OfficerStep k s t) :
      Walk k origin t (n+1)

def Reference (k : Kind) (origin ref : Sq) (cost : Nat) : Prop :=
  (ref=origin ∧ cost=0) ∨
  (k=king ∧ origin=(4,0) ∧ (ref=(6,0) ∨ ref=(2,0)) ∧ cost=1) ∨
  (k=rook ∧ ∃ sh, origin=corner white sh ∧ ref=transit white sh ∧ cost=0)

def Routed (k : Kind) (origin dest : Sq) (paid : Nat) : Prop :=
  ∃ ref cost n, Reference k origin ref cost ∧ Walk k ref dest n ∧ cost+n ≤ paid

theorem Routed.move {k : Kind} {origin s t : Sq} {n : Nat}
    (route : Routed k origin s n) (step : OfficerStep k s t) : Routed k origin t (n+1) := by
  obtain ⟨ref,cost,m,mode,walk,lim⟩ := route
  exact ⟨ref,cost,m+1,mode,.last walk step,by omega⟩

theorem Routed.zero {k : Kind} {origin s : Sq} (route : Routed k origin s 0) :
    s=origin ∨ (k=rook ∧ ∃ sh, origin=corner white sh ∧ s=transit white sh) := by
  obtain ⟨ref,cost,m,mode,walk,lim⟩ := route
  have z : m=0 := by omega
  subst m
  cases walk
  rcases mode with ⟨eq,_⟩|⟨_,_,_,e⟩|⟨r,sh,h,e,_⟩
  · exact .inl eq
  · omega
  · exact .inr ⟨r,sh,h,e⟩

/-- Even if abstract journeys could chain several joint jumps, a
    positive paid prefix ending at a corner followed by a rook jump
    can always be replaced by one direct back-rank rook move. -/
theorem Routed.joint {origin : Sq} {n : Nat} {sh : Bool}
    (inside : origin ∈ squares) (rank : origin.2 = 0)
    (route : Routed rook origin (corner white sh) n) :
    Routed rook origin (transit white sh) n := by
  have valid : transit white sh ∈ squares := by cases sh <;> decide
  by_cases zero : n=0
  · subst n
    have same : corner white sh=origin := by
      rcases route.zero with eq|⟨_,other,_,eq⟩
      · exact eq
      · cases sh <;> cases other <;> contradiction
    exact ⟨_,0,0,.inr (.inr ⟨rfl,sh,same.symm,rfl,rfl⟩),.initial valid,by decide⟩
  by_cases tie : origin=transit white sh
  · rw [←tie]
    exact ⟨_,0,0,.inl ⟨rfl,rfl⟩,.initial inside,by omega⟩
  have edge : OfficerStep rook origin (transit white sh) := by
    refine ⟨inside,valid,by decide,?_⟩
    have ray : clear (fun _ => none) origin (transit white sh) = true :=
      (clear_iff ..).mpr (fun _ _ _ => rfl)
    have straight : orth origin (transit white sh) = true := decide_eq_true (.inr rank)
    simp [attacks,tie,straight,ray]
  exact ⟨_,0,1,.inl ⟨rfl,rfl⟩,.last (.initial inside) edge,by omega⟩

theorem ordinary_step {p : Pos} {k : Kind} {m : Move}
    (ok : allowed p k m = true) (side : p.turn=white) (np : k ≠ pawn)
    (normal : isCastle k m ≠ true) : OfficerStep k m.src m.dst := by
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨(mem_squares _).mpr ok.1.1.1.1.1.1,(mem_squares _).mpr ok.1.1.1.1.1.2,np,?_⟩
  have place := ok.1.2
  simp only [pseudo,if_neg np,if_neg normal,side] at place
  have ray : clear (fun _ => none) m.src m.dst = true :=
    (clear_iff ..).mpr (fun _ _ _ => rfl)
  cases k <;> simp only [attacks,Bool.and_eq_true,ray] at place ⊢
  all_goals first | exact place | exact ⟨place.1,place.2.1,True.intro⟩

theorem officer_journey {roof : Nat} {s : Sq} {z : Kind} {l : Label}
    (history : Journey roof s (white,z) l) (rank : l.origin.2 = 0) :
    l.origin ∈ squares ∧ z=baseKind l.origin.1 ∧ z≠pawn ∧ Routed z l.origin s l.paid := by
  suffices general : ∀ (a : Sq) (u : Man) (tag : Label), Journey roof a u tag →
      u.1=white → tag.origin.2=0 → tag.origin ∈ squares ∧ u.2=baseKind tag.origin.1 ∧
        u.2≠pawn ∧ Routed u.2 tag.origin a tag.paid from general s (white,z) l history rfl rank
  intro a u tag h
  induction h with
  | @initial s u born =>
    intro side row
    rcases s with ⟨x,r⟩
    change r=0 at row
    subst r
    have file : x<8 := by
      apply Nat.lt_of_not_ge; intro off
      simp [start,off] at born
    have inside : (x,0) ∈ squares := (mem_squares _).mpr ⟨file,by simp⟩
    have eq : u=(white,baseKind x) := by simpa [start,show ¬ x ≥ 8 by omega] using born.symm
    subst u
    have np : baseKind x ≠ pawn := by
      unfold baseKind
      repeat first | split | decide
    exact ⟨inside,rfl,np,_,0,0,.inl ⟨rfl,rfl⟩,.initial inside,by simp [birth]⟩
  | @moved p k m l before ok ih =>
    intro side row
    change p.turn=white at side
    change l.origin.2=0 at row
    obtain ⟨inside,tied,np,route⟩ := ih side row
    change k ≠ pawn at np
    change k = baseKind l.origin.1 at tied
    have no : promotes p.turn k m.dst = false := by simp [promotes,np]
    simp only [Label.add,no,Bool.false_eq_true,if_false]
    refine ⟨inside,tied,np,?_⟩
    by_cases castle : isCastle k m = true
    · obtain ⟨hk,_,dst,_⟩ := castle_info ok castle
      rw [hk] at tied ⊢
      have startKing : l.origin=(4,0) := by
        have bound := ((mem_squares _).mp inside).1
        apply Prod.ext _ row
        unfold baseKind at tied
        repeat first | split at tied | contradiction | omega
      have pos : m.dst=(6,0) ∨ m.dst=(2,0) := by
        rw [dst,side]; cases short m <;> simp [back,white]
      have mem : m.dst ∈ squares := by rcases pos with eq|eq <;> rw [eq] <;> decide
      exact ⟨m.dst,1,0,.inr (.inl ⟨rfl,startKing,pos,rfl⟩),.initial mem,by omega⟩
    · exact route.move (ordinary_step ok side np castle)
  | @joint c sh l before ih =>
    intro side row
    change c=white at side
    subst c
    obtain ⟨inside,tied,np,route⟩ := ih rfl row
    exact ⟨inside,tied,np,Routed.joint inside row route⟩

/-- A table of triangle inequalities is enough. No claim that the table
    computation optimizes distances is needed. -/
def Admissible (d : Kind → Sq → Sq → Nat) : Prop :=
  (∀ z, ∀ s ∈ squares, d z s s = 0) ∧
  (∀ z, ∀ s ∈ squares, ∀ t u, OfficerStep z t u → d z s u ≤ d z s t + 1)

theorem Walk.lower {d : Kind → Sq → Sq → Nat} (good : Admissible d)
    {k : Kind} {a b : Sq} {n : Nat} (h : Walk k a b n) : d k a b ≤ n := by
  have startOn : a ∈ squares := by induction h with
    | initial hs => exact hs
    | last _ _ ih => exact ih
  induction h with
  | initial hs => exact Nat.le_of_eq (good.1 k a hs)
  | last _ edge ih => exact Nat.le_trans (good.2 k a startOn _ _ edge) (Nat.add_le_add_right ih 1)

theorem officer_price {roof : Nat} {s : Sq} {z : Kind} {l : Label}
    (history : Journey roof s (white,z) l) (rank : l.origin.2 = 0)
    {d : Kind → Sq → Sq → Nat} (good : Admissible d) :
    ∃ ref cost, Reference z l.origin ref cost ∧ cost + d z ref s ≤ l.paid := by
  obtain ⟨_,_,_,ref,cost,n,r,path,lim⟩ := officer_journey history rank
  exact ⟨ref,cost,r,by have := path.lower good; omega⟩

#print axioms officer_journey
#print axioms officer_price
end Chess.Ledger
