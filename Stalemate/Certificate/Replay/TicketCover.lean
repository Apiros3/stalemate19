import Stalemate.Certificate.Replay.Ticket
/-! Join independently proved row blocks and prove coverage independently
  of the schedule and membership test used by the external runner. -/
namespace Chess.Generator.Scan.Ticket
open Chess.Cpp BitSearch.Fast

def index (rs : List Raw) : CheckRow :=
  let tab := Archive.ofList rs
  Archive.contains tab

theorem member {rs : List Raw} {r : Raw} (h : index rs r=true) : r ∈ rs := by
  simpa [index] using h
#print axioms member

def cover (a b : List Raw) := Joint.checkTogether (index a) (index b)

theorem cover_eq (a b : List Raw) :
    cover a b=(containsAll 17 a && containsAll 18 b) := Joint.joint_eq _ _

theorem minimum {a b : List Raw} (o : Pass .reference 17 a) (e : Pass .reference 18 b)
    (all : cover a b=true) : LeastStalemate 19 := by
  rw [cover_eq,Bool.and_eq_true] at all
  exact from_archive (odd:=a) (even:=b) (Bool.and_eq_true_iff.mpr ⟨all.1,o⟩)
      (Bool.and_eq_true_iff.mpr ⟨all.2,e⟩)

/-- A decisive simulation is enough, including for stricter cache keys. -/
def SoundOn (n : Nat) :=
  ∀ x ∈ generatedRows n, fastVerify n x=true → verify n x=true

theorem transfer {n : Nat} {a : List Raw} (tests : Pass .bitboard n a)
    (sim : SoundOn n) (all : containsAll n a=true) : check n=true := by
  rw [check,checkAll_eq]
  change checkAll n (index a)=true at all
  rw [checkAll_eq] at all
  apply List.all_eq_true.mpr
  intro x hx
  exact sim x hx (List.all_eq_true.mp tests _ (member (List.all_eq_true.mp all x hx)))

theorem bitMinimum {a b : List Raw} (o : Pass .bitboard 17 a) (e : Pass .bitboard 18 b)
    (all : cover a b=true) (s : SoundOn 17) (t : SoundOn 18) : LeastStalemate 19 := by
  rw [cover_eq,Bool.and_eq_true] at all
  exact Scan.minimum (Bool.and_eq_true_iff.mpr ⟨transfer o s all.1,transfer e t all.2⟩)

theorem bitChecked {n : Nat} {a : List Raw} (tests : Pass .bitboard n a)
    (all : containsAll n a=true) : checkAll n (checkedRow n)=true := by
  change checkAll n (index a)=true at all
  rw [checkAll_eq] at all ⊢
  apply List.all_eq_true.mpr
  intro x hx
  have h : fastVerify n x=true := List.all_eq_true.mp tests _ (member (List.all_eq_true.mp all x hx))
  simp [checkedRow,h]

theorem accelerated_join {a b : List Raw} (o : Pass .bitboard 17 a) (e : Pass .bitboard 18 b)
    (all : cover a b=true) (grid : Load.boardPrices BitSearch.geometry=true) :
    accelerated=true := by
  rw [cover_eq,Bool.and_eq_true] at all
  rw [accelerated,runAccelerated,grid,Joint.joint_eq,bitChecked o all.1,bitChecked e all.2]
  rfl

def part (a b : List Raw) (i : Nat) (path : List Nat) :=
  match Split.select i path with
  | some w => Split.run (index a) (index b) w
  | none => false

theorem gather {a b : List Raw} {i : Nat} {p : List Nat} {w : Split.Work}
    (atW : Split.select i p=some w)
    (h : ∀ j : Fin (Split.children w).length, part a b i (p++[j.val])=true) :
    part a b i p=true := by
  rw [part,atW]
  change Split.run (index a) (index b) w=true
  rw [←Split.divide]
  apply List.all_eq_true.mpr
  intro z mem
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  specialize h j
  rw [part,Split.child_at atW,List.getElem?_eq_getElem j.isLt] at h
  exact h

theorem complete {a b : List Raw}
    (h : ∀ i : Fin batches.length, part a b i.val []=true) : cover a b=true := by
  apply List.all_eq_true.mpr
  intro sh mem
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  specialize h i
  rw [part,Split.select,List.getElem?_eq_getElem i.isLt] at h
  exact h

#print axioms minimum
#print axioms bitMinimum
#print axioms accelerated_join
#print axioms gather
#print axioms complete
end Chess.Generator.Scan.Ticket
