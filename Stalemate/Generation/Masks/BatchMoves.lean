import Stalemate.Generation.Masks.Masks
namespace Chess.Batch

def columnTest (bits : Kind → Nat) (k : Kind) (t : Sq) (f : Sq → Nat) : Bool :=
  let gap := Routes.reward (unpack bits) k t - f t
  gap == 0 || (decide (gap ≤ 16384) &&
    ((bits k + stride * (32768 - 2*gap)) &&& incoming k t) == incoming k t)

def check (bits : Kind → Nat) (f : Sq → Nat) : Bool :=
  Routes.rookFree (unpack bits) &&
    Routes.kinds.all fun k => squares.all fun t => columnTest bits k t f

variable {bits : Kind → Nat} {f : Sq → Nat}

theorem column_sound {s t : Sq} {k : Kind} (h : columnTest bits k t f=true)
    (hs : s ∈ squares) (ht : t ∈ squares) (step : Routes.shape k s t=true) :
    Routes.reward (unpack bits) k t ≤ unpack bits k s + f t := by
  simp only [columnTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with easy|⟨range,ok⟩
  · omega
  have src := (mem_squares _).mp hs
  have bit := congrArg (fun z : Nat => z.testBit (15+16*(8*s.2+s.1))) ok
  simp only [Nat.testBit_and,covered hs ht step,Bool.and_true] at bit
  have enough := high (i:=8*s.2+s.1) (by omega) range bit
  change _ ≤ unpack bits k s at enough; omega

theorem sound (h : check bits f=true) : Routes.check (unpack bits) f=true := by
  obtain ⟨rook,all⟩ := (Bool.and_eq_true ..).mp h
  apply (Bool.and_eq_true ..).mpr
  refine ⟨rook,List.all_eq_true.mpr ?_⟩
  intro k hk
  apply List.all_eq_true.mpr
  intro t ht
  have col := List.all_eq_true.mp (List.all_eq_true.mp all k hk) t ht
  apply (Bool.or_eq_true ..).mpr
  right; apply List.all_eq_true.mpr
  intro s hs
  by_cases step : Routes.shape k s t=true
  · simpa [step] using column_sound col hs ht step
  · simp [step]

#print axioms sound
end Chess.Batch
