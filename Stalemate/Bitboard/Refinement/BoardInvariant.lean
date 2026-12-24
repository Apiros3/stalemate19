import Stalemate.Bitboard.Refinement.FastRecursion
import Stalemate.Generation.Setup.MakeDelta
import Stalemate.Generation.Setup.SetupRow
namespace BitSearch.Fast
open BitSearch.Correct

/-! Pure layout facts. No relation between parent and successor fields
    occurs here. The byte writes and all changes to need and the two
    incremental masks have been discharged separately. -/
structure Layout (r : Config) (b : Board) (c : Nat) : Prop where
  shape : b.idx.size=144
  white : Proper r b
  indexed : ∀ s, s<64 → b.who s<32 → b.pos (b.who s)=s
  colorW : ∀ s, s<64 → (bit b.w s=true ↔ b.who s<16)
  colorB : ∀ s, s<64 → (bit b.b s=true ↔ 16≤b.who s ∧ b.who s<32)
  epEmpty : b.ep<64 → bit b.w b.ep=false
  epPawn : b.ep<64 → bit (b.ours c) (b.ep ^^^ 8)=false
  king : b.kind (kingId c)=4
  royal : b.pos (kingId c)<64
  castle : ∀ j, j=0 ∨ j=1 → castleFlag b c j=false → castleSafe b r.g c j=true →
    kingEnd b c j<64 ∧ (c=1 → bit b.w (kingEnd b c j)=false) ∧
    b.pos (rookId c j)<64 ∧ rookTo (kingEnd b c j)<64

variable {r : Config} {b : Board} {c : Nat}

theorem Layout.index (h : Layout r b c) (hc : c=0 ∨ c=1)
    (s : Nat) (hs : s<64) (own : bit (b.ours c) s=true) : b.pos (b.who s)=s := by
  apply h.indexed s hs
  rcases hc with rfl|rfl
  · exact Nat.lt_trans ((h.colorW s hs).mp own) (by decide)
  · exact ((h.colorB s hs).mp own).2

theorem Layout.capt (h : Layout r b c)
    (a t : Nat) (ht : t<64) (free : bit (b.ours c) t=false) :
    ∃ s, s<64 ∧ regCap b a t=b.who s ∧ bit (b.ours c) s=false := by
  unfold regCap
  split
  · rename_i e
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2
    subst t
    exact ⟨_,Nat.xor_lt_two_pow (n:=6) ht (by decide),rfl,h.epPawn ht⟩
  · exact ⟨_,ht,rfl,free⟩

theorem Layout.whiteShape {m : Move} (h : Layout r b c)
    (issue : Issued r.g b c m) (hc : c=0) (no : m.castle=32) : WhiteShape b m := by
  subst c
  cases issue with
  | normal a t p ha ht own free _ _ _ _ =>
    obtain ⟨s,hs,eq,empty⟩ := h.capt a t ht free
    have src := h.index (.inl rfl) a ha own
    refine ⟨h.shape,(h.colorW a ha).mp own,src.symm ▸ ha,ht,free,?_,?_,rfl⟩
    · change 16≤regCap b a t
      rw [eq]
      exact Nat.le_of_not_lt fun low => Bool.noConfusion ((h.colorW s hs).mpr low |>.symm.trans empty)
    · change regCap b a t<32 → b.pos (regCap b a t)<64
      rw [eq]
      intro taken
      rw [h.indexed _ hs taken]
      exact hs
  | fortify j side _ _ =>
    rcases side with rfl|rfl <;> simp [longMove,rookId] at no

theorem Layout.blackShape {m : Move} (h : Layout r b c)
    (issue : Issued r.g b c m) (hc : c=1) : BlackShape b m := by
  subst c
  cases issue with
  | normal a t p ha ht own free _ _ _ _ =>
    obtain ⟨s,hs,eq,empty⟩ := h.capt a t ht free
    have src := h.index (.inr rfl) a ha own
    obtain ⟨low,high⟩ := (h.colorB a ha).mp own
    refine ⟨h.shape,low,high,src.symm ▸ ha,ht,?_,by intro no; exact (Nat.lt_irrefl 32 no).elim⟩
    change regCap b a t<32 → regCap b a t<16 ∧ b.pos (regCap b a t)<64
    rw [eq]
    intro taken
    rw [h.indexed _ hs taken]
    refine ⟨?_,hs⟩
    by_cases low : b.who s<16
    · exact low
    have no := (h.colorB s hs).mpr ⟨by omega,taken⟩
    exact Bool.noConfusion (no.symm.trans empty)
  | fortify j side allowed safe =>
    obtain ⟨ht,_,rook,rt⟩ := h.castle j side allowed safe
    refine ⟨h.shape,by change 16≤20;decide,by change 20<32;decide,h.royal,ht,by intro no; exact (Nat.lt_irrefl 32 no).elim,?_⟩
    intro _
    exact ⟨by change 16 ≤ 7*j+16*1;omega,rook,rt⟩

theorem Layout.fields (h : Layout r b c) (hc : c=0 ∨ c=1) : BoardFields r b c := by
  refine ⟨h.white,h.index hc,h.epEmpty,h.king,?_,?_⟩
  · intro j hj flag safe
    obtain ⟨t,w,_⟩ := h.castle j hj flag safe
    exact ⟨t,w⟩
  · intro m issued
    refine ⟨fun zero no => (h.whiteShape issued zero no).slide _,
      fun one => (h.blackShape issued one).others,?_,fun _ _ ok => unbroken ok⟩
    intro one hit
    have d := h.blackShape issued one
    exact ⟨(d.victim hit).1,(d.victim hit).2,d.dead hit⟩

theorem Reached.color {opt : Run} {x y : Frame} (hy : Reached opt x y)
    (hc : x.c=0 ∨ x.c=1) : y.c=0 ∨ y.c=1 := by
  induction hy with
  | start => exact hc
  | next prev issued ok _ =>
    rw [(turn_next ok).1]
    omega

def Maintained (opt : Run) (x : Frame) :=
  ∀ y, Reached opt x y → Layout opt.r y.b y.c

theorem go_eq {opt : Run} {x : Frame} (hr : RowMask opt.r)
    (h : Maintained opt x) (hc : x.c=0 ∨ x.c=1) (fuel : Nat) (s : Acc) (hs : s.status=0) :
    go opt fuel x.b x.c x.w x.a x.depth x.pending x.dom x.slack
      (need opt.r x.b x.pending) (victimsAt opt.r x.b) (forcedAt opt.r x.b) s =
    BitSearch.go opt fuel x.b x.c x.w x.a x.depth x.pending x.dom x.slack s :=
  recurse opt x hr (fun y hy => (h y hy).fields (hy.color hc)) fuel x .start hc s hs

#print axioms go_eq
end BitSearch.Fast
