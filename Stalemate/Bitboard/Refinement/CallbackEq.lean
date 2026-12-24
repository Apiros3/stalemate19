import Stalemate.Constructive.Bits
import Stalemate.Bitboard.Refinement.FieldInvariant
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 950000

def original (lower : Worker) (opt : Run) (x : Frame) (ex sp : Nat) (m : Move) (s : Acc) :=
  choose opt x ex sp m s (fun y => y.apply lower s)

def Along (fn : Recurse) (lower : Worker) (opt : Run) (x : Frame) (ex sp : Nat) :=
  ∀ m, Issued opt.r.g x.b x.c m → ∀ y, attempt opt x ex sp m=some y →
    ∀ s : Acc, s.status=0 → canonical fn opt.r y.b y.pending y.dom y.slack s = y.apply lower s

theorem at_move {fn : Recurse} {lower : Worker} {opt : Run} {x : Frame} {ex sp : Nat}
    (hc : x.c=0 ∨ x.c=1) (hr : RowMask opt.r) (inv : BoardFields opt.r x.b x.c)
    (ih : Along fn lower opt x ex sp)
    (m : Move) (h : Issued opt.r.g x.b x.c m) (s : Acc) (hs : s.status=0) :
    callback (optimized fn opt x ex sp) x.b m s = original lower opt x ex sp m s := by
  have eff := inv.applied _ h
  have e : callback (optimized fn opt x ex sp) x.b m s = compared fn opt x ex sp m s := by
    rcases hc with h0|h1
    · exact step_white _ _ _ _ _ _ _ h0 hr inv.proper eff
    · exact step_black _ _ _ _ _ _ _ h1 hr inv.proper eff
  rw [e,compared,original]
  have eval (f : Frame → Acc) :
      choose opt x ex sp m s f = (attempt opt x ex sp m).elim s f :=
    (choose_natural opt x ex sp m none some (fun z => z.elim s f)).symm
  rw [eval,eval]
  cases a : attempt opt x ex sp m with
  | none => rfl
  | some y => exact ih m h y a s hs

theorem regular_compare {fn : Recurse} {lower : Worker} {opt : Run} {x : Frame} {ex sp : Nat}
    (hc : x.c=0 ∨ x.c=1) (hr : RowMask opt.r) (inv : BoardFields opt.r x.b x.c)
    (ih : Along fn lower opt x ex sp) (src dst : U) :
    RegularEq (optimized fn opt x ex sp) (liftMove (original lower opt x ex sp))
      x.b opt.r.g x.c (x.b.ours x.c ||| x.b.ours (1-x.c)) (x.b.ours (1-x.c) ||| x.b.epBit)
      src dst (extraSrc x.c x.pending ex sp (victimsAt opt.r x.b))
        (extraDst x.c x.b (victimsAt opt.r x.b)) := by
  intro a t ha ht own _ free d king possible clear p pr s hs
  let m : Move := ⟨x.b.who a,t,regCap x.b a t,p,32⟩
  have hm : Issued opt.r.g x.b x.c m := .normal a t p ha ht own free king possible clear pr
  have eq := at_move hc hr inv ih m hm s hs
  have pos := inv.source a ha own
  simp only [callback,m,pos] at eq
  simp only [eq,liftMove]
  split
  · rfl
  rename_i drop
  have tag := tags hr inv.proper.toLocations
  rcases hc with h0|h1
  · simp only [extraSrc,extraDst,h0,beq_self_eq_true,show (0==1)=false by decide,
      Bool.false_eq_true,if_false,Bool.true_and,bit_not _ ht,bit_z,Bool.not_false,Bool.and_true] at drop
    by_cases active : (sp==0 && !x.pending && ex != 0)=true
    · rw [if_pos active] at drop
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at active
      obtain ⟨⟨rfl,np⟩,_⟩ := active
      have white : bit x.b.w a=true := by simpa [Board.ours,h0] using own
      have pos' : x.b.pos m.id=a := pos
      exact (white_prefilter (m:=m) (ex:=ex) h0 np tag (by rw [pos'];exact ha)
        (by rw [pos'];exact white) (by rw [pos'])
        (by rw [pos'];simpa using drop) s (fun y => y.apply lower s)).symm
    · simp only [if_neg active,bit_not _ ha,bit_z,Bool.not_false,not_true_eq_false] at drop
  · simp only [extraSrc,extraDst,h1,beq_self_eq_true,show (1==0)=false by decide,
      Bool.false_and,Bool.false_eq_true,if_false,if_true,bit_not _ ha,bit_z,
      Bool.not_false,Bool.true_and] at drop
    have capture : bit x.b.w m.dst=true → x.b.who m.dst=m.cap := by
      intro wt
      change bit x.b.w t=true at wt
      have ne : t≠x.b.ep := by
        intro e
        subst t
        rw [inv.ep ht] at wt
        contradiction
      simp [m,regCap,ne]
    exact (black_prefilter (m:=m) (ex:=ex) h1 tag
      (fun a ha w => (inv.proper.back a ha w).1) ht capture d
      (by change bit _ t = false;rw [bit_and,d,Bool.true_and];simpa using drop)
      s (fun y => y.apply lower s) sp).symm

theorem castleAt_if (fn : VisitMove) (b : Board) (geo : Geo) (c : Nat) (src dst : U)
    (j : Nat) (s : Acc) :
    castleAt fn b geo c src dst j s =
      if castleFlag b c j then s else if castleSafe b geo c j then
        if disabled b c src then s else
        if dst &&& sq (kingEnd b c j) != 0 then
          fn (kingId c) 4 (b.pos (kingId c)) (kingEnd b c j) 32 6 (rookId c j) s
        else s
      else s := by
  unfold castleAt castle castleFlag castleSafe kingId kingEnd rookId
  simp only [kingId,Bool.and_assoc]
  generalize disabled b c src = z
  generalize (b.flags &&& _ == 0) = flag
  generalize (dst &&& _ != 0) = land
  by_cases h : z=true <;> by_cases f : flag=true <;> by_cases d : land=true <;> simp [h,f,d]

theorem castle_compare {fn : Recurse} {lower : Worker} {opt : Run} {x : Frame} {ex sp : Nat}
    (hc : x.c=0 ∨ x.c=1) (hr : RowMask opt.r) (inv : BoardFields opt.r x.b x.c)
    (ih : Along fn lower opt x ex sp) (src dst : U) :
    CastleEq (optimized fn opt x ex sp) (liftMove (original lower opt x ex sp))
      x.b opt.r.g x.c src dst (extraSrc x.c x.pending ex sp (victimsAt opt.r x.b))
        (extraDst x.c x.b (victimsAt opt.r x.b)) := by
  intro j hj s hs
  rw [castleAt_if,castleAt_if]
  cases flag : castleFlag x.b x.c j
  case true => rfl
  cases safe : castleSafe x.b opt.r.g x.c j
  case false => rfl
  let m := longMove x.b x.c j
  have move := at_move hc hr inv ih m (.fortify j hj flag safe) s hs
  simp only [callback,m,longMove,inv.king] at move
  obtain ⟨ht,blank⟩ := inv.cast j hj flag safe
  have keep : bit (extraDst x.c x.b (victimsAt opt.r x.b)) (kingEnd x.b x.c j)=true := by
    unfold extraDst
    split
    · rename_i black
      simp only [bit_or,bit_not _ ht,blank (beq_iff_eq.mp black),Bool.not_false,Bool.true_or]
    · simp only [bit_not _ ht,bit_z,Bool.not_false]
  have dstEq (v : U) : (v &&& sq (kingEnd x.b x.c j) != 0)=true ↔
      bit v (kingEnd x.b x.c j)=true := by rw [bne_iff_ne,has_bit ht]
  simp only [move,liftMove,if_false,Bool.false_eq_true,if_true,dstEq,bit_and,keep,Bool.and_true]
  have all (v : U) : v &&& (~~~0) = v := UInt64.finite_and_neg_one
  unfold extraSrc
  split
  · rename_i drop
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at drop
    have h0 := drop.1.1.1
    have np := drop.1.2
    have castle : rookId x.c j ≠ 32 := by
      unfold rookId
      rcases hj with rfl|rfl <;> omega
    have reject : original lower opt x ex sp m s = s := by
      unfold original
      cases x
      simp only at h0 np castle
      simp only [m,longMove,choose,Id.run,Id.bind_eq,Id.pure_eq,h0,np,beq_self_eq_true,
        Bool.not_false,Bool.true_or,if_true,bne_iff_ne]
      rw [h0] at castle
      rw [if_pos castle]
    unfold m longMove at reject
    simp only [reject,ite_self]
  · rw [all]

#print axioms regular_compare
#print axioms castle_compare
end BitSearch.Fast
