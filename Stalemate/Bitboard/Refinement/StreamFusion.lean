import Stalemate.Bitboard.Refinement.ScanFold
namespace BitSearch.Fast
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
def candid (b : Board) (g : Geo) (c : Nat) (occ take : U) (a : Nat) :=
  let k := b.kind (b.who a)
  if k==5 then (g.go[(5+c)*64+a]! &&& (~~~occ)) ||| (g.take[c*64+a]! &&& take)
  else g.go[k*64+a]!

theorem fire_walk (fn : VisitMove) (b : Board) (g : Geo) (c : Nat)
    (occ take allowed : U) (a : Nat) (s : Acc) (ok : s.status=0) (keep : Bool) :
    (if keep then fireAt fn b g c occ take allowed a s else s) =
      guardedFold (aim fn b g occ (b.who a) (b.kind (b.who a)) a)
        (if keep then candid b g c occ take a &&& allowed else 0) s := by
  cases keep
  · simp only [guardedFold,Bool.false_eq_true,if_false]
    rw [walk_succ]; simp
  · simp only [guardedFold,if_true,←targets_walk,live,ok,bne_self_eq_false,Bool.false_eq_true,if_false]
    rfl

def regCap (b : Board) (a t : Nat) :=
  b.who (if b.kind (b.who a)==5 && t==b.ep then t ^^^ 8 else t)

def RegularEq (f g : VisitMove) (b : Board) (geo : Geo) (c : Nat) (occ take src dst sx dx : U) :=
  ∀ a t, a<64 → t<64 → bit (b.ours c) a=true → bit src a=true →
    bit (b.ours c) t=false → bit dst t=true →
    bit b.ki t=false → bit (candid b geo c occ take a) t=true →
    ¬ (geo.between[a*64+t]! &&& occ != 0)=true →
    ∀ p, (if b.kind (b.who a)==5 && (t<8 || t≥56) then p ∈ [3,0,2,1] else p=6) → ∀ s : Acc, s.status=0 →
      (if bit sx a && bit dx t then f (b.who a) (b.kind (b.who a)) a t
        (regCap b a t) p 32 s else s) =
        g (b.who a) (b.kind (b.who a)) a t (regCap b a t) p 32 s

theorem compare_targets (f g : VisitMove) (b : Board) (geo : Geo) (c : Nat)
    (occ take src dst sx dx : U) (a : Nat) (ha : a<64)
    (own : bit (b.ours c) a=true) (valid : bit src a=true)
    (h : RegularEq f g b geo c occ take src dst sx dx) (s : Acc) (ok : s.status=0) :
    (if bit sx a then fireAt f b geo c occ take ((dst &&& dx) &&& (~~~(b.ours c ||| b.ki))) a s else s) =
      fireAt g b geo c occ take (dst &&& (~~~(b.ours c ||| b.ki))) a s := by
  rw [fire_walk _ _ _ _ _ _ _ _ _ ok]
  have e := fire_walk g b geo c occ take (dst &&& (~~~(b.ours c ||| b.ki))) a s ok true
  simp only [if_true] at e
  rw [e]
  apply fold_restrict
  intro t ht z hz
  have conv (x : U) : bit (if bit sx a then x else 0) t = (bit sx a && bit x t) := by
    cases bit sx a <;> simp [bit_z]
  simp only [conv,bit_and,bit_not _ ht,bit_or]
  by_cases orig : (bit (candid b geo c occ take a) t &&
      (bit dst t && !(bit (b.ours c) t || bit b.ki t))) = true
  · rw [if_pos orig]
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at orig
    obtain ⟨cc,dd,oo,kk⟩ := orig
    simp only [cc,dd,oo,kk,Bool.false_or,Bool.not_false,Bool.true_and,Bool.and_true]
    unfold aim
    by_cases bad : (geo.between[a*64+t]! &&& occ != 0)=true
    · simp only [if_pos bad,ite_self]
    rw [if_neg bad,if_neg bad]
    have hh := h a t ha ht own valid oo dd kk cc bad
    unfold callTarget
    dsimp only
    by_cases prom : (b.kind (b.who a)==5 && (t<8 || t≥56))=true
    · rw [if_pos prom,if_pos prom]
      apply promote_compare _ _ _ _ _ _ _ _ _ hz
      exact fun p hp => hh p (by rw [if_pos prom];exact hp)
    · rw [if_neg prom,if_neg prom]
      exact hh _ (by rw [if_neg prom]) _ hz
  · rw [if_neg orig]
    rw [if_neg]
    intro extra
    simp only [Bool.and_eq_true] at extra orig
    exact orig ⟨extra.2.1,extra.2.2.1.1,extra.2.2.2⟩

theorem compare_sources (f g : VisitMove) (b : Board) (geo : Geo) (c : Nat)
    (occ take src dst sx dx : U)
    (h : RegularEq f g b geo c occ take src dst sx dx) (s : Acc) (ok : s.status=0) :
    sources f b geo c occ take ((dst &&& dx) &&& (~~~(b.ours c ||| b.ki)))
      64 (b.ours c &&& (src &&& sx)) s =
    sources g b geo c occ take (dst &&& (~~~(b.ours c ||| b.ki))) 64 (b.ours c &&& src) s := by
  have e (fn : VisitMove) (allowed mask : U) :
      sources fn b geo c occ take allowed 64 mask s =
      guardedFold (fireAt fn b geo c occ take allowed) mask s := by
    rw [guardedFold,←sources_walk,live,if_neg (by simp [ok])]
  rw [e,e]
  apply fold_restrict
  intro a ha z hz
  simp only [bit_and]
  by_cases own : bit (b.ours c) a=true
  · by_cases valid : bit src a=true
    · simp only [own,valid,Bool.true_and,if_true]
      exact compare_targets f g b geo c occ take src dst sx dx a ha own valid h z hz
    · simp [valid]
  · simp [own]
#print axioms compare_sources
end BitSearch.Fast
