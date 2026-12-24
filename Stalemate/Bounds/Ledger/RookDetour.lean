import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Ledger.LongDetour

/-! On the back rank an original rook cannot cross an unmoved officer.
    A rook returning from a different rank on a different file needs
    three moves from its reference square. The reference changes exactly
    when that same rook is relocated by castling. -/
namespace Chess.Ledger
open Kind

variable {roof : Nat} {p q : Pos} {m : Move} {l out : Labels} {k z : Kind}
    {mode : Option Bool} {ms : List Move} {i j x : Nat}

def RookDetour (mode : Option Bool) (p : Pos) (l : Labels) : Prop :=
  ∀ i x j z, (i=0 ∨ i=7) → j ≠ 0 → j ≠ 4 → j ≠ 7 →
    p.board (x,0) = some (white,rook) → (l (x,0)).origin=(i,0) →
    p.board (j,0) = some (white,z) → (l (j,0)).origin=(j,0) →
    mid (refSquare mode (i,0)).1 x j →
    3 ≤ (l (x,0)).paid ∨ 2 ≤ (l (j,0)).paid

private theorem zero_step {s t : Sq} (w : Walk k s t 0) : t=s := by cases w; rfl

private theorem one_rook {s t : Sq} {n : Nat}
    (w : Walk rook s t n) (low : n ≤ 1) : s.1=t.1 ∨ s.2=t.2 := by
  cases w with
  | initial => exact .inl rfl
  | @last u t' r last step =>
    have z : r=0 := by arith
    subst r
    have eq := zero_step last
    subst u
    have att := step.2.2.2
    simp only [attacks,Bool.and_eq_true,orth,decide_eq_true_eq] at att
    exact att.2.1

private theorem still_there (shared : Shared mode p l) (clean : Pristine p l)
    (ok : allowed p k m=true) (a : j ≠ 0) (b : j ≠ 4) (c : j ≠ 7)
    (occ : (after p k m).board (j,0)=some (white,z))
    (home : (record roof p l k m (j,0)).origin=(j,0))
    (low : (record roof p l k m (j,0)).paid < 2) :
    p.board (j,0)=some (white,z) ∧ record roof p l k m (j,0)=l (j,0) := by
  rcases occupied_record (roof:=roof) (l:=l) ok occ with
    ⟨old,_,_,tag⟩ | ⟨dst,eq,tag⟩ | ⟨castle,_,eq,tag⟩
  · exact ⟨old,tag⟩
  · rw [tag] at home low
    have side : p.turn=white := (congrArg Prod.fst eq).symm
    simp only [Label.add] at home low
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
    have src := ok.1.1.1.1.2
    have ne : m.src ≠ (j,0) := by
      intro e
      have land := ok.1.1.1.2
      simp [canLand,←dst,←e,src] at land
    rw [side] at src
    obtain ⟨n,w,cost⟩ := shared _ _ src (by rw [home])
    have nzero : n=0 := by arith
    subst n
    have returnEq := zero_step w
    rw [home] at returnEq
    have same : refSquare mode (j,0) = (j,0) := by
      cases mode with
      | none => rfl
      | some sh => cases sh <;> simp [refSquare,corner,white,back,a,b,c]
    exact (ne (returnEq.trans same)).elim
  · have side : p.turn=white := (congrArg Prod.fst eq).symm
    rw [tag,side,(castle_unmoved clean ok side castle).2] at home
    cases e : short m <;> simp [Label.add,birth,corner,e] at home <;> arith

private theorem rook_line (ok : allowed p rook m = true) :
    (m.src.1 = m.dst.1 ∨ m.src.2 = m.dst.2) ∧ clear p.board m.src m.dst = true := by
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  have att : attacks p.board p.turn rook m.src m.dst = true := by
    simpa [pseudo,isCastle] using ps
  simp only [attacks,Bool.and_eq_true,orth,decide_eq_true_eq] at att
  exact att.2

private theorem ref_rank : (refSquare mode (i,0)).2=0 := by
  cases mode with
  | none => rfl
  | some sh => simp [refSquare]; split <;> simp [transit,back,white]; split <;> rfl

/-- With at most two moves overall, the last rook move crossing an
    officer either requires an earlier crossing or a clear horizontal
    segment through the occupied square. -/
private theorem rook_step_cross (good : Valid roof p.board l) (shared : Shared mode p l)
    (prev : RookDetour mode p l) (ok : allowed p rook m = true)
    (ends : i=0 ∨ i=7) (a : j ≠ 0) (b : j ≠ 4) (c : j ≠ 7)
    (src : p.board m.src = some (white,rook)) (orig : (l m.src).origin=(i,0))
    (dst : (x,0)=m.dst)
    (old : p.board (j,0)=some (white,z)) (home : (l (j,0)).origin=(j,0))
    (low : (l (j,0)).paid < 2) (cross : mid (refSquare mode (i,0)).1 x j) :
    2 ≤ (l m.src).paid := by
  by_cases heavy : 2 ≤ (l m.src).paid
  · exact heavy
  obtain ⟨n,w,cost⟩ := shared _ _ src (by rw [orig])
  rw [orig] at w
  have first := one_rook w (by arith)
  obtain ⟨straight,clearPath⟩ := rook_line ok
  rw [←dst] at straight clearPath
  have rank : m.src.2=0 := by
    rw [ref_rank] at first
    change m.src.1=x ∨ m.src.2=0 at straight
    unfold mid at cross
    arith
  have sq : m.src=(m.src.1,0) := Prod.ext rfl rank
  have diff : m.src.1≠j := by
    intro tie
    have eq : m.src=(j,0) := Prod.ext tie rank
    rw [eq,home] at orig
    simp at orig; arith
  have passed : ¬ mid m.src.1 x j := by
    intro bad
    have mem := (officer_journey (good.path _ _ old) (by rw [home])).1
    rw [home] at mem
    have crosses : between m.src (x,0) (j,0)=true :=
      decide_eq_true (.inr (.inl ⟨rank,rank.symm,bad⟩))
    have empty := (clear_iff ..).mp clearPath _ mem crosses
    rw [old] at empty; contradiction
  have earlier : mid (refSquare mode (i,0)).1 m.src.1 j := by
    unfold mid at cross passed ⊢
    arith
  have costly := prev i m.src.1 j z ends a b c (by rw [←sq]; exact src)
      (by rw [←sq]; exact orig) old home earlier
  rw [←sq] at costly
  arith

private theorem same_ref (good : Valid roof p.board l) (clean : Pristine p l)
    (share : Shared mode p l) (ok : allowed p k m=true) (ends : i=0 ∨ i=7)
    (old : p.board (x,0) = some (white,rook))
    (origin : (l (x,0)).origin=(i,0))
    (nc : isCastle k m=true → (x,0) ≠ corner p.turn (short m)) :
    refSquare (advanceCastle mode p k m) (i,0) = refSquare mode (i,0) := by
  unfold advanceCastle
  split
  · next hit =>
    obtain ⟨side,castle⟩ := hit
    obtain ⟨fresh,_,untouched⟩ := before_castle clean share ok side castle
    have prior := (castle_info ok castle).2.2.2.1
    rw [side] at prior nc
    have ne : (i,0) ≠ corner white (short m) := by
      intro e
      apply nc castle
      exact good.distinct _ _ _ _ old prior (by rw [origin,untouched]; exact e)
    simp [refSquare,fresh,ne,show i ≠ 4 by arith]
  · rfl

theorem rook_detour_step (good : Valid roof p.board l) (clean : Pristine p l)
    (share : Shared mode p l) (prev : RookDetour mode p l) (ok : allowed p k m=true) :
    RookDetour (advanceCastle mode p k m) (after p k m) (record roof p l k m) := by
  intro i x j z ends a b c here origin still home cross
  by_cases costly : 2 ≤ (record roof p l k m (j,0)).paid
  · exact .inr costly
  obtain ⟨old,tag⟩ := still_there share clean ok a b c still home (by arith)
  rw [tag] at home costly ⊢
  rcases occupied_record (roof:=roof) (l:=l) ok here with
    ⟨rookWas,_,nc,label⟩ | ⟨dst,u,label⟩ | ⟨castle,transitEq,u,label⟩
  · rw [label] at origin ⊢
    rw [same_ref good clean share ok ends rookWas origin nc] at cross
    exact prev i x j z ends a b c rookWas origin old home cross
  · rw [label] at origin ⊢
    have side : p.turn=white := (congrArg Prod.fst u).symm
    have src : p.board m.src=some (white,k) := by
      rw [←side]
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ok.1.1.1.1.2
    change (l m.src).origin=(i,0) at origin
    have eq : k=rook := by
      have fromHome := (officer_journey (good.path _ _ src) (by rw [origin])).2.1
      simpa [origin,baseKind,ends] using fromHome
    subst k
    simp only [advanceCastle,show isCastle rook m=false by simp [isCastle],
      Bool.false_eq_true,and_false,if_false] at cross
    have paid := rook_step_cross good share prev ok ends a b c src origin dst old home
      (by arith) cross
    left; simp only [Label.add]; arith
  · have side : p.turn=white := (congrArg Prod.fst u).symm
    rw [label,side,(castle_unmoved clean ok side castle).2] at origin
    change corner white (short m) = (i,0) at origin
    rw [side] at transitEq
    have eq : refSquare (advanceCastle mode p k m) (i,0) = (x,0) := by
      rw [←origin,transitEq]
      simp only [advanceCastle,if_pos (And.intro side castle)]
      cases short m <;> rfl
    rw [eq] at cross
    simp [mid] at cross
    arith

theorem Trace.shared_detours (run : Trace roof p l ms q out)
    (good : Valid roof p.board l) (clean : Pristine p l) (share : Shared mode p l)
    (long : Detour mode p l) (route : RookDetour mode p l) :
    ∃ final, Shared final q out ∧ Detour final q out ∧ RookDetour final q out := by
  induction run generalizing mode with
  | nil => exact ⟨mode,share,long,route⟩
  | cons ok _ ih =>
    exact ih (valid_step good ok) (pristine_step clean ok) (shared_step good clean share ok)
      (detour_step share long ok) (rook_detour_step good clean share route ok)

/-- Both tests in the terminal detour branch, with one
    shared mode for all original officers and both detour bounds. -/
theorem Trace.from_start_detours (run : Trace roof p birth ms q out)
    (first : p=start ∨ p=darkStart) :
    ∃ mode, Shared mode q out ∧ Detour mode q out ∧ RookDetour mode q out := by
  have clean : Pristine p birth := by rcases first with rfl|rfl <;> exact pristine_start
  have share : Shared none p birth := by rcases first with rfl|rfl <;> exact shared_start
  have good : Valid roof p.board birth := by rcases first with rfl|rfl <;> exact initial_valid _
  apply run.shared_detours good clean share (by intro h; contradiction)
  intro i x j z ends a b c here origin still home cross
  have e : x=i := congrArg Prod.fst origin
  simp [mid,refSquare] at cross
  arith

#print axioms Trace.from_start_detours
end Chess.Ledger
