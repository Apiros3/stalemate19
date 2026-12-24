import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Chess.MirrorDef

namespace Chess
open Kind

@[simp] theorem flip_twice (y : Nat) : flipRank (flipRank y) = y := by
  unfold flipRank
  split <;> first | rfl | (split <;> omega)

@[simp] theorem mirror_twice (a : Sq) : mirrorSq (mirrorSq a) = a := by
  simp [mirrorSq]

@[simp] theorem mirror_inj {a b : Sq} : mirrorSq a = mirrorSq b ↔ a=b :=
  ⟨fun h => by simpa using congrArg mirrorSq h,fun h => by rw [h]⟩

@[simp] theorem mirror_mem (a : Sq) : mirrorSq a ∈ squares ↔ a ∈ squares := by
  simp only [mem_squares,mirrorSq,flipRank]
  split <;> constructor <;> intro h <;> exact ⟨h.1, by omega⟩

@[simp] theorem mirror_man_twice (x : Man) : mirrorMan (mirrorMan x) = x := by
  simp [mirrorMan]

@[simp] theorem mirror_map_twice (x : Option Man) :
    (x.map mirrorMan).map mirrorMan = x := by
  cases x <;> simp

@[simp] theorem mirror_board_twice (b : Board) : mirrorBoard (mirrorBoard b) = b := by
  funext s
  change ((b (mirrorSq (mirrorSq s))).map mirrorMan).map mirrorMan = _
  rw [mirror_twice,mirror_map_twice]

@[simp] theorem mirror_involutive (p : Pos) : mirror (mirror p) = p := by
  cases p with
  | mk b c k r ep =>
    cases ep <;> simp [mirror]

@[simp] theorem mirror_board (b : Board) (s : Sq) :
    mirrorBoard b (mirrorSq s) = (b s).map mirrorMan := by
  simp [mirrorBoard]

@[simp] theorem mapped_piece {x : Option Man} {c : Side} {k : Kind} :
    x.map mirrorMan = some (!c,k) ↔ x = some (c,k) := by
  cases x with
  | none => simp
  | some y => rcases y with ⟨d,z⟩; simp [mirrorMan]

private theorem mirrored_between {s t u : Sq} (hs : s ∈ squares)
    (ht : t ∈ squares) (hu : u ∈ squares) :
    between (mirrorSq s) (mirrorSq t) (mirrorSq u) = between s t u := by
  simp only [mem_squares] at hs ht hu
  rw [Bool.eq_iff_iff]
  simp only [between,mirrorSq,flipRank,if_pos hs.2,if_pos ht.2,if_pos hu.2,
    decide_eq_true_eq,mid]
  conv => lhs; rhs; rhs; rw [or_comm]
  apply or_congr
  · arith
  apply or_congr
  · arith
  apply or_congr <;> arith

private theorem mirrored_clear {s t : Sq} (b : Board) (hs : s ∈ squares)
    (ht : t ∈ squares) : clear (mirrorBoard b) (mirrorSq s) (mirrorSq t) = clear b s t := by
  rw [Bool.eq_iff_iff,clear_iff,clear_iff]
  constructor
  · intro c u hu seg
    have z := c (mirrorSq u) ((mirror_mem u).mpr hu) (by rw [mirrored_between hs ht hu,seg])
    simpa using z
  · intro c u hu seg
    have h := (mirror_mem u).mpr hu
    have line : between s t (mirrorSq u) = true := by
      rw [← mirrored_between hs ht h,mirror_twice]
      exact seg
    simp [mirrorBoard,c _ h line]

private theorem mirrored_next {s t : Nat} (c : Side) (hs : s<8) (ht : t<8) :
    nextRank (!c) (flipRank s) (flipRank t) = nextRank c s t := by
  cases c <;> simp [nextRank,flipRank,hs,ht] <;> arith

private theorem mirrored_two {s t : Nat} (hs : s<8) (ht : t<8) :
    two (flipRank s) (flipRank t) = two s t := by
  rw [Bool.eq_iff_iff]
  simp [two,flipRank,hs,ht]
  arith

private theorem mirrored_attacks {s t : Sq} (b : Board) (c : Side) (k : Kind)
    (hs : s ∈ squares) (ht : t ∈ squares) :
    attacks (mirrorBoard b) (!c) k (mirrorSq s) (mirrorSq t) = attacks b c k s t := by
  have cl := mirrored_clear b hs ht
  simp only [mem_squares] at hs ht
  have nx := mirrored_next c hs.2 ht.2
  have tw := mirrored_two hs.2 ht.2
  have on : one (flipRank s.2) (flipRank t.2) = one s.2 t.2 := by
    rw [Bool.eq_iff_iff]
    simp [one,flipRank,hs.2,ht.2]
    arith
  have eq : (flipRank s.2 = flipRank t.2) ↔ s.2=t.2 := by
    simp [flipRank,hs.2,ht.2]
    arith
  have dg : diag (mirrorSq s) (mirrorSq t) = diag s t := by
    rw [Bool.eq_iff_iff]
    simp [diag,mirrorSq,flipRank,hs.2,ht.2]; arith
  have ort : orth (mirrorSq s) (mirrorSq t) = orth s t := by
    simp [orth,mirrorSq,eq]
  cases k <;> simp only [attacks,ne_eq,mirror_inj,cl,dg,ort] <;>
    simp [mirrorSq,near,on,tw,nx,eq]

private theorem mirror_attacked_forward {b : Board} {c : Side} {t : Sq} (ht : t ∈ squares)
    (hit : attacked b c t = true) :
    attacked (mirrorBoard b) (!c) (mirrorSq t) = true := by
  obtain ⟨a,ha,d,k,occ,enemy,step⟩ := (attack_iff ..).mp hit
  refine (attack_iff ..).mpr ⟨mirrorSq a,(mirror_mem _).mpr ha,!d,k,?_,?_,?_⟩
  · rw [mirror_board,mapped_piece]; exact occ
  · simpa
  · rwa [mirrored_attacks b d k ha ht]

theorem mirror_attacked {s : Sq} (b : Board) (c : Side) (hs : s ∈ squares) :
    attacked (mirrorBoard b) (!c) (mirrorSq s) = attacked b c s := by
  rw [Bool.eq_iff_iff]
  exact ⟨fun h => by simpa using mirror_attacked_forward ((mirror_mem _).mpr hs) h,
    mirror_attacked_forward hs⟩

@[simp] private theorem mirror_back (c : Side) : back (!c) = flipRank (back c) := by
  cases c <;> rfl
@[simp] private theorem mirror_home (c : Side) : home (!c) = flipRank (home c) := by
  cases c <;> rfl
@[simp] private theorem mirror_front (c : Side) : front (!c) = flipRank (front c) := by
  cases c <;> rfl

private theorem mir_transit (c sh : Bool) :
    transit (!c) sh = mirrorSq (transit c sh) := by simp [transit,mirrorSq]
private theorem mir_corner (c sh : Bool) :
    corner (!c) sh = mirrorSq (corner c sh) := by simp [corner,mirrorSq]

@[simp] private theorem mir_flip_eq {x y : Nat} : flipRank x = flipRank y ↔ x=y :=
  ⟨fun h => by simpa using congrArg flipRank h,fun h => by rw [h]⟩

private theorem mir_shift (b : Board) (s t : Sq) (c : Side) (k : Kind) :
    shift (mirrorBoard b) (mirrorSq s) (mirrorSq t) (!c,k) =
      mirrorBoard (shift b s t (c,k)) := by
  funext a
  suffices ∀ u, shift (mirrorBoard b) (mirrorSq s) (mirrorSq t) (!c,k) (mirrorSq u) =
    mirrorBoard (shift b s t (c,k)) (mirrorSq u) by simpa using this (mirrorSq a)
  intro u
  simp only [mirror_board,shift,mirror_inj]
  split <;> first | rfl | (split <;> rfl)

private theorem mirror_check {p : Pos} (bounds : ∀ c, p.royal c ∈ squares) :
    inCheck (mirror p) = inCheck p := by
  simp [inCheck,mirror,mirror_attacked p.board p.turn (bounds p.turn)]

private theorem mirror_take (p : Pos) (k : Kind) (m : Move) :
    takeEP (mirror p) k (mirrorMove m) = takeEP p k m := by
  have ep : p.ep.map mirrorSq = some (mirrorSq m.dst) ↔ p.ep = some m.dst := by
    cases p.ep <;> simp
  have e : (if !p.turn then 4 else 3 : Nat) = flipRank (if p.turn then 4 else 3) := by
    cases p.turn <;> rfl
  simp only [takeEP,mirror,mirrorMove,ep,e,mirror_board,Option.map_eq_none']
  simp [mirrorSq]

private theorem mirror_prom (c : Side) (k : Kind) (t : Sq) :
    promotes (!c) k (mirrorSq t) = promotes c k t := by
  unfold promotes
  rw [mirror_back (!c)]
  simp only [mirrorSq,mir_flip_eq]

private theorem mirror_pawn (p : Pos) (m : Move) (hs : m.src ∈ squares) (ht : m.dst ∈ squares) :
    pawnOK (mirror p) (mirrorMove m) = pawnOK p m := by
  have x := ((mem_squares _).mp hs).2
  have y := ((mem_squares _).mp ht).2
  have f : front p.turn < 8 := by cases p.turn <;> decide
  have guard : mirrorBoard p.board ((mirrorSq m.dst).1, (mirrorSq m.src).2) =
      (p.board (m.dst.1,m.src.2)).map mirrorMan :=
    mirror_board _ (m.dst.1,m.src.2)
  have frontS : mirrorBoard p.board ((mirrorSq m.src).1,front (!p.turn)) =
      (p.board (m.src.1,front p.turn)).map mirrorMan := by
    rw [mirror_front]; exact mirror_board _ (m.src.1,front p.turn)
  have same : (p.board (m.dst.1,m.src.2)).map mirrorMan = some (!(!p.turn),pawn) ↔
      p.board (m.dst.1,m.src.2) = some (!p.turn,pawn) := mapped_piece
  simp only [pawnOK,mirror_take]
  simp only [mirror,mirrorMove,frontS,guard,same,mirror_board]
  simp [mirrorSq,mirrored_next p.turn x y,mirrored_next p.turn f y]

private theorem mirror_castle (p : Pos) (m : Move) (hs : m.src ∈ squares)
    (bounds : ∀ c, p.royal c ∈ squares) :
    castleOK (mirror p) (mirrorMove m) = castleOK p m := by
  have cornerBound : corner p.turn (short m) ∈ squares := by
    rw [mem_squares]; cases p.turn <;> cases short m <;> decide
  have transitBound : transit p.turn (short m) ∈ squares := by
    rw [mem_squares]; cases p.turn <;> cases short m <;> decide
  have orient : short (mirrorMove m) = short m := rfl
  have coord (x : Nat) : (x,back (!p.turn)) = mirrorSq (x,back p.turn) := by
    simp [mirrorSq]
  simp only [castleOK,mirror_check bounds,orient]
  simp only [mirror,mirrorMove,mir_corner,mir_transit,coord,mirror_board,mirror_inj,
    mapped_piece,Bool.not_not,mirrored_clear _ hs cornerBound,mir_shift,
    mirror_attacked _ _ transitBound]

private theorem mirror_ps (p : Pos) (k : Kind) (m : Move)
    (hs : m.src ∈ squares) (ht : m.dst ∈ squares) (bounds : ∀ c, p.royal c ∈ squares) :
    pseudo (mirror p) k (mirrorMove m) = pseudo p k m := by
  have castle : isCastle k (mirrorMove m) = isCastle k m := rfl
  simp only [pseudo,mirror_pawn p m hs ht,castle,mirror_castle p m hs bounds]
  simp only [mirror,mirrorMove,mirrored_attacks _ _ k hs ht]

private theorem mirror_remove (b : Board) (s : Sq) :
    (fun u => if u=mirrorSq s then none else mirrorBoard b u) =
      mirrorBoard (fun u => if u=s then none else b u) := by
  funext a
  suffices ∀ t : Sq, (if mirrorSq t=mirrorSq s then none else mirrorBoard b (mirrorSq t)) =
      mirrorBoard (fun u => if u=s then none else b u) (mirrorSq t) by simpa using this (mirrorSq a)
  intro t
  simp only [mirror_inj,mirror_board]
  split <;> rfl

theorem mirror_after (p : Pos) (k : Kind) (m : Move) (hs : m.src ∈ squares)
    (ht : m.dst ∈ squares) : after (mirror p) k (mirrorMove m) = mirror (after p k m) := by
  have castle : isCastle k (mirrorMove m) = isCastle k m := rfl
  have orient : short (mirrorMove m) = short m := rfl
  have dbl : two (mirrorMove m).src.2 (mirrorMove m).dst.2 = two m.src.2 m.dst.2 :=
    mirrored_two ((mem_squares _).mp hs).2 ((mem_squares _).mp ht).2
  have coord : ((mirrorSq m.dst).1,(mirrorSq m.src).2) = mirrorSq (m.dst.1,m.src.2) := rfl
  have mv : (mirrorMove m).dst = mirrorSq m.dst := rfl
  have rv : (mirrorMove m).src = mirrorSq m.src := rfl
  have f : ((mirrorSq m.src).1,front (!p.turn)) = mirrorSq (m.src.1,front p.turn) :=
    by simp [mirrorSq]
  simp only [after,mirror_take,castle,orient,dbl]
  simp only [mirror,mv,rv,mirror_prom,mir_shift,mir_corner,mir_transit,coord,f]
  congr 1
  · split
    · rfl
    · split
      · exact mirror_remove _ _
      · rfl
  · funext c
    cases c <;> cases ht' : p.turn <;> by_cases hk : k = king <;> simp [hk]
  · funext c sh
    have cm : corner c sh = mirrorSq (corner (!c) sh) := by simp [mir_corner]
    have fromS : mirrorSq m.src = corner c sh ↔ m.src = corner (!c) sh :=
      by rw [cm,mirror_inj]
    have to' : mirrorSq m.dst = corner c sh ↔ m.dst = corner (!c) sh :=
      by rw [cm,mirror_inj]
    have color : (!p.turn) = c ↔ p.turn = !c := by cases p.turn <;> cases c <;> decide
    simp only [ne_eq,fromS,to',color,mir_corner]
  · split <;> rfl

theorem bound_after {p : Pos} {m : Move} (k : Kind)
    (ht : m.dst ∈ squares) (bounds : ∀ c, p.royal c ∈ squares) :
    ∀ c, (after p k m).royal c ∈ squares := by
  intro c
  simp only [after]
  split <;> first | exact ht | exact bounds c

private theorem mirror_land (p : Pos) (t : Sq) :
    canLand (mirror p) (mirrorSq t) = canLand p t := by
  simp only [canLand,mirror,mirror_board]
  cases p.board t with
  | none => rfl
  | some v => rcases v with ⟨d,z⟩; simp [mirrorMan]

private theorem mirror_allowed {p : Pos} {k : Kind} {m : Move}
    (bounds : ∀ c, p.royal c ∈ squares) (ok : allowed p k m = true) :
    allowed (mirror p) k (mirrorMove m) = true := by
  have g := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at g
  have hs := (mem_squares m.src).mpr g.1.1.1.1.1.1
  have ht := (mem_squares m.dst).mpr g.1.1.1.1.1.2
  have i : inside (mirrorMove m).src = true :=
    decide_eq_true ((mem_squares _).mp ((mirror_mem _).mpr hs))
  have j : inside (mirrorMove m).dst = true :=
    decide_eq_true ((mem_squares _).mp ((mirror_mem _).mpr ht))
  have lan : canLand (mirror p) (mirrorMove m).dst = canLand p m.dst := mirror_land p m.dst
  have chk := mirror_attacked (after p k m).board p.turn (bound_after k ht bounds p.turn)
  simp only [allowed,i,j,lan,mirror_ps p k m hs ht bounds,mirror_after p k m hs ht]
  simp only [mirror,mirrorMove,mirror_board,mirror_prom,Bool.not_not,chk,
    Bool.and_eq_true,decide_eq_true_eq,mapped_piece]
  exact ⟨⟨⟨⟨⟨⟨True.intro,True.intro⟩,g.1.1.1.1.2⟩,g.1.1.1.2⟩,g.1.1.2⟩,g.1.2⟩,g.2⟩

theorem mirror_step {p q : Pos} {m : Move} (step : move? p m = some q)
    (bounds : ∀ c, p.royal c ∈ squares) :
    move? (mirror p) (mirrorMove m) = some (mirror q) ∧ ∀ c, q.royal c ∈ squares := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  have g := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at g
  have hs := (mem_squares m.src).mpr g.1.1.1.1.1.1
  have ht := (mem_squares m.dst).mpr g.1.1.1.1.1.2
  exact ⟨step_iff.mpr ⟨k,mirror_allowed bounds ok,mirror_after p k m hs ht⟩,
    bound_after k ht bounds⟩

theorem mirror_play {p q : Pos} {ms : List Move} (run : play p ms = some q)
    (bounds : ∀ c, p.royal c ∈ squares) : play (mirror p) (ms.map mirrorMove) = some (mirror q) := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; rfl
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some s =>
      simp [step] at run
      obtain ⟨move,bnd⟩ := mirror_step step bounds
      simp only [List.map_cons,play,move,Option.bind_some]
      exact ih run bnd

theorem mirror_bounds {p : Pos} (bounds : ∀ c, p.royal c ∈ squares) :
    ∀ c, (mirror p).royal c ∈ squares := by
  intro c
  exact (mirror_mem _).mpr (bounds (!c))

theorem mirror_stale {p : Pos} (bounds : ∀ c, p.royal c ∈ squares) (st : stale p = true) :
    stale (mirror p) = true := by
  simp only [stale,Bool.and_eq_true,Bool.not_eq_true'] at st ⊢
  refine ⟨(mirror_check bounds).trans st.1,?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨m,q,step⟩ := (hasMove_iff _).mp h
  have backStep := (mirror_step step (mirror_bounds bounds)).1
  rw [mirror_involutive] at backStep
  have pos := (hasMove_iff p).mpr ⟨_,_,backStep⟩
  simp [st.2] at pos

#print axioms mirror_play
#print axioms mirror_stale
end Chess
