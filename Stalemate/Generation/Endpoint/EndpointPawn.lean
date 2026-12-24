import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Opening.Wings
import Stalemate.Chess.MirrorStart

/-! Terminal constraints for one side of the initial array. White is the
    side to be stalemated. The other side can have taken the first ply. -/
namespace Chess.Endpoint
open Kind

def Friendly (p : Pos) (a : Sq) : Prop := ∃ z, p.board a = some (white,z)
def Enemy (p : Pos) (a : Sq) : Prop := ∃ z, p.board a = some (black,z)
def ahead (s : Sq) : Sq := (s.1,s.2+1)

/-- The board entry decides friendliness and supplies the piece when present. -/
instance decidableFriendly (p : Pos) (a : Sq) : Decidable (Friendly p a) := by
  unfold Friendly
  cases p.board a with
  | none => exact .isFalse (by simp)
  | some man =>
    obtain ⟨side,z⟩ := man
    cases side with
    | false => exact .isFalse (by simp [white])
    | true => exact .isTrue ⟨z,rfl⟩

def Pawns (p : Pos) : Prop :=
  ∀ s ∈ squares, p.board s = some (white,pawn) → 1 ≤ s.2 ∧ s.2 ≤ 6

private theorem firstPawns : Pawns start := by
  rintro ⟨x,r⟩ hs occ
  have bound := (mem_squares _).mp hs
  simp only at bound ⊢
  have ranks : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by arith
  rcases ranks with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [start,show ¬ x ≥ 8 by arith,white,black,baseKind] at occ ⊢
  all_goals repeat first | split at occ | contradiction

theorem pawns_step {p q : Pos} {m : Move} (valid : Pawns p)
    (step : move? p m = some q) : Pawns q := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  intro s hs occ
  rcases new_piece occ with prev|⟨clr,dst,kind⟩|⟨_,_,bad⟩
  · exact valid s hs prev
  · subst s
    simp only [allowed,Bool.and_eq_true] at ok
    have h := ok.1.1.2
    have pOk := ok.1.2
    have dstOk := ((mem_squares _).mp hs).2
    split at kind
    · rename_i prom
      simp [prom,← kind] at h
    · rename_i no
      subst k
      simp [promotes,←clr,white,back] at no
      simp only [pseudo,if_true,pawnOK,←clr,white,nextRank,if_true,front] at pOk
      split at pOk <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pOk <;> arith
  · contradiction

theorem pawns_play {p q : Pos} {ms : List Move} (valid : Pawns p)
    (run : play p ms = some q) : Pawns q := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact valid
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some s => exact ih (pawns_step valid step) (by simpa [step] using run)

structure Terminal (p : Pos) : Prop where
  whiteTurn : p.turn=white
  mate : stale p = true
  royals : Royals p
  bounds : ∀ c, p.royal c ∈ squares
  known : Wings.Known p
  oppSafe : attacked p.board (!p.turn) (p.royal (!p.turn)) = false
  pawns : Pawns p

theorem terminal {p q : Pos} {ms : List Move}
    (init : p=start ∨ p=darkStart) (run : play p ms = some q)
    (turn : q.turn=white) (mate : stale q = true) : Terminal q := by
  have k : Wings.Known p := by rcases init with rfl|rfl <;> exact Wings.known_start
  have r : Royals p := by rcases init with rfl|rfl <;> exact royals_start
  have a : Pawns p := by rcases init with rfl|rfl <;> exact firstPawns
  have b : ∀ c, p.royal c ∈ squares := by
    intro c; rcases init with rfl|rfl <;> cases c <;> decide
  have f : attacked p.board (!p.turn) (p.royal (!p.turn)) = false := by
    rcases init with rfl|rfl <;> decide +kernel
  obtain ⟨known,last⟩ := Wings.known_game k f run
  exact ⟨turn,mate,royals_of_play r run,royal_bounds_play run b,known,last,pawns_play a run⟩

theorem Terminal.kingSafe {p : Pos} (h : Terminal p) {s t : Sq} {z : Kind}
    (hs : s ∈ squares) (ht : t ∈ squares) (piece : p.board s = some (white,z))
    (hit : attacks p.board white z s t = true) : p.board t ≠ some (black,king) := by
  intro occ
  have eq := h.known _ ht black occ
  have att : attacked p.board black (p.royal black) = true :=
    (attack_iff ..).mpr ⟨s,hs,white,z,piece,by decide,eq ▸ hit⟩
  have safe := h.oppSafe
  rw [h.whiteTurn] at safe
  exact Bool.noConfusion (att.symm.trans safe)

/-- It is enough to consider promotion to a queen. Move legality for a
    promotion is checked by the ordinary move model, with no special premise. -/
private theorem pawnExposure {p : Pos} {s t : Sq} (h : Terminal p)
    (hs : s ∈ squares) (ht : t ∈ squares) (piece : p.board s = some (white,pawn))
    (ps : pawnOK p ⟨s,t,queen⟩ = true) (land : canLand p t = true)
    (ordinary : takeEP p pawn ⟨s,t,queen⟩ = false) :
    ∃ a, AbsolutePin p s a ∧ t ≠ a ∧ between a (p.royal p.turn) t = false := by
  let m : Move := ⟨s,t,queen⟩
  let z := if promotes p.turn pawn t then queen else pawn
  have safe : inCheck p = false := by
    simpa using (show (!inCheck p) = true from ((Bool.and_eq_true ..).mp h.mate).1)
  have hit : attacked (shift p.board s t (p.turn,z)) p.turn (p.royal p.turn) = true := by
    apply Decidable.byContradiction
    intro no
    have i : inside s = true := decide_eq_true ((mem_squares _).mp hs)
    have j : inside t = true := decide_eq_true ((mem_squares _).mp ht)
    have src : p.board s = some (p.turn,pawn) := by rw [h.whiteTurn]; exact piece
    have prom : (if promotes p.turn pawn t then decide (queen≠pawn ∧ queen≠king)
        else decide (queen=queen)) = true := by split <;> decide
    have ok : allowed p pawn m = true := by
      have b : (after p pawn m).board = shift p.board s t (p.turn,z) := by
        simp [after,m,z,isCastle,ordinary]
      have k : (after p pawn m).royal p.turn = p.royal p.turn := by simp [after]
      simp only [allowed,b,k,m,i,j,src,land,prom,pseudo,ps,no,if_true,Bool.not_eq_true',
        Bool.and_eq_true,decide_true,true_and]
      exact ⟨⟨prom,True.intro⟩,Bool.eq_false_iff.mpr no⟩
    have mv := (hasMove_iff p).mpr ⟨m,_,step_iff.mpr ⟨pawn,ok,rfl⟩⟩
    have st := h.mate
    simp [stale,mv] at st
  obtain ⟨a,ha,d,k,occ,enemy,threat⟩ := (attack_iff ..).mp hit
  have ne : t ≠ a := by
    intro eq
    simp [shift,eq] at occ
    exact enemy occ.1.symm
  have prev : p.board a = some (d,k) := by
    simp only [shift,if_neg (Ne.symm ne)] at occ
    split at occ
    · contradiction
    · exact occ
  have pre : attacks p.board d k a (p.royal p.turn) ≠ true := by
    intro bad
    have hn : inCheck p = true := (attack_iff ..).mpr ⟨a,ha,d,k,prev,enemy,bad⟩
    rw [safe] at hn
    contradiction
  obtain ⟨opn,blk⟩ := moved_off_line threat pre
  have slider : k = rook ∨ k = bishop ∨ k = queen := by
    cases k <;> first | exact False.elim (pre threat) | simp
  have sole : ∀ u ∈ squares, between a (p.royal p.turn) u = true → u ≠ s → p.board u = none := by
    intro u hu line other
    have free := (clear_iff ..).mp opn _ hu line
    simp [shift,other] at free
    split at free
    · contradiction
    · exact free
  have line : between a (p.royal p.turn) s = true := by
    apply Decidable.byContradiction
    intro no
    apply blk
    apply (clear_iff ..).mpr
    intro u hu inter
    exact sole u hu inter (by intro e; subst u; contradiction)
  have openRay : clear (fun u => if u=s then none else p.board u) a (p.royal p.turn) = true := by
    apply (clear_iff ..).mpr
    intro u hu inter
    split
    · rfl
    · next h => exact sole _ hu inter h
  refine ⟨a,⟨ha,⟨d,k,prev,enemy,slider,?_⟩,line,sole⟩,ne,?_⟩
  · rcases slider with rfl|rfl|rfl <;> simpa [attacks,opn,openRay] using threat
  · cases h : between a (p.royal p.turn) t
    · rfl
    · have empty := (clear_iff ..).mp opn _ ht h
      simp [shift] at empty


/-- A forward step or promotion into an empty square is legal unless
    a nonvertical slider pin prevents it. -/
theorem Terminal.push_pin {p : Pos} (h : Terminal p) {s : Sq}
    (hs : s ∈ squares) (piece : p.board s = some (white,pawn))
    (free : p.board (ahead s) = none) :
    ∃ a, AbsolutePin p s a ∧ s.1 ≠ (p.royal white).1 := by
  have ht : ahead s ∈ squares := by
    have rank := h.pawns s hs piece
    exact (mem_squares _).mpr ⟨((mem_squares _).mp hs).1,by simp [ahead]; arith⟩
  have ps : pawnOK p ⟨s,ahead s,queen⟩ = true := by
    simp only [pawnOK,h.whiteTurn]
    simp [free,show (ahead s).1=s.1 by rfl,nextRank,white,ahead] at free ⊢
  have land : canLand p (ahead s) = true := by simp [canLand,free]
  have ordinary : takeEP p pawn ⟨s,ahead s,queen⟩ = false := by simp [takeEP,ahead]
  obtain ⟨a,pin,ne,out⟩ := pawnExposure h hs ht piece ps land ordinary
  refine ⟨a,pin,?_⟩
  intro vertical
  have royal : ahead s ≠ p.royal white := by
    intro eq
    rw [eq,h.royals] at free
    contradiction
  have ra : ¬(s.1=a.1 ∧ s.2+1=a.2) := fun e => ne (Prod.ext e.1 e.2)
  have rk : ¬(s.1=(p.royal white).1 ∧ s.2+1=(p.royal white).2) := fun e => royal (Prod.ext e.1 e.2)
  have line := pin.2.2.1
  have inter : between a (p.royal p.turn) (ahead s) = true := by
    simp only [h.whiteTurn,between,mid,ahead,decide_eq_true_eq] at line ⊢
    left
    rcases line with a|a|a|a <;> arith
  rw [inter] at out
  contradiction

theorem Terminal.capture_pin {p : Pos} (h : Terminal p) {s t : Sq}
    (hs : s ∈ squares) (ht : t ∈ squares) (piece : p.board s = some (white,pawn))
    (rank : t.2=s.2+1) (file : one s.1 t.1 = true) (target : Enemy p t) :
    ∃ a, AbsolutePin p s a ∧ t ≠ a ∧ between a (p.royal white) t = false := by
  obtain ⟨z,occ⟩ := target
  have diff : s.1 ≠ t.1 := by have := of_decide_eq_true file; arith
  have reach : attacks p.board white pawn s t = true := by
    have no : s ≠ t := fun e => diff (congrArg Prod.fst e)
    simp [attacks,no,white,nextRank,rank,file]
  have nk : z ≠ king := by intro e; subst z; exact h.kingSafe hs ht piece reach occ
  have ps : pawnOK p ⟨s,t,queen⟩ = true := by
    simp [pawnOK,h.whiteTurn,diff,nextRank,white,rank,file,occ]
  have land : canLand p t = true := by simp [canLand,h.whiteTurn,white,black,occ,nk]
  have ordinary : takeEP p pawn ⟨s,t,queen⟩ = false := by simp [takeEP,occ]
  obtain ⟨a,pin,ne,out⟩ := pawnExposure h hs ht piece ps land ordinary
  rw [h.whiteTurn] at out
  exact ⟨a,pin,ne,out⟩

theorem Terminal.blocker {p : Pos} (h : Terminal p) {s : Sq}
    (hs : s ∈ squares) (piece : p.board s = some (white,pawn))
    (noFriend : ¬Friendly p (ahead s))
    (noPin : ¬∃ a, AbsolutePin p s a ∧ s.1 ≠ (p.royal white).1) :
    Enemy p (ahead s) := by
  cases occ : p.board (ahead s) with
  | none => exact (noPin (h.push_pin hs piece occ)).elim
  | some man =>
    rcases man with ⟨d,k⟩
    cases d
    · exact ⟨k,occ⟩
    · exact (noFriend ⟨k,occ⟩).elim

#print axioms Terminal.push_pin
#print axioms Terminal.capture_pin
end Chess.Endpoint
