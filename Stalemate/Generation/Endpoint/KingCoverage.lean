import Stalemate.Generation.Endpoint.Screen

/-! Every nonfriendly on-board neighbor of the stalemated king has
    an actual defender other than the man captured on that square.
    Deleting obstacles can only increase the set of squares attacked. -/
namespace Chess.Endpoint
open Kind

/-- The occupancies that remain after possibly removing pieces.
    No assumption on the identities of retained obstacles is needed. -/
def Thinner (small big : Board) : Prop :=
  ∀ u ∈ squares, big u=none → small u=none

theorem attacks_thinner {b b' : Board} {d : Side} {z : Kind} {s t : Sq}
    (hit : attacks b d z s t = true) (less : Thinner b' b) : attacks b' d z s t = true := by
  apply Decidable.byContradiction
  intro no
  obtain ⟨old,bad⟩ := moved_off_line hit no
  exact bad ((clear_iff ..).mpr (fun u hu bet => less _ hu ((clear_iff ..).mp old u hu bet)))

/-- Attack is monotone when deleting obstacles while keeping its witness. -/
theorem attacked_thinner {b b' : Board} {d c : Side} {z : Kind} {s t : Sq}
    (hs : s ∈ squares) (hit : attacks b d z s t = true) (less : Thinner b' b)
    (keep : b' s=some (d,z)) (opp : d ≠ c) : attacked b' c t = true :=
  (attack_iff ..).mpr ⟨s,hs,d,z,keep,opp,attacks_thinner hit less⟩

def flee (p : Pos) (t : Sq) : Board := shift p.board (p.royal white) t (white,king)

def vacated (p : Pos) : Board :=
  fun x => if x=p.royal white then none else p.board x

theorem vacated_thinner (p : Pos) (t : Sq) : Thinner (vacated p) (flee p t) := by
  intro u _ h
  by_cases eq : u=t
  · simp [flee,shift,eq] at h
  · simpa only [flee,shift,if_neg eq,vacated] using h

theorem Terminal.king_neighbor {p : Pos} (h : Terminal p) {t : Sq} (ht : t ∈ squares)
    (ne : t ≠ p.royal white) (adj : Near (p.royal white) t) (notOwn : ¬Friendly p t) :
    p.board t ≠ some (black,king) ∧ attacked (flee p t) white t = true := by
  have hs := h.bounds white
  have piece := h.royals white
  have reach : attacks p.board white king (p.royal white) t = true := by
    simp only [attacks,near,one,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    unfold Near at adj
    exact ⟨Ne.symm ne,by omega,by omega⟩
  have noK := h.kingSafe hs ht piece reach
  refine ⟨noK,?_⟩
  have land : canLand p t = true := by
    cases occ : p.board t with
    | none => simp [canLand,occ]
    | some u =>
      obtain ⟨c,z⟩ := u
      cases c with
      | true => exact (notOwn ⟨z,occ⟩).elim
      | false =>
        have nk : z ≠ king := by intro e; subst z; exact noK occ
        simp [canLand,occ,h.whiteTurn,white,nk]
  let m : Move := ⟨p.royal white,t,queen⟩
  have nc : isCastle king m = false := by
    unfold Near at adj
    simp [isCastle,two,m]; constructor <;> omega
  have hi : inside m.src = true := decide_eq_true ((mem_squares _).mp hs)
  have hj : inside m.dst = true := decide_eq_true ((mem_squares _).mp ht)
  apply Decidable.byContradiction
  intro no
  have ok : allowed p king m = true := by
    have safe := Bool.eq_false_iff.mpr no
    have pos : (after p king m).board = flee p t := by
      simp only [after,nc,Bool.false_eq_true,if_false,h.whiteTurn]
      simp [flee,m,takeEP,promotes]
    have loc : (after p king m).royal p.turn = t := by simp [after,m]
    have path : pseudo p king m = true := by
      simp only [pseudo,h.whiteTurn,nc]
      exact reach
    simp only [allowed,hi,hj,loc,pos,path]
    rw [h.whiteTurn,safe]
    simp [m,piece,land,promotes]
  have mv := (hasMove_iff p).mpr ⟨m,_,step_iff.mpr ⟨king,ok,rfl⟩⟩
  have mate := h.mate
  simp [stale,mv] at mate

theorem Terminal.king_defender {p : Pos} (h : Terminal p) {t : Sq} (ht : t ∈ squares)
    (ne : t ≠ p.royal white) (adj : Near (p.royal white) t) (notOwn : ¬Friendly p t) :
    ∃ a ∈ squares, ∃ z, a ≠ t ∧ a ≠ p.royal white ∧ p.board a = some (black,z) ∧
      attacks (vacated p) black z a t = true ∧
      ∀ b, Thinner b (vacated p) → b a = some (black,z) → attacked b white t = true := by
  have hit := (h.king_neighbor ht ne adj notOwn).2
  obtain ⟨a,ha,c,z,occ,enemy,att⟩ := (attack_iff ..).mp hit
  have dark : c=black := by cases c <;> first | rfl | exact (enemy rfl).elim
  subst c
  have clear : a ≠ t := by intro eq; simp [flee,shift,eq,white,black] at occ
  simp [flee,shift,clear] at occ
  have openHit := attacks_thinner att (vacated_thinner p t)
  exact ⟨a,ha,z,clear,occ.1,occ.2,openHit,
    fun _ sub keep => attacked_thinner ha openHit sub keep (by decide)⟩

theorem Terminal.king_coverage {p : Pos} (h : Terminal p) {t : Sq} (ht : t ∈ squares)
    (ne : t ≠ p.royal white) (adj : Near (p.royal white) t) :
    Friendly p t ∨ (p.board t ≠ some (black,king) ∧ attacked (flee p t) white t = true ∧
      attacked (vacated p) white t = true) := by
  by_cases own : Friendly p t
  · exact .inl own
  obtain ⟨a,_,z,_,nk,occ,_,all⟩ := h.king_defender ht ne adj own
  have post := h.king_neighbor ht ne adj own
  exact .inr ⟨post.1,post.2,all _ (fun _ _ eq => eq) (by simp [vacated,nk,occ])⟩

#print axioms Terminal.king_coverage
#print axioms Terminal.king_defender
end Chess.Endpoint
