import Stalemate.Bounds.Travel.Credit
namespace Chess.Routes
open Kind Ledger Reconstruct

variable {p q : Pos} {l out : Labels} {k : Kind} {m : Move} {key : List Int}
  {v : Potential} {f : Sq → Nat} {ms : List Move} {d a opening : Nat}

/-- The local edge inequality may exploit a fact about the endpoint,
    such as the continued presence of an original pawn. -/
def Rate (key : List Int) (v : Potential) (f : Sq → Nat) : Prop :=
  ∀ {p q : Pos} {k : Kind} {m : Move} {ms : List Move} {l out : Labels},
    Valid 5 p.board l → allowed p k m=true → p.turn=black →
    Trace 5 (after p k m) (record 5 p l k m) ms q out → signature q out=key →
    v (bornKind p k m) m.dst ≤ v k m.src + f m.dst ∧
      (isCastle k m=true → v rook (transit black (short m)) ≤ v rook (corner black (short m)))

theorem rate_check (test : check v f=true) : Rate key v f := by
  intro _ _ _ _ _ _ _ _ ok side _ _
  exact price test ok side

def OpenBound (v : Potential) (limit : Nat) : Prop :=
  ∀ {p : Pos} {k : Kind} {m : Move}, (p=darkStart ∨ ∃ n, move? start n = some p) →
    allowed p k m=true → v (bornKind p k m) m.dst ≤ limit

theorem opening_zero (test : openingCheck v=true) : OpenBound v 0 := by
  intro _ _ _ first ok
  exact Nat.le_of_eq (opening_price test first ok)

theorem first_change (g : Valid 5 p.board l) (ok : allowed p k m=true) (turn : p.turn=black)
    (first : p=darkStart ∨ ∃ n, move? start n=some p)
    (cert : OpenBound v opening) (d : Nat) :
    combined v d (after p k m).board (record 5 p l k m) ≤ combined v d p.board l + opening := by
  have move : move? p m=some (after p k m) := step_iff.mpr ⟨_,ok,rfl⟩
  have info : (m.dst.2=4 ∨ m.dst.2=5) ∧ p.board m.dst=none ∧ (∀ k, takeEP p k m=false) := by
    rcases first with rfl|⟨n,step⟩
    · exact dark_first move
    · exact light_reply step move
  have notCastle : isCastle k m ≠ true := by
    intro cs
    have e := (castle_info ok cs).2.2.1
    have ranks := info.1
    rw [e,turn] at ranks
    simp [back,black] at ranks
  have change := change_bank (v:=v) ok (fun _ cs => (notCastle cs).elim)
  simp only [turn,black,score] at change
  have hi := cert first ok
  have paid := localBound g ok .labor
  have lost := quiet l ok turn info 5 .losses
  simp only [turn,black,Ledger.tariff,saving,if_false,Bool.false_eq_true] at paid lost
  have work : load (after p k m).board (record 5 p l k m) ≤ load p.board l := by
    unfold load; omega
  have lim := Int.mul_le_mul_of_nonneg_left work (Int.ofNat_nonneg d)
  unfold combined
  omega

theorem suffix (tr : Trace 5 p l ms q out) (g : Valid 5 p.board l) (turn : q.turn=white)
    (rate : Rate (signature q out) v f) (fee : safeFee (signature q out) f a d=true) :
    combined v d q.board out ≤ combined v d p.board l +
      (d:Int) * ms.length + (a:Int) * ((ms.length+1)/2 : Nat) := by
  induction tr with
  | nil => simp
  | @cons p q l out m ms k ok tail ih =>
    have bound := ih (valid_step g ok) turn rate fee
    have parity := (history tail (valid_step g ok) turn).2.1
    change ((!p.turn)=white ↔ ms.length%2=0) at parity
    simp only [List.length_cons]
    cases side : p.turn
    · have step := black_change ok side g tail fee (rate g ok side tail rfl)
      have b : (ms.length+1+1)/2 = (ms.length+1)/2+1 := by
        simp [side,white] at parity; omega
      rw [b]; simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]; omega
    · have step := white_change ok side g v d
      have b : (ms.length+1+1)/2 = (ms.length+1)/2 := by
        simp [side,white] at parity; omega
      rw [b]; simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]; omega

theorem global (tr : Trace 5 p birth ms q out) (init : p=start ∨ p=darkStart)
    (len : 2 ≤ ms.length) (turn : q.turn=white) (rate : Rate (signature q out) v f)
    (fee : safeFee (signature q out) f a d=true) (openingBound : OpenBound v opening) :
    combined v d q.board out ≤ combined v d start.board birth +
      (d:Int) * (ms.length-1 : Nat) + (a:Int) * ((ms.length-1)/2 : Nat) + opening := by
  cases tr with
  | nil => simp at len
  | @cons _ _ _ _ m _ k ok rest =>
    cases rest with
    | nil => simp at len
    | @cons _ _ _ _ n ms' z step tail =>
      have board : p.board=start.board := by rcases init with rfl|rfl <;> rfl
      have g : Valid 5 p.board birth := by rw [board]; exact initial_valid _
      have one := valid_step g ok
      have lim := suffix tail (valid_step one step) turn rate fee
      have first : move? p m=some (after p k m) := step_iff.mpr ⟨_,ok,rfl⟩
      have pair :
          combined v d (after (after p k m) z n).board
            (record 5 (after p k m) (record 5 p birth k m) z n) ≤
            combined v d p.board birth + d + opening := by
        rcases init with rfl|rfl
        · have w := white_change ok rfl g v d
          have b := first_change one step rfl (.inr ⟨_,first⟩) openingBound d
          omega
        · have b := first_change g ok rfl (.inl rfl) openingBound d
          have w := white_change step rfl one v d
          omega
      rw [board] at pair
      simp only [List.length_cons,Nat.add_sub_cancel,Int.natCast_add,Int.natCast_one,
        Int.mul_add,Int.mul_one]
      omega

#print axioms global
end Chess.Routes
