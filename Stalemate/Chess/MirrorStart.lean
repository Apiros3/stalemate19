import Stalemate.Chess.Mirror
namespace Chess

def darkStart : Pos := {start with turn := black}

/-- Same starting array and castling rights, reversing whose turn it is. -/
theorem mirror_start : mirror start = darkStart := by
  have board : mirrorBoard start.board = start.board := by
    funext s
    rcases s with ⟨x,y⟩
    by_cases hx : 8 ≤ x
    · simp [mirrorBoard,mirrorSq,start,hx]
    by_cases hy : y < 8
    · have h : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [mirrorBoard,mirrorSq,flipRank,start,hx,mirrorMan,white,black]
    · have h : y=y-8+8 := by omega
      rw [h]
      have hi : ¬ y - 8 + 8 < 8 := by omega
      simp [mirrorBoard,mirrorSq,flipRank,start,hi]
  have king : (fun c => mirrorSq (start.royal (!c))) = start.royal := by
    funext c; cases c <;> rfl
  simp only [mirror,board,king,darkStart]
  rfl

theorem royal_bounds_play {p q : Pos} {ms : List Move} (run : play p ms = some q)
    (bounds : ∀ c, p.royal c ∈ squares) : ∀ c, q.royal c ∈ squares := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact bounds
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some s =>
      simp [step] at run
      exact ih run (mirror_step step bounds).2

theorem dark_iff (n : Nat) :
    possibleAt n ↔ ∃ (ms : List Move) (q : Pos), ms.length=n ∧
      play darkStart ms = some q ∧ stale q = true := by
  have init : ∀ c, start.royal c ∈ squares := by
    intro c; cases c <;> decide
  constructor
  · rintro ⟨ms,len,st⟩
    cases run : play start ms with
    | none => simp [endsStale,run] at st
    | some q =>
      have h : stale q = true := by simpa [endsStale,run] using st
      exact ⟨ms.map mirrorMove,mirror q,by simp [len],by rw [←mirror_start]; exact mirror_play run init,
        mirror_stale (royal_bounds_play run init) h⟩
  · rintro ⟨ms,q,len,run,st⟩
    rw [← mirror_start] at run
    have mirrored := mirror_play run (mirror_bounds init)
    rw [mirror_involutive] at mirrored
    have endpos := mirror_stale (royal_bounds_play run (mirror_bounds init)) st
    exact ⟨ms.map mirrorMove,by simp [len],by simp [endsStale,mirrored,endpos]⟩

/-- The side named White in every terminal board is the one stalemated.
    For even lengths White starts and for odd lengths Black starts. -/
def normalizedStart (n : Nat) : Pos := if finalSide white n then start else darkStart

theorem normalized_parity (n : Nat) :
    normalizedStart n = if n%2=0 then start else darkStart := by
  have parity (k : Nat) (c : Side) : finalSide c k = if k%2=0 then c else !c := by
    induction k generalizing c with
    | zero => rfl
    | succ k ih =>
      rw [finalSide,ih]
      split <;> split <;> first | rfl | omega | simp
  rw [normalizedStart,parity]
  split <;> simp [*]

theorem normalized_iff (n : Nat) :
    possibleAt n ↔ ∃ (ms : List Move) (q : Pos), ms.length=n ∧
      play (normalizedStart n) ms = some q ∧ q.turn=white ∧ stale q = true := by
  have flip (k : Nat) (c : Side) : finalSide (!c) k = !(finalSide c k) := by
    induction k generalizing c with
    | zero => rfl
    | succ k ih => exact ih (!c)
  have turn (ms : List Move) (q : Pos) (len : ms.length=n)
      (run : play (normalizedStart n) ms = some q) : q.turn = white := by
    rw [final_turn run,len]
    unfold normalizedStart
    split
    · exact ‹finalSide white n = true›
    · rename_i zero
      change finalSide (!white) n = white
      rw [flip]
      simp [white] at zero ⊢; exact zero

  have either : possibleAt n ↔ ∃ (ms : List Move) (q : Pos), ms.length=n ∧
      play (normalizedStart n) ms = some q ∧ stale q = true := by
    unfold normalizedStart
    split
    · constructor
      · rintro ⟨ms,len,st⟩
        cases run : play start ms with
        | none => simp [endsStale,run] at st
        | some q => exact ⟨ms,q,len,run,by simpa [endsStale,run] using st⟩
      · rintro ⟨ms,q,len,run,st⟩
        exact ⟨ms,len,by simp [endsStale,run,st]⟩
    · exact dark_iff n
  rw [either]
  constructor
  · rintro ⟨ms,q,len,run,st⟩
    exact ⟨ms,q,len,run,turn ms q len run,st⟩
  · rintro ⟨ms,q,len,run,_,st⟩
    exact ⟨ms,q,len,run,st⟩

#print axioms normalized_iff
end Chess
