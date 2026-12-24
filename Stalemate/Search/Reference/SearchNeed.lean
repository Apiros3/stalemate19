import Stalemate.Search.Reference.SearchEquation
namespace Chess.Cpp
open Kind Ledger
variable {tg : Targets} {p q : Pos} {l out : Labels} {k : Kind} {m : Move}
  {ms : List Move} {rem : Option Bool} {pending : Option Bool}

def sumConsumes (tg : Targets) : Pos → Labels → List Move → Nat
  | _,_,[] => 0
  | p,l,m::ms =>
    let k := ((p.board m.src).getD (white,pawn)).2
    consumes tg p l k m + sumConsumes tg (after p k m) (record 5 p l k m) ms

theorem sumConsumes_cons (tg : Targets) (l : Labels) (ms : List Move)
    (ok : allowed p k m=true) :
    sumConsumes tg p l (m::ms) =
      consumes tg p l k m + sumConsumes tg (after p k m) (record 5 p l k m) ms := by
  rw [sumConsumes,(moveData ok).2.2.1]
  rfl

theorem EndsAt.need_zero (ends : EndsAt tg p l) : need tg p l none = 0 := by
  have eq : ∀ a ∈ origins, contribution tg p l none a=0 := by
    intro a ha
    cases req : tg a with
    | none => simp [contribution,req]
    | some goal =>
      obtain ⟨s,z⟩ := goal
      have h := ends a ha _ req
      have hs : s ∈ squares := (findWhite_info h).1
      simp [contribution,req,h,priceAt,location,surcharge,involved,lane,unit_zero hs]
  have aux : ∀ xs : List Sq, (∀ a ∈ xs, contribution tg p l none a=0) →
      (xs.map (contribution tg p l none)).sum=0 := by
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons b ys ih =>
      intro ok
      simp only [List.map_cons,List.sum_cons,ok b (by simp),
        ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))]
  simp [need,possibleCastle,aux _ eq]

theorem half_step (g : Valid 5 p.board l) (ok : allowed p k m=true)
    (tail : Plans rem (after p k m) (record 5 p l k m) ms q out)
    (turn : q.turn=white) :
    (m::ms).length/2 = ms.length/2 + (if p.turn then 1 else 0) := by
  have parity := (history tail.trace (valid_step g ok) turn).2.1
  change ((!p.turn)=white ↔ ms.length%2=0) at parity
  cases side : p.turn <;> simp [side,white] at parity ⊢ <;> omega

/-- Every ordinary move by a man absent from the required endpoint uses
    one spare move. Both that count and the C++ travel bound are affordable. -/
theorem Plans.need_spare (h : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (ends : EndsAt tg q out) (turn : q.turn=white) :
    need tg p l pending + sumConsumes tg p l ms ≤ ms.length/2 := by
  induction h with
  | nil => simp [ends.need_zero,sumConsumes]
  | @cons p q l out m ms k rem ok tail ih =>
    have pay := travel_step g clean ok tail ends
    have rest := ih (valid_step g ok) (pristine_step clean ok) ends turn
    rw [sumConsumes_cons _ _ _ ok,half_step g ok tail turn]
    omega

theorem Plans.need_le (h : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (ends : EndsAt tg q out) (turn : q.turn=white) :
    need tg p l pending ≤ ms.length/2 :=
  Nat.le_trans (Nat.le_add_right _ _) (h.need_spare g clean ends turn)

#print axioms Plans.need_spare
#print axioms Plans.need_le
end Chess.Cpp
