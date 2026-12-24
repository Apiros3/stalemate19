import Stalemate.Generation.Matching.PayTrace
/-! Extraction of the matching schedule in the post-plans pipeline. -/
namespace Chess.Post.Match.Proof
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section
variable {p q : Pos} {l r out : Labels} {s t i : Sq} {k z : Kind}
  {m : Move} {ms : List Move} {row : Raw} {cs rem : Option Bool} {n : Nat}
  {st : GState} {sub : List Sq} {b : Sq → Option Sq}

theorem payment_sum (f : Pay → Nat) :
    (↑(Match.total (issued row q r b) f):Int) =
      Cover.sumAt (alive q) (fun s => (f (issue row q r b s):Int)) := by
  simp only [Match.total,issued,List.map_map,Function.comp_def]
  rw [sum_men]

theorem paid_by (person : Persons q l r) (occ : q.board s=some (black,k)) :
    issue row q r b s=offer row s k (ticket (l s).origin k) (b s) := by
  simp [issue,man,ticket,person.origin,Cover.colourAt,occ]

theorem simple (c : Pot) (f : Pay → Nat) (mode : Ledger.Mode)
    (onBlack : ∀ s ∈ squares, ∀ k, q.board s=some (black,k) →
      f (issue row q r b s)=blackRate c s (issue row q r b s))
    (onWhite : ∀ s k a, whiteRate c a=value 5 mode s (some (white,k)) a)
    (zero : ∀ s k a, value 5 mode s (some (black,k)) a=0)
    (person : Persons q l r) :
    (Match.total (issued row q r b) f:Int) + mass 5 mode q.board l ≤ ledger row b c q l := by
  rw [payment_sum]
  unfold Cover.sumAt
  change Ledger.total _ + Ledger.total _ ≤ Ledger.total _
  rw [add_total]
  apply mono_total
  intro a ha
  cases e : q.board a with
  | none => simp [alive,Enemy,e,value,unit]
  | some u =>
    obtain ⟨side,z⟩ := u
    cases side
    · have h := onBlack a ha z e
      rw [paid_by person e] at h
      have id := paid_by (b:=b) (row:=row) person e
      have on : alive q a := ⟨ha,z,e⟩
      simp only [if_pos on,id,h,zero,← show black=false from rfl]
      simp [unit,unitPrice]
    · rw [if_neg (show ¬alive q a from by simp [alive,Enemy,e,black])]
      rw [←show white=true from rfl,←onWhite]
      simp [unit,unitPrice,white]

theorem paired (person : Persons q l r) (v : Ledger.Valid 5 q.board l) (place : Placement q) :
    (Match.total (issued row q r b) Pay.cost:Int) + Match.total (issued row q r b) Pay.quietCost +
      mass 5 .labor q.board l + mass 5 .losses q.board l + Ledger.total (offerAt place l)
        ≤ ledger row b .both q l := by
  rw [payment_sum,payment_sum]
  unfold Cover.sumAt
  change Ledger.total _ + Ledger.total _ + Ledger.total _ + Ledger.total _ + _ ≤ Ledger.total _
  rw [add_total,add_total,add_total,add_total]
  apply mono_total
  intro a ha
  by_cases pick : place.occ a
  · obtain ⟨z,here⟩ := place.partialOcc _ pick
    have cost := gift_cost v (by decide) here (fun _ _ => Nat.min_le_left _ _)
    simp [offerAt,pick,alive,Enemy,here,value,unit,unitPrice,whiteRate,white,black]
    omega
  · simp only [offerAt,if_neg pick,Int.add_zero]
    cases e : q.board a with
    | none => simp [alive,Enemy,e,value,unit]
    | some u =>
      obtain ⟨side,z⟩ := u
      cases side
      · have on : alive q a := ⟨ha,z,e⟩
        rw [if_pos on,if_pos on,paid_by person e]
        simp [value,unit,unitPrice,blackRate]
        omega
      · simp [alive,Enemy,e,black,unit,unitPrice,whiteRate,value]
        omega

theorem schedule (size : n=17 ∨ n=18) (pl : Plans cs (startAt n) birth ms q l)
    (len : 2≤ms.length) (lim : ms.length≤n) (h : ThroughPlans q l cs st sub)
    (pr : Printed n st sub cs q l row) (drops : (getF row 20).toNat=st.d)
    (person : Persons q l r) :
    ∃ b, Schedule row q r (freeWhite row).toNat (leftQuiet st) b := by
  obtain ⟨d,book,victims,quiet,regular,both⟩ := summation size pl len lim h pr
  obtain ⟨node,witness⟩ := h.ready.witness
  have bothCost := paired (row:=row) (b:=d) person h.actual.ok.valid node.view
  rw [witness.faithful.gifts,←witness.gifts,loss_sum] at bothCost
  have victimCost := simple (b:=d) (row:=row) .victims Pay.cost .labor
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) person
  have quietCost := simple (b:=d) (row:=row) .quiet Pay.quietCost .losses
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) person
  rw [loss_sum] at quietCost
  have whiteTime := h.white
  have gone := h.loss
  have detour := pr.detour
  have spare := pr.spare
  refine ⟨d,book.valid_for person,book.disjoint,?_,?_,?_,?_⟩
  · unfold freeWhite; omega
  · unfold leftQuiet; omega
  · unfold freeWhite leftQuiet; omega
  · by_cases free : ∃ t ∈ squares, alive q t ∧ (issue row q r d t).opens=true
    · obtain ⟨t,_,h⟩ := free
      exact .inr ⟨t,h⟩
    have other : ∀ s ∈ squares, ∀ k, q.board s=some (black,k) →
        (issue row q r d s).quietCost=blackRate .regular s (issue row q r d s) := by
      intro s on k occ
      have no : (issue row q r d s).opens≠true := fun h => free ⟨s,on,⟨on,k,occ⟩,h⟩
      simp [blackRate,no]
    have cost := simple .regular Pay.quietCost .losses other
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) person
    rw [loss_sum] at cost
    left; unfold leftQuiet; omega

end
end Chess.Post.Match.Proof

namespace Chess.Post
open Ledger Cpp Cpp.Survivor Generator.Cpp Reconstruct

theorem payments {n : Nat} (size : n=17 ∨ n=18) :
    ∀ q l cs st sub ms, Plans cs (startAt n) birth ms q l →
    2≤ms.length → ms.length≤n → ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub →
    let x := recordRow n q l cs st sub
    ∀ r, Persons q l r → ∃ m, Match.Schedule x q r (freeWhite x).toNat (leftQuiet st) m := by
  intro q l cs st sub ms pl len lim ready _ _ people
  exact Match.Proof.schedule size pl len lim ready.gen.through ready.spec
    (Match.drops_eq n cs q l st sub) people

#print axioms payments
end Chess.Post
