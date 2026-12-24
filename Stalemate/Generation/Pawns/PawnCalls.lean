import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Pawns.PawnSlots
namespace Chess.Generator.Pawnset
open Kind Ledger PawnPath Keys Reconstruct Endpoint

structure State where
  rem : Nat
  used : List Sq := []
  prom : Bool := false
  miss : Nat := 0
  d : Int := 0
  e : Int := 0
  saved : Nat := 0

def State.next (s : State) (supp : Bool) (a : Sq) (c : Int) : State :=
  let prices := splits supp a c
  ⟨s.rem - pcost a c,put s.used c,s.prom || decide (c = -2),s.miss+lost c,
    s.d+prices.1,s.e+prices.2,s.saved+price false a c⟩

/-- The projected inputs sent to kings. Accumulate the original price
    along the route in place of recomputing it at the leaf. Each occupied
    square is stored as a pair instead of a bit in a machine word. -/
def calls (supp : Bool) : List Sq → State → List (List Int)
  | [], s =>
    if s.rem = 0 ∧ s.miss ≤ 9 ∧ s.d+s.e ≤ 9 ∧ (supp=true → ↑s.saved≠s.d+s.e)
    then [[]] else []
  | a::ids, s =>
    if s.miss ≤ 9 ∧ s.d+s.e ≤ 9 then
      (choices a s.rem s.prom).flatMap fun c =>
        if pcost a c ≤ s.rem ∧ (0 ≤ c → dest c ∉ s.used)
        then (calls supp ids (s.next supp a c)).map (c :: ·)
        else []
    else []

variable {q : Pos} {l : Labels} {supp : Bool}

theorem carries (g : Valid 5 q.board l) {ids : List Sq} {s : State}
    (sub : ids ⊆ pawns)
    (partition : account (field q l) pawnPart ids = s.rem)
    (one : s.rem ≤ 9) (prom : s.prom=true → s.rem < 5)
    (charges : s.d+s.e+account (field q l) (price supp) ids ≤ 9)
    (miss : s.miss+account (field q l) (fun _ => loss) ids ≤ 9)
    (test : supp=true → (s.saved : Int) + account (field q l) (price false) ids ≠
      s.d+s.e+account (field q l) (price supp) ids)
    (unique : (sitting (field q l) ids).Nodup)
    (free : ∀ t ∈ sitting (field q l) ids, t ∉ s.used) :
    ids.map (fun a => compress (field q l a)) ∈ calls supp ids s := by
  induction ids generalizing s with
  | nil =>
    simp only [account,List.map_nil,List.sum_nil,Int.natCast_zero,Int.add_zero,
      Nat.add_zero] at partition charges miss test
    rw [calls,if_pos ⟨partition.symm,miss,charges,test⟩]
    exact List.mem_cons_self
  | cons a ids ih =>
    have ha : a ∈ pawns := sub (by simp)
    have row : a.2=1 := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; rfl
    have less : ids ⊆ pawns := fun _ m => sub (List.mem_cons_of_mem a m)
    simp only [account,List.map_cons,List.sum_cons,Int.natCast_add] at partition charges miss test
    have fits : pawnPart a (field q l a) ≤ s.rem := by arith
    obtain ⟨opt,ok⟩ := slot_properties ha g fits prom
    obtain ⟨pc,die,pay,promotion⟩ := cost_eq a (field q l a) row ok
    let x := field q l a
    let c := compress x
    let after := s.next supp a c
    have un : (sitting (field q l) ids).Nodup ∧
        (0 ≤ c → dest c ∉ s.used) ∧
        ∀ t ∈ sitting (field q l) ids, t ∉ after.used := by
      by_cases live : 0 ≤ x
      · have eq : sitting (field q l) (a::ids) = dest x :: sitting (field q l) ids := by
          simp [sitting,show 0 ≤ field q l a from live,x]
        rw [eq] at unique free
        obtain ⟨absent,nd⟩ := List.nodup_cons.mp unique
        have here := free _ List.mem_cons_self
        refine ⟨nd,?_,?_⟩
        · unfold c compress
          split <;> first | arith | exact fun _ => here
        · intro t ht
          have old := free t (List.mem_cons_of_mem _ ht)
          have ne : t ≠ dest x := fun e => absent (e ▸ ht)
          change t ∉ put s.used (compress x)
          by_cases e : 64≤x <;> simp [compress,e,put,old,ne,live]
      · have eq : sitting (field q l) (a::ids) = sitting (field q l) ids := by
          simp [sitting,show ¬0≤field q l a from live]
        rw [eq] at unique free
        have small : ¬ 0 ≤ c := by unfold c compress; split <;> arith
        refine ⟨unique,fun h => (small h).elim,?_⟩
        simpa only [after,State.next,put,if_neg small] using free
    have total : after.d+after.e=s.d+s.e+price supp a x := by
      have part := total_split supp a c
      have amount : price supp a c=price supp a x := pay _
      rw [amount] at part
      change s.d+_+(s.e+_)=_
      arith
    have saved : after.saved=s.saved+price false a x := by
      simp only [after,State.next,c,x,pay]
    have remaining : after.rem=s.rem-pawnPart a (field q l a) := by
      simp only [after,State.next,c,x,pc]
    have one' : after.prom=true → after.rem<5 := by
      simp only [after,State.next,c,x,Bool.or_eq_true,decide_eq_true_eq,pc]
      rintro (used|now)
      · have := prom used; arith
      · have := promotion now; arith
    have drop : after.miss=s.miss+loss (field q l a) := by simp only [after,State.next,c,x,die]
    have step := ih (s:=after) less (by simp only [account]; arith) (by arith) one'
      (by rw [total]; simp only [account,x]; arith) (by rw [drop]; simp only [account]; arith)
      (by intro eq; have t := test eq; rw [total,saved]; simp only [account,x,Int.natCast_add]; arith)
      un.1 un.2.2
    have guard : s.miss ≤ 9 ∧ s.d+s.e ≤ 9 := by arith
    rw [calls,if_pos guard,List.map_cons]
    apply List.mem_flatMap.mpr
    refine ⟨_,opt,?_⟩
    rw [if_pos ⟨pc ▸ fits,un.2.1⟩]
    exact List.mem_map.mpr ⟨_,step,rfl⟩

#print axioms carries
end Chess.Generator.Pawnset
