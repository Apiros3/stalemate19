import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Keys.KeyFull
import Stalemate.Generation.Keys.KeyTasks

/-! Obligations including actual pins, priced simultaneously with
    pawn blockers and king escapes. No pin flag from a search row is
    taken as an assumption. -/
namespace Chess.Keys.Full
open Kind Ledger Endpoint Reconstruct

inductive Job where
  | block (t : Sq)
  | defend (t : Sq)
  | pin (s : Sq)
  | pawn (s : Sq)
  deriving DecidableEq, Repr

abbrev Plan := List (Job × Nat)

def exposed (occ : List Sq) (s : Sq) (z : Kind) : Bool :=
  decide (z≠Kind.pawn ∧ z≠king) && squares.any fun t =>
    (decide (z=knight) || close s t) && reach z s t && !occ.contains t

def validJob (key : List Int) : Job → Bool
  | .block t => (fullFronts key).contains t
  | .defend t => Keys.validJob key (.defend t)
  | .pin s => (active key).any fun a => decide (a.2=0 ∧ endpoint key a=s) &&
      exposed (survivors key) s (baseKind a.1)
  | .pawn s => !(survivors key).contains (ahead s) &&
      (active key).any fun a => ordinary key a && decide (endpoint key a=s)

def validPlan (key : List Int) (xs : Plan) : Bool := xs.all fun x => validJob key x.1

def barriers (key : List Int) : List Sq :=
  (survivors key ++ fullFronts key).filter fun t => decide (t≠royalSquare key)

def gap (k a : Sq) : Job → Bool
  | .pin s => between s k a
  | _ => false

def allowedSource (key : List Int) (xs : Plan) (z : Kind) (a : Sq) :=
  Keys.allowedSource key z a && !(xs.any fun x => gap (royalSquare key) a x.1)

def pins (key : List Int) (z : Kind) (a s : Sq) : Bool :=
  let k := royalSquare key
  decide (z=rook ∨ z=bishop ∨ z=queen) && between a k s && reach z a k &&
    !(barriers key).any (fun u => decide (u≠s) && between a k u)

def covers (key : List Int) (z : Kind) (a : Sq) : Job → Bool
  | .block t => decide (a=t)
  | .defend t => reach z a t && !(barriers key).any (between a t)
  | .pin s => pins key z a s
  | .pawn s => decide (a=ahead s) || pins key z a s

def demand (xs : Plan) : Nat := (xs.map Prod.snd).sum

def raw (key : List Int) (xs : Plan) (z : Kind) (a : Sq) : Nat :=
  (xs.map (fun x => if covers key z a x.1 then x.2 else 0)).sum

def reward (key : List Int) (xs : Plan) (z : Kind) (a : Sq) : Nat :=
  if allowedSource key xs z a then raw key xs z a else 0

variable {s t a : Sq} {q : Pos} {l : Labels} {z : Kind}

theorem barrier (g : Valid 5 q.board l) (h : Terminal q)
    (mem : s ∈ barriers (signature q l)) :
    s ∈ squares ∧ s ≠ q.royal white ∧ q.board s ≠ none := by
  simp only [barriers,List.mem_filter,List.mem_append,king_eq g h,decide_eq_true_eq] at mem
  rcases mem with ⟨own|foe,ne⟩
  · obtain ⟨hs,k,occ⟩ := (survivor_iff g s).mp own
    exact ⟨hs,ne,by rw [occ]; simp⟩
  · obtain ⟨hs,k,occ⟩ := fullFront_enemy g h foe
    exact ⟨hs,ne,by rw [occ]; simp⟩

theorem officer_forced (g : Valid 5 q.board l) (h : Terminal q)
    (ok : validJob (signature q l) (.pin s)=true) : ∃ a, AbsolutePin q s a := by
  simp only [validJob,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨id,live,⟨base,eq⟩,move⟩ := ok
  obtain ⟨hs,origin,z,piece⟩ := located live
  rw [eq] at hs origin piece
  have rank : (l s).origin.2=0 := by rw [origin,base]
  have same := (officer_journey (g.path _ _ piece) rank).2.1
  rw [origin] at same
  rw [←same] at move
  simp only [exposed,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,close,decide_eq_true_eq,
    Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at move
  obtain ⟨⟨np,nk⟩,t,ht,⟨adj,shape⟩,no⟩ := move
  have attack : attacks (fun _ => none) white z s t=true := by
    rw [reach_empty] at shape
    cases z <;> first | exact shape | contradiction
  have canHit : Nearby z s t := ⟨attack,adj⟩
  have real := canHit.reach q.board
  have land : canLand q t=true := by
    cases occ : q.board t with
    | none => simp [canLand,occ]
    | some u =>
      obtain ⟨c,k⟩ := u
      cases c
      · have enemy : k≠king := by intro eqK; subst k; exact h.kingSafe hs ht piece real occ
        simp [canLand,occ,h.whiteTurn,white,enemy]
      · exact (no ((survivor_iff g t).mpr ⟨ht,k,occ⟩)).elim
  rw [←h.whiteTurn] at piece real
  obtain ⟨x,pin,_⟩ := officer_pin h.mate hs ht piece np nk real land
  exact ⟨x,pin⟩

private theorem inside_screen {s a k v : Sq} (seg : between a k s = true)
    (line : between s k v = true) : between a k v = true ∧ v ≠ s := by
  have ne : v ≠ s := by
    intro eq
    subst v
    simp only [between,mid,decide_eq_true_eq] at line
    arith
  refine ⟨?_,ne⟩
  simp only [between,mid,decide_eq_true_eq] at seg line ⊢
  rcases seg with g|g|g|g
  · left; rcases line with h|h|h|h <;> arith
  · right; left; rcases line with h|h|h|h <;> arith
  · right; right; left; rcases line with h|h|h|h <;> arith
  · right; right; right; rcases line with h|h|h|h <;> arith

theorem source_ok (g : Valid 5 q.board l) (h : Terminal q)
    {xs : Plan} (ok : validPlan (signature q l) xs=true)
    (hs : s ∈ squares) (atS : q.board s=some (black,z)) :
    allowedSource (signature q l) xs z s = true := by
  simp only [allowedSource,Keys.source_ok g h hs atS,Bool.true_and,
    Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
  rintro ⟨⟨j,p⟩,mem,blocked⟩
  have valid := List.all_eq_true.mp ok (j,p) mem
  cases j <;> try contradiction
  next t =>
    have line : between t (q.royal white) s = true := by simpa [gap,king_eq g h] using blocked
    obtain ⟨a,pin⟩ := officer_forced g h valid
    rw [←h.whiteTurn] at line
    obtain ⟨seg,ne⟩ := inside_screen pin.2.2.1 line
    rw [pin.2.2.2 s hs seg ne] at atS
    contradiction

theorem pin_supplied (g : Valid 5 q.board l) (h : Terminal q) (pin : AbsolutePin q s a) :
    ∃ z, q.board a=some (black,z) ∧ pins (signature q l) z a s=true := by
  obtain ⟨z,occ,slider,_,bet,via⟩ := h.mob_pin pin
  have sub : ObstacleMask q (barriers (signature q l)).contains :=
    fun _ _ b => (barrier g h (List.contains_iff_mem.mp b)).2
  obtain ⟨inner,path⟩ := via _ sub
  have hit : reach z a (q.royal white)=true :=
    reach_empty.trans (attacks_thinner path (fun _ _ _ => rfl))
  refine ⟨z,occ,?_⟩
  simp only [pins,king_eq g h,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true]
  refine ⟨⟨⟨slider,bet⟩,hit⟩,?_⟩
  rintro ⟨u,mem,ne,line⟩
  have absent := inner u (barrier g h mem).1 line ne
  have present := List.contains_iff_mem.mpr mem
  rw [present] at absent; contradiction

theorem supplied (g : Valid 5 q.board l) (h : Terminal q) {j : Job}
    (ok : validJob (signature q l) j=true) :
    ∃ a ∈ squares, ∃ z, q.board a=some (black,z) ∧ covers (signature q l) z a j=true := by
  cases j with
  | block t =>
    obtain ⟨hs,z,hit⟩ := fullFront_enemy g h (List.contains_iff_mem.mp ok)
    exact ⟨t,hs,z,hit,by simp [covers]⟩
  | defend t =>
    simp only [validJob,Keys.validJob,Bool.and_eq_true,inside,king_eq g h,close,decide_eq_true_eq,
      Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at ok
    obtain ⟨⟨⟨on,ne⟩,closeBy⟩,foreign⟩ := ok
    have ht := (mem_squares t).mpr on
    have no : ¬ Friendly q t := fun own => foreign ((survivor_iff g _).mpr ⟨ht,own⟩)
    obtain ⟨a,ha,z,_,_,atA,_,via⟩ := h.mob_source ht ne closeBy no
    have sub : ObstacleMask q (barriers (signature q l)).contains :=
      fun _ _ b => (barrier g h (List.contains_iff_mem.mp b)).2
    have path := mask_hit (fun _ mem => (barrier g h mem).1) (via _ sub)
    refine ⟨a,ha,z,atA,?_⟩
    simpa only [covers,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true] using path
  | pin s =>
    obtain ⟨a,pin⟩ := officer_forced g h ok
    exact ⟨a,pin.1,pin_supplied g h pin⟩
  | pawn s =>
    simp only [validJob,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,
      List.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨free,id,live,ord,eq⟩ := ok
    have here := ordinary_pawn g live ord
    have hs := (located live).1
    rw [eq] at hs here
    have next : ahead s ∈ squares := by
      have bound := h.pawns _ hs here
      exact (mem_squares _).mpr ⟨((mem_squares _).mp hs).1,by simp only [ahead]; arith⟩
    cases atFront : q.board (ahead s) with
    | none =>
      obtain ⟨a,pin,_⟩ := h.push_pin hs here atFront
      obtain ⟨z,atA,coversRay⟩ := pin_supplied g h pin
      exact ⟨a,pin.1,z,atA,by simp [covers,coversRay]⟩
    | some u =>
      obtain ⟨c,z⟩ := u
      cases c
      · exact ⟨ahead s,next,z,atFront,by simp [covers]⟩
      · exact (free ((survivor_iff g _).mpr ⟨next,z,atFront⟩)).elim

theorem raw_bound (g : Valid 5 q.board l) (h : Terminal q)
    {xs : Plan} (ok : validPlan (signature q l) xs=true) :
    (demand xs : Int) ≤ sumB q (raw (signature q l) xs) := by
  induction xs with
  | nil =>
    change (0:Int) ≤ _
    apply nonneg_total
    intro a _
    cases q.board a with
    | none => exact Int.le_refl _
    | some man => obtain ⟨c,k⟩ := man; cases c <;> simp
  | cons x xs ih =>
    simp only [validPlan,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨s,hs,z,occ,hit⟩ := supplied g h ok.1
    let f := fun p a => if covers (signature q l) p a x.1 then x.2 else 0
    have payment := sumB_one f hs occ
    have atS : f z s = x.2 := by simp [f,hit]
    rw [atS] at payment
    have eq : raw (signature q l) (x::xs) = fun p a => f p a + raw (signature q l) xs p a := by
      funext p a; simp [raw,f]
    rw [eq,sumB_add]
    change ((x.2 + demand xs : Nat) : Int) ≤ _
    rw [Int.natCast_add]
    exact Int.add_le_add payment (ih ok.2)

theorem demand_bound (g : Valid 5 q.board l) (h : Terminal q)
    {xs : Plan} (ok : validPlan (signature q l) xs=true) :
    (demand xs : Int) ≤ sumB q (reward (signature q l) xs) := by
  apply Int.le_trans (raw_bound g h ok)
  apply sumB_mono
  intro s hs z here
  simp [reward,source_ok g h ok hs here]

#print axioms demand_bound
end Chess.Keys.Full
