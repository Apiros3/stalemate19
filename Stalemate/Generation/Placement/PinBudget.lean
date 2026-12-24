import Stalemate.Generation.Pawns.ThroughPlans
namespace Chess.Generator.Cpp.PinCost
open Ledger Endpoint Kind

/- Extending the middle-rank accounting to a surviving attacking
slider on rank seven or eight. A rook on either castle transit square
is free, so castling does not require a second unit. -/
def slider (z : Kind) := z=rook ∨ z=bishop ∨ z=queen
instance (z : Kind) : Decidable (slider z) := by unfold slider; infer_instance

def bonus (z : Kind) (s : Sq) : Nat :=
  if 6≤s.2 ∧ slider z ∧ ¬(s.2=7 ∧ (z=baseKind s.1 ∨ (z=rook ∧ (s.1=3 ∨ s.1=5))))
    then 1 else 0

def units (roof : Nat) (z : Kind) (s : Sq) := zone roof s + bonus z s

theorem units_max (z : Kind) (s : Sq) : units 5 z s ≤ 1 := by
  unfold units zone bonus; split <;> split <;> omega

theorem positive {z : Kind} {s : Sq} (u : 0 < units 5 z s) : 2≤s.2 := by
  unfold units zone bonus at u; split at u <;> split at u <;> omega

def value (roof : Nat) (mode : Mode) (s : Sq) (u : Option Man) (l : Label) : Int :=
  match u with
  | none => 0
  | some (true,_) => match mode with
    | .labor => l.paid
    | .losses => -1
    | .arrivals => l.gifts
    | .combined => (l.paid:Int) + l.gifts - 1
  | some (false,z) => match mode with
    | .labor | .losses => 0
    | .arrivals | .combined => units roof z s

def mass (roof : Nat) (mode : Mode) (b : Board) (l : Labels) :=
  (squares.map (fun a => value roof mode a (b a) (l a))).sum

theorem erase_sum (roof : Nat) (mode : Mode) (b : Board) (l : Labels) {s : Sq}
    (hs : s ∈ squares) :
    mass roof mode (fun a => if a=s then none else b a) l =
      mass roof mode b l - value roof mode s (b s) (l s) := by
  unfold mass
  have h := replace_sum (f:=fun a => value roof mode a (b a) (l a))
    (g:=fun a => value roof mode a (if a=s then none else b a) (l a))
    squares_once hs (by intro a ne; simp only [if_neg ne])
  simpa only [ite_true,show value roof mode s none (l s) = 0 from rfl,Int.add_zero] using h

theorem jump_sum (roof : Nat) (mode : Mode) (b : Board) (l : Labels)
    {s t : Sq} (u : Man) (pay offer : Nat) (hs : s ∈ squares) (ht : t ∈ squares)
    (ne : s ≠ t) :
    mass roof mode (shift b s t u) (write l s t pay offer) =
      mass roof mode b l - value roof mode s (b s) (l s) -
      value roof mode t (b t) (l t) + value roof mode t (some u) ((l s).add pay offer) := by
  let b' : Board := fun a => if a=s then none else b a
  have move := replace_sum (f:=fun a => value roof mode a (b' a) (l a))
    (g:=fun a => value roof mode a (shift b s t u a) (write l s t pay offer a))
    squares_once ht (by intro a d; simp only [b',shift,write,if_neg d])
  have wiped : (squares.map (fun a => value roof mode a (b' a) (l a))).sum =
      mass roof mode b l - value roof mode s (b s) (l s) := erase_sum roof mode b l hs
  rw [wiped] at move
  simpa only [b',write,shift,ite_true,if_neg (Ne.symm ne)] using move

theorem rook_delta {p : Pos} {m : Move} {k : Kind} (ok : allowed p k m = true)
    (cs : isCastle k m = true) (roof : Nat) (mode : Mode)
    (l : Labels) :
    let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
    let s := corner p.turn (short m)
    let t := transit p.turn (short m)
    mass roof mode (shift b s t (p.turn,rook)) (write l s t 0 0) = mass roof mode b l := by
  obtain ⟨_,start_,end_,cornerAt,clearT⟩ := castle_info ok cs
  intro b s t
  have hs : s ∈ squares := by unfold s; cases p.turn <;> cases short m <;> decide
  have ht : t ∈ squares := by unfold t; cases p.turn <;> cases short m <;> decide
  have st : s ≠ t := by unfold s t; cases short m <;> simp [corner,transit]
  have untouched (x : Sq) (h : x=s ∨ x=t) : b x = p.board x := by
    have e : x ≠ m.src := by rw [start_]; rcases h with rfl|rfl <;> simp [s,t,transit,corner] <;> split <;> decide
    have f : x ≠ m.dst := by
      rw [end_]; rcases h with rfl|rfl <;> simp [s,t,transit,corner] <;> split <;> decide
    simp [b,shift,e,f]
  have i : b s = some (p.turn,rook) := (untouched s (.inl rfl)).trans cornerAt
  have j : b t = none := (untouched t (.inr rfl)).trans clearT
  rw [jump_sum _ _ _ _ _ _ _ hs ht st,i,j]
  have eq : value roof mode t (some (p.turn,rook)) ((l s).add 0 0) =
      value roof mode s (some (p.turn,rook)) (l s) := by
    cases p.turn <;> cases mode <;> simp [value,Label.add,units,zone,bonus,s,t,corner,transit,back,slider,baseKind] <;>
      cases short m <;> simp [baseKind]
  rw [eq]
  simp [value]
theorem master_change {p : Pos} {k : Kind} {m : Move}
    (roof : Nat) (mode : Mode) (l : Labels) (ok : allowed p k m = true) :
    let v := victim p k m
    mass roof mode (after p k m).board (record roof p l k m) =
    mass roof mode p.board l - value roof mode m.src (some (p.turn,k)) (l m.src)
      - value roof mode v (p.board v) (l v)
      + value roof mode m.dst (some (p.turn,bornKind p k m))
        ((l m.src).add 1 (mark roof p.board v)) := by
  have h := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at h
  have src := h.1.1.1.1.2
  have hs := (mem_squares _).mpr h.1.1.1.1.1.1
  have ht := (mem_squares _).mpr h.1.1.1.1.1.2
  have ne : m.src ≠ m.dst := by
    intro eq; have land := h.1.1.1.2; simp [canLand,←eq,src] at land
  let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
  let u := write l m.src m.dst 1 (fee roof p k m)
  have reg := jump_sum roof mode p.board l (p.turn,bornKind p k m) 1 (fee roof p k m) hs ht ne
  change mass roof mode b u = _ at reg
  rw [src,payment] at reg
  intro v
  by_cases ep : takeEP p k m = true
  · obtain ⟨hk,empty,_,hv,ns,nt,_⟩ := ep_facts ok ep
    have noc : isCastle k m = false := by simp [isCastle,hk]
    simp only [after,record,noc,ep,if_true,Bool.false_eq_true,if_false]
    change mass roof mode (fun a => if a=(m.dst.1,m.src.2) then none else b a) u = _
    rw [erase_sum _ _ _ _ hv,reg,empty]
    have ee : v=(m.dst.1,m.src.2) := if_pos ep
    have bu : b (m.dst.1,m.src.2) = p.board (m.dst.1,m.src.2) := by simp [b,shift,ns,nt]
    have uu : u (m.dst.1,m.src.2) = l (m.dst.1,m.src.2) := by simp [u,write,nt]
    rw [bu,uu,←ee]
    have zero : value roof mode m.dst none (l m.dst) = 0 := rfl
    rw [zero]
    unfold v; omega
  · have actual : mass roof mode (after p k m).board (record roof p l k m) = mass roof mode b u := by
      simp only [after,record,if_neg ep]
      by_cases cs : isCastle k m = true
      · simp only [cs,if_true]; exact rook_delta ok cs roof mode u
      · simp only [if_neg cs]; rfl
    have eq : v=m.dst := if_neg ep
    rw [actual,eq]
    simpa only [victim,if_neg ep] using reg

theorem localBound {p : Pos} {l : Labels} {k : Kind} {m : Move}
    (good : Valid 5 p.board l) (ok : allowed p k m = true) (mode : Mode) :
    mass 5 mode (after p k m).board (record 5 p l k m) ≤
    mass 5 mode p.board l + tariff mode p.turn := by
  rw [master_change 5 mode l ok]
  have limit := units_max (bornKind p k m) m.dst
  rcases enemy_only ok with empty|⟨z,taken⟩
  · rw [empty]
    cases p.turn <;> cases mode <;> simp [mark,empty,value,Label.add,tariff] <;> omega
  · have reaches : 2 ≤ m.dst.2 → 2 ≤ (victim p k m).2 := by
      intro h
      unfold victim; split
      · next ep => have r := (ep_facts ok ep).2.2.2.2.2.2; simp only; omega
      · exact h
    rw [taken]
    cases turn : p.turn
    · rw [turn] at taken
      have price : units 5 (bornKind p k m) m.dst ≤ (l (victim p k m)).paid := by
        by_cases pos : 0 < units 5 (bornKind p k m) m.dst
        · exact Nat.le_trans limit (away_paid (good.path _ _ taken) (reaches (positive pos)))
        · omega
      cases mode <;> simp [value,Label.add,tariff] <;> omega
    · rw [turn] at taken
      have covers : zone 5 (victim p k m) ≤ units 5 z (victim p k m) := Nat.le_add_right _ _
      cases mode <;> simp [value,Label.add,tariff,mark,taken] <;> omega

theorem history {p q : Pos} {l out : Labels} {ms : List Move}
    (tr : Trace 5 p l ms q out) (good : Valid 5 p.board l) (turn : q.turn=white) :
    Valid 5 q.board out ∧ (p.turn=white ↔ ms.length%2=0) ∧
    ∀ mode, mass 5 mode q.board out ≤ mass 5 mode p.board l +
      budget mode (ms.length/2) ((ms.length+1)/2) := by
  induction tr with
  | nil =>
    refine ⟨good, by simp [turn], ?_⟩
    intro mode; cases mode <;> simp [budget]
  | @cons p q l out m ms k ok rest ih =>
    obtain ⟨endGood,parity,lim⟩ := ih (valid_step good ok) turn
    change ((!p.turn)=white ↔ ms.length%2=0) at parity
    refine ⟨endGood,?_,?_⟩
    · cases t : p.turn <;> simp [t,white] at * <;> omega
    intro mode
    have a := localBound good ok mode
    have b := lim mode
    simp only [List.length_cons]
    cases t : p.turn <;> cases mode <;> simp [t,white,budget,tariff] at parity a b ⊢ <;> omega


theorem clean {p q : Pos} {l : Labels} {ms : List Move}
    (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (turn : q.turn=white) (mode : Mode) :
    mass 5 mode q.board l ≤ initial mode + budget mode (ms.length/2) ((ms.length+1)/2) := by
  have good : Valid 5 p.board birth := by rcases first with rfl|rfl <;> exact initial_valid _
  have init : mass 5 mode p.board birth = initial mode := by
    rcases first with rfl|rfl <;> cases mode <;> decide +kernel
  simpa only [init] using (history tr good turn).2.2 mode

#print axioms clean
end Chess.Generator.Cpp.PinCost
