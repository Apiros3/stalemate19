import Stalemate.Bounds.Ledger.DefenderPrice

/-! Charge only survivors. A White victim charge is retained when its
    pawn survives. On the capture ply, the eliminated Black piece has
    already paid at least that charge. The potential is Black's total
    paid moves plus White's retained charges, without overlap. -/
namespace Chess.Ledger.Defence
open Kind

def val (_s : Sq) (u : Option Man) (l : Label) : Int :=
  match u with
  | none => 0
  | some (true,_) => l.gifts
  | some (false,_) => l.paid

def sum (b : Board) (l : Labels) :=
  (squares.map (fun a => val a (b a) (l a))).sum

/- The following three delta lemmas specialize the ledger identities
   to this potential. Castling's second write costs zero. -/
theorem erase_sum (b : Board) (l : Labels) {s : Sq}
    (hs : s ∈ squares) :
    sum (fun a => if a=s then none else b a) l =
      sum b l - val s (b s) (l s) := by
  unfold sum
  have h := replace_sum (f:=fun a => val a (b a) (l a))
    (g:=fun a => val a (if a=s then none else b a) (l a))
    squares_once hs (by intro a ne; simp only [if_neg ne])
  simpa only [ite_true,show val s none (l s) = 0 from rfl,Int.add_zero] using h

theorem jump_sum (b : Board) (l : Labels)
    {s t : Sq} (u : Man) (pay offer : Nat) (hs : s ∈ squares) (ht : t ∈ squares)
    (ne : s ≠ t) :
    sum (shift b s t u) (write l s t pay offer) =
      sum b l - val s (b s) (l s) -
      val t (b t) (l t) + val t (some u) ((l s).add pay offer) := by
  let b' : Board := fun a => if a=s then none else b a
  have move := replace_sum (f:=fun a => val a (b' a) (l a))
    (g:=fun a => val a (shift b s t u a) (write l s t pay offer a))
    squares_once ht (by intro a d; simp only [b',shift,write,if_neg d])
  have wiped : (squares.map (fun a => val a (b' a) (l a))).sum =
      sum b l - val s (b s) (l s) := erase_sum b l hs
  rw [wiped] at move
  simpa only [b',write,shift,ite_true,if_neg (Ne.symm ne)] using move

theorem rook_delta {p : Pos} {m : Move} {k : Kind} (ok : allowed p k m = true)
    (cs : isCastle k m = true) 
    (l : Labels) :
    let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
    let s := corner p.turn (short m)
    let t := transit p.turn (short m)
    sum (shift b s t (p.turn,rook)) (write l s t 0 0) = sum b l := by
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
  rw [jump_sum _ _ _ _ _ hs ht st,i,j]
  have eq : val t (some (p.turn,rook)) ((l s).add 0 0) =
      val s (some (p.turn,rook)) (l s) := by
    cases p.turn <;> simp [val,Label.add,zone,s,t,corner,transit]
  rw [eq]
  simp [val]
theorem master_change (roof : Nat) {p : Pos} {k : Kind} {m : Move}
    (l : Labels) (ok : allowed p k m = true) :
    let v := victim p k m
    sum (after p k m).board (record roof p l k m) =
    sum p.board l - val m.src (some (p.turn,k)) (l m.src)
      - val v (p.board v) (l v)
      + val m.dst (some (p.turn,bornKind p k m))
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
  have reg := jump_sum p.board l (p.turn,bornKind p k m) 1 (fee roof p k m) hs ht ne
  change sum b u = _ at reg
  rw [src,payment] at reg
  intro v
  by_cases ep : takeEP p k m = true
  · obtain ⟨hk,empty,_,hv,ns,nt,_⟩ := ep_facts ok ep
    have noc : isCastle k m = false := by simp [isCastle,hk]
    simp only [after,record,noc,ep,if_true,Bool.false_eq_true,if_false]
    change sum (fun a => if a=(m.dst.1,m.src.2) then none else b a) u = _
    rw [erase_sum _ _ hv,reg,empty]
    have ee : v=(m.dst.1,m.src.2) := if_pos ep
    have bu : b (m.dst.1,m.src.2) = p.board (m.dst.1,m.src.2) := by simp [b,shift,ns,nt]
    have uu : u (m.dst.1,m.src.2) = l (m.dst.1,m.src.2) := by simp [u,write,nt]
    rw [bu,uu,←ee]
    have zero : val m.dst none (l m.dst) = 0 := rfl
    rw [zero]
    unfold v; omega
  · have actual : sum (after p k m).board (record roof p l k m) = sum b u := by
      simp only [after,record,if_neg ep]
      by_cases cs : isCastle k m = true
      · simp only [cs,if_true]; exact rook_delta ok cs u
      · simp only [if_neg cs]; rfl
    have eq : v=m.dst := if_neg ep
    rw [actual,eq]
    simpa only [victim,if_neg ep] using reg


theorem removed {roof : Nat} {s : Sq} {l : Label} {z : Kind}
    (h : Journey roof s (black,z) l) (cap : roof ≤ 5) : zone roof s ≤ l.paid := by
  unfold zone
  split
  · next away =>
    generalize e : (black,z) = u at h
    cases h with
    | initial home =>
      rw [←e] at home
      have ranks : s.2=2 ∨ s.2=3 ∨ s.2=4 ∨ s.2=5 := by omega
      rcases ranks with h|h|h|h <;> simp [start,h] at home
    | moved => simp [Label.add]
    | joint =>
      simp [transit,back] at away
      split at away <;> omega
  · omega

theorem local_sum {roof : Nat} {p : Pos} {k : Kind} {m : Move} {l : Labels}
    (g : Valid roof p.board l) (ok : allowed p k m=true) (cap : roof ≤ 5) :
    sum (after p k m).board (record roof p l k m) ≤ sum p.board l +
      (if p.turn then 0 else 1) := by
  rw [master_change roof l ok]
  rcases enemy_only ok with empty|⟨z,taken⟩
  · rw [empty]
    cases p.turn <;> simp [val,mark,empty,Label.add] <;> omega
  · cases turn : p.turn
    · rw [turn] at taken
      rw [taken]
      simp [val,Label.add]; omega
    · rw [turn] at taken
      have h := removed (g.path _ _ taken) cap
      rw [taken]
      simp [val,Label.add,mark,taken]; omega

theorem trace_sum {roof : Nat} {p q : Pos} {l out : Labels} {ms : List Move}
    (tr : Trace roof p l ms q out) (good : Valid roof p.board l) (cap : roof ≤ 5) :
    sum q.board out ≤ sum p.board l +
      (↑((ms.length + (if p.turn then 0 else 1))/2 : Nat) : Int) := by
  induction tr with
  | nil => omega
  | @cons p _ _ _ _ _ _ ok _ ih =>
    have lim := ih (valid_step good ok)
    have h := local_sum good ok cap
    cases t : p.turn <;> simp [after,t] at lim h ⊢ <;> omega

def Symmetric (l r : Labels) : Prop := ∀ s, (l s).paid = (r (mirrorSq s)).paid

theorem write_symm {l r : Labels} (h : Symmetric l r) (s t : Sq) (n a b : Nat) :
    Symmetric (write l s t n a) (write r (mirrorSq s) (mirrorSq t) n b) := by
  intro x
  by_cases atT : x=t
  · subst x; simp [write,Label.add,h s]
  · simpa [write,atT] using h x

theorem record_symm {l r : Labels} (h : Symmetric l r)
    (roof : Nat) (p : Pos) (k : Kind) (m : Move) :
    Symmetric (record roof p l k m) (record roof (mirror p) r k (mirrorMove m)) := by
  have castle : isCastle k (mirrorMove m) = isCastle k m := rfl
  have cornerTurn : corner (mirror p).turn (short (mirrorMove m)) =
      mirrorSq (corner p.turn (short m)) := by
    change corner (!p.turn) (short m) = _
    cases p.turn <;> rfl
  have transitTurn : transit (mirror p).turn (short (mirrorMove m)) =
      mirrorSq (transit p.turn (short m)) := by
    change transit (!p.turn) (short m) = _
    cases p.turn <;> rfl
  simp only [record,cornerTurn,transitTurn,castle]
  split
  · exact write_symm (write_symm h _ _ _ _ _) _ _ _ _ _
  · exact write_symm h _ _ _ _ _

theorem mirror_trace {roof : Nat} {p q : Pos} {l out r : Labels} {ms : List Move}
    (tr : Trace roof p l ms q out) (safe : ∀ c, p.royal c ∈ squares) (sym : Symmetric l r) :
    ∃ y, Trace roof (mirror p) r (ms.map mirrorMove) (mirror q) y ∧ Symmetric out y := by
  induction tr generalizing r with
  | nil => exact ⟨r,.nil,sym⟩
  | @cons p _ l _ m _ k ok _ ih =>
    have step : move? p m = some (after p k m) := step_iff.mpr ⟨k,ok,rfl⟩
    obtain ⟨mv,bounds⟩ := mirror_step step safe
    obtain ⟨z,legal,eq⟩ := step_iff.mp mv
    have same : z=k := by
      have old := ok
      have new := legal
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at old new
      have src := new.1.1.1.1.2
      change mirrorBoard p.board (mirrorSq m.src)=_ at src
      rw [mirror_board,old.1.1.1.1.2] at src
      simpa [mirrorMan,mirror] using src.symm
    subst z
    obtain ⟨y,rest,agree⟩ := ih bounds (record_symm sym roof p k m)
    rw [←eq] at rest
    exact ⟨y,.cons legal rest,agree⟩

theorem price_of_trace {roof : Nat} {p q : Pos} {out : Labels} {ms : List Move}
    (tr : Trace roof p birth ms q out) (first : p=start ∨ p=darkStart)
    {s : Sq} {z : Kind} (occ : q.board s=some (black,z)) :
    defenderPrice s z ≤ (out s).paid := by
  have bounds : ∀ c, p.royal c ∈ squares := by
    intro c; rcases first with rfl|rfl <;> cases c <;> decide
  have init : mirror p=start ∨ mirror p=darkStart := by
    rcases first with rfl|rfl
    · exact .inr mirror_start
    · exact .inl (by rw [←mirror_start,mirror_involutive])
  obtain ⟨y,mt,agree⟩ := mirror_trace (r:=birth) tr bounds (fun _ => rfl)
  have good : Valid roof (mirror p).board birth := by
    rcases init with a|a <;> rw [a] <;> exact initial_valid _
  obtain ⟨fin,_⟩ := mt.labor good
  obtain ⟨_,cs,share⟩ := mt.from_start init
  rw [agree]
  apply price_bound fin share
  change mirrorBoard q.board (mirrorSq s)=_
  rw [mirror_board,occ]; rfl

def retained (q : Pos) (l : Labels) (s : Sq) : Int :=
  match q.board s with
  | some (true,_) => (l s).gifts
  | _ => 0

theorem combined {roof : Nat} {p q : Pos} {out : Labels} {ms : List Move}
    (tr : Trace roof p birth ms q out) (first : p=start ∨ p=darkStart) (cap : roof ≤ 5) :
    total (priceAt q) + total (retained q out) ≤ (↑((ms.length+1)/2 : Nat) : Int) := by
  have good : Valid roof p.board birth := by
    rcases first with rfl|rfl <;> exact initial_valid _
  have zero : sum p.board birth=0 := by
    rcases first with rfl|rfl <;> decide +kernel
  have lim := trace_sum tr good cap
  rw [zero] at lim
  rw [add_total]
  apply Int.le_trans (b:=sum q.board out)
  · apply mono_total
    intro s _
    cases eq : q.board s with
    | none => simp [val,priceAt,retained,eq]
    | some u =>
      obtain ⟨c,z⟩ := u
      cases c with
      | true => simp [val,priceAt,retained,eq]
      | false =>
        have bound := price_of_trace tr first eq
        simp [val,priceAt,retained,eq]
        exact bound
  · split at lim <;> omega

#print axioms combined
end Chess.Ledger.Defence
