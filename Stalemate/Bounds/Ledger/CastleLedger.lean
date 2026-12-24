import Stalemate.Bounds.Ledger.JourneyOfficer

/-! Castling rights and a *shared* castling choice for every surviving
    original White officer. These invariants are preserved by the actual
    legal move relation equipped with Ledger.record. -/

namespace Chess.Ledger
open Kind

def Pristine (p : Pos) (l : Labels) : Prop :=
  ∀ sh, p.rights white sh = true →
    (p.board (4,0)=some (white,king) ∧ l (4,0)=birth (4,0)) ∧
    (p.board (corner white sh)=some (white,rook) ∧ l (corner white sh)=birth (corner white sh))

theorem pristine_start : Pristine start birth := by
  intro sh _
  cases sh <;> exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem castle_right {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true)
    (castle : isCastle k m = true) : p.rights p.turn (short m) = true := by
  have ne : k ≠ pawn := by rw [(castle_info ok castle).1]; decide
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,if_neg ne,castle,if_true,castleOK,Bool.and_eq_true] at ps
  exact ps.1.1.1.1.2

theorem home_unchanged {roof : Nat} {p : Pos} {l : Labels} {k : Kind} {m : Move} {x : Sq}
    (home : x.2=0) (noking : ¬ (p.turn=white ∧ k=king)) (src : m.src ≠ x) (dst : m.dst ≠ x) :
    (after p k m).board x=p.board x ∧ record roof p l k m x=l x := by
  by_cases castle : isCastle k m = true
  · have hk := of_decide_eq_true ((Bool.and_eq_true ..).mp castle).1
    have side : p.turn ≠ white := fun h => noking ⟨h,hk⟩
    have nc : x ≠ corner p.turn (short m) := by
      intro eq; rw [eq] at home; simp [corner,back,show p.turn ≠ true from side] at home
    have nt : x ≠ transit p.turn (short m) := by
      intro eq; rw [eq] at home; simp [transit,back,show p.turn ≠ true from side] at home
    simp [after,shift,record,write,castle,nt,nc,Ne.symm src,Ne.symm dst]
  by_cases ep : takeEP p k m = true
  · have off : x ≠ (m.dst.1,m.src.2) := by
      have rank := (of_decide_eq_true ep).2.2.2.2
      intro eq; rw [eq] at home; change m.src.2=0 at home
      split at rank <;> omega
    simp [after,shift,record,write,castle,ep,off,Ne.symm src,Ne.symm dst]
  · simp [after,shift,record,write,castle,ep,Ne.symm src,Ne.symm dst]

theorem pristine_step {roof : Nat} {p : Pos} {l : Labels} {k : Kind} {m : Move}
    (prior : Pristine p l) (ok : allowed p k m = true) :
    Pristine (after p k m) (record roof p l k m) := by
  intro sh right
  simp only [after,Bool.and_eq_true,decide_eq_true_eq] at right
  obtain ⟨old,noking,ncsrc,ncdst⟩ := right
  obtain ⟨⟨hk,tk⟩,hr,tr⟩ := prior sh old
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have nksrc : m.src ≠ (4,0) := by
    intro e
    have src := ok.1.1.1.1.2
    rw [e,hk] at src
    exact noking (by simpa using src.symm)
  have nkdst : m.dst ≠ (4,0) := by
    intro e
    have land := ok.1.1.1.2
    simp [canLand,e,hk] at land
  obtain ⟨bk,lk⟩ := home_unchanged (roof:=roof) (l:=l) rfl noking nksrc nkdst
  obtain ⟨br,lr⟩ := home_unchanged (roof:=roof) (l:=l) rfl noking ncsrc ncdst
  exact ⟨⟨bk.trans hk,lk.trans tk⟩,br.trans hr,lr.trans tr⟩

theorem castle_unmoved {p : Pos} {k : Kind} {m : Move} {l : Labels}
    (prior : Pristine p l) (ok : allowed p k m = true)
    (side : p.turn=white) (castle : isCastle k m = true) :
    l m.src = birth (4,0) ∧ l (corner white (short m)) = birth (corner white (short m)) := by
  have right := castle_right ok castle
  rw [side] at right
  have clean := prior _ right
  rw [(castle_info ok castle).2.1,side]
  exact ⟨clean.1.2,clean.2.2⟩

/-- Where to start an ordinary walk after charging for the one common castle. -/
def refSquare (mode : Option Bool) (z : Sq) : Sq :=
  match mode with
  | none => z
  | some sh =>
    if z=(4,0) then (if sh then 6 else 2,0)
    else if z=corner white sh then transit white sh else z

def refCost (mode : Option Bool) (z : Sq) : Nat :=
  match mode with
  | none => 0
  | some _ => if z=(4,0) then 1 else 0

def Tracked (mode : Option Bool) (s : Sq) (z : Kind) (a : Label) : Prop :=
  ∃ n, Walk z (refSquare mode a.origin) s n ∧ refCost mode a.origin + n = a.paid

def Shared (mode : Option Bool) (p : Pos) (l : Labels) : Prop :=
  ∀ s z, p.board s = some (white,z) → (l s).origin.2=0 → Tracked mode s z (l s)

theorem shared_start : Shared none start birth := by
  intro s z occ rank
  have inside := (officer_journey ((initial_valid 0).path _ _ occ) rank).1
  exact ⟨0,.initial inside,rfl⟩

theorem Shared.none_of_right {mode : Option Bool} {p : Pos} {l : Labels}
    (h : Shared mode p l) (clean : Pristine p l) (sh : Bool) (right : p.rights white sh = true) :
    mode = none := by
  obtain ⟨kingAt,label⟩ := (clean sh right).1
  obtain ⟨n,_,pay⟩ := h _ _ kingAt (by rw [label]; rfl)
  cases mode with
  | none => rfl
  | some sh' => simp [label,birth,refCost] at pay

/-- Exhaustive preimages of a surviving piece. En passant only erases a
    piece and thus introduces no additional type of preimage. -/
theorem occupied_record {roof : Nat} {p : Pos} {k : Kind} {m : Move} {l : Labels} {s : Sq} {u : Man}
    (ok : allowed p k m = true) (occ : (after p k m).board s = some u) :
    (p.board s=some u ∧ s ≠ m.src ∧
      (isCastle k m = true → s ≠ corner p.turn (short m)) ∧ record roof p l k m s = l s) ∨
    (s=m.dst ∧ u=(p.turn,if promotes p.turn k m.dst then m.promote else k) ∧
      record roof p l k m s = (l m.src).add 1 (fee roof p k m)) ∨
    (isCastle k m=true ∧ s=transit p.turn (short m) ∧ u=(p.turn,rook) ∧
      record roof p l k m s = (l (corner p.turn (short m))).add 0 0) := by
  simp only [after] at occ
  by_cases castle : isCastle k m = true
  · have dst := (castle_info ok castle).2.2.1
    have diff : corner p.turn (short m) ≠ m.dst := by rw [dst]; cases short m <;> simp [corner]
    by_cases atR : s=transit p.turn (short m)
    · right; right
      simp [shift,castle,atR] at occ
      exact ⟨castle,atR,occ.symm,by simp [record,write,castle,atR,diff]⟩
    by_cases atD : s=m.dst
    · right; left
      have neq : s ≠ corner p.turn (short m) := by rw [atD]; exact Ne.symm diff
      subst s
      simp [shift,castle,atR,neq] at occ
      exact ⟨rfl,occ.symm,by simp [record,write,castle,atR]⟩
    · left
      simp [shift,castle,atR,atD] at occ
      exact ⟨occ.2.2,occ.2.1,fun _ => occ.1,by simp [record,write,castle,atR,atD]⟩
  simp only [if_neg castle] at occ
  have prev : shift p.board m.src m.dst
      (p.turn,if promotes p.turn k m.dst then m.promote else k) s = some u := by
    split at occ
    · by_cases erase : s=(m.dst.1,m.src.2)
      · simp [erase] at occ
      · simpa only [if_neg erase] using occ
    · exact occ
  by_cases atD : s=m.dst
  · simp [shift,atD] at prev
    exact .inr (.inl ⟨atD,prev.symm,by simp [record,write,castle,atD]⟩)
  · simp [shift,atD] at prev
    exact .inl ⟨prev.2,prev.1,fun c => (castle c).elim,by simp [record,write,castle,atD]⟩

inductive Trace (roof : Nat) : Pos → Labels → List Move → Pos → Labels → Prop where
  | nil {p : Pos} {l : Labels} : Trace roof p l [] p l
  | cons {p q : Pos} {l out : Labels} {m : Move} {ms : List Move} {k : Kind}
      (ok : allowed p k m = true) (rest : Trace roof (after p k m) (record roof p l k m) ms q out) :
      Trace roof p l (m::ms) q out

def advanceCastle (mode : Option Bool) (p : Pos) (k : Kind) (m : Move) : Option Bool :=
  if p.turn=white ∧ isCastle k m=true then some (short m) else mode

theorem shared_step {roof : Nat} {p : Pos} {l : Labels} {k : Kind} {m : Move} {mode : Option Bool}
    (good : Valid roof p.board l) (clean : Pristine p l) (share : Shared mode p l)
    (ok : allowed p k m = true) :
    Shared (advanceCastle mode p k m) (after p k m) (record roof p l k m) := by
  intro s z occ rank
  rcases occupied_record (roof:=roof) (l:=l) ok occ with
    ⟨old,nS,nC,tag⟩ | ⟨dst,e,tag⟩ | ⟨castle,atR,e,tag⟩
  · rw [tag] at rank ⊢
    have prev := share _ _ old rank
    unfold advanceCastle
    split
    · next hit =>
        obtain ⟨side,castle⟩ := hit
        have right := castle_right ok castle
        rw [side] at right
        have fresh := share.none_of_right clean _ right
        obtain ⟨⟨kingAt,kingEq⟩,rookAt,rookEq⟩ := clean _ right
        have neK : (l s).origin ≠ (4,0) := by
          intro eq
          apply nS
          rw [(castle_info ok castle).2.1,side]
          exact good.distinct _ (4,0) _ _ old kingAt (by rw [kingEq]; exact eq)
        have neR : (l s).origin ≠ corner white (short m) := by
          intro eq
          apply nC castle
          rw [side]
          exact good.distinct _ _ _ _ old rookAt (by rw [rookEq]; exact eq)
        simpa only [Tracked,refSquare,refCost,fresh,if_neg neK,if_neg neR] using prev
    · exact prev
  · rw [tag] at rank ⊢
    change (l m.src).origin.2=0 at rank
    have side : p.turn=white := (congrArg Prod.fst e).symm
    have src : p.board m.src = some (white,k) := by
      rw [←side]
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ok.1.1.1.1.2
    have np := (officer_journey (good.path _ _ src) rank).2.2.1
    have kind : z=k := by simpa [promotes,np] using congrArg Prod.snd e
    subst z
    subst s
    by_cases castle : isCastle k m=true
    · obtain ⟨hk,_,atK,_⟩ := castle_info ok castle
      have home := (castle_unmoved clean ok side castle).1
      rw [home,atK,side]
      have mem : (if short m then 6 else 2,0) ∈ squares := by cases short m <;> decide
      simp only [Tracked,Label.add,birth,advanceCastle,if_pos (And.intro side castle),
        refSquare,refCost,if_pos rfl,white,back]
      exact ⟨0,.initial mem,rfl⟩
    · have step := ordinary_step ok side np castle
      obtain ⟨n,path,cost⟩ := share _ _ src rank
      simp only [advanceCastle,if_neg (show ¬ (p.turn=white ∧ isCastle k m=true) from fun h => castle h.2)]
      exact ⟨n+1,.last path step,by simp [Label.add,←Nat.add_assoc,cost]⟩
  · rw [tag]
    have side : p.turn=white := (congrArg Prod.fst e).symm
    have kind : z=rook := congrArg Prod.snd e
    have home := (castle_unmoved clean ok side castle).2
    subst z
    rw [atR,side,home]
    have mem : transit white (short m) ∈ squares := by cases short m <;> decide
    have ne : corner white (short m) ≠ (4,0) := by cases short m <;> decide
    simp only [Tracked,advanceCastle,if_pos (And.intro side castle),Label.add,birth,
      refSquare,refCost,if_neg ne,if_pos rfl]
    exact ⟨0,.initial mem,rfl⟩

/-- The shared choice changes only on an actual white castle. Such a
    change requires that the previous value be none. -/
theorem before_castle {mode : Option Bool} {p : Pos} {l : Labels} {k : Kind} {m : Move}
    (clean : Pristine p l) (share : Shared mode p l) (ok : allowed p k m = true)
    (side : p.turn=white) (castle : isCastle k m=true) :
    mode=none ∧ l m.src = birth (4,0) ∧
      l (corner white (short m)) = birth (corner white (short m)) := by
  have right := castle_right ok castle
  rw [side] at right
  exact ⟨share.none_of_right clean _ right,castle_unmoved clean ok side castle⟩

theorem Trace.shared {roof : Nat} {p q : Pos} {l out : Labels} {ms : List Move}
    (run : Trace roof p l ms q out) {mode : Option Bool}
    (good : Valid roof p.board l) (clean : Pristine p l) (share : Shared mode p l) :
    Pristine q out ∧ ∃ final, Shared final q out ∧ (mode ≠ none → final=mode) := by
  induction run generalizing mode with
  | nil => exact ⟨clean,mode,share,fun _ => rfl⟩
  | @cons p q l out m ms k ok _ ih =>
    have nxt := shared_step good clean share ok
    obtain ⟨safe,t,last,persist⟩ := ih (valid_step good ok) (pristine_step clean ok) nxt
    refine ⟨safe,t,last,?_⟩
    intro nonempty
    have same : advanceCastle mode p k m = mode := by
      unfold advanceCastle
      split
      · next h => exact (nonempty (before_castle clean share ok h.1 h.2).1).elim
      · rfl
    rw [same] at persist
    exact persist nonempty

theorem Trace.from_start {roof : Nat} {p q : Pos} {out : Labels} {ms : List Move}
    (run : Trace roof p birth ms q out) (first : p=start ∨ p=darkStart) :
    Pristine q out ∧ ∃ mode, Shared mode q out := by
  have clean : Pristine p birth := by rcases first with rfl|rfl <;> exact pristine_start
  have share : Shared none p birth := by rcases first with rfl|rfl <;> exact shared_start
  have good : Valid roof p.board birth := by rcases first with rfl|rfl <;> exact initial_valid _
  obtain ⟨safe,t,res,_⟩ := run.shared good clean share
  exact ⟨safe,t,res⟩

theorem Trace.pre_castle {roof : Nat} {p q : Pos} {out : Labels} {ms : List Move} {k : Kind} {m : Move}
    (run : Trace roof p birth ms q out) (first : p=start ∨ p=darkStart)
    (ok : allowed q k m = true) (side : q.turn=white) (castle : isCastle k m=true) :
    Shared none q out ∧ out m.src = birth (4,0) ∧
      out (corner white (short m)) = birth (corner white (short m)) := by
  obtain ⟨safe,t,res⟩ := run.from_start first
  obtain ⟨eq,h⟩ := before_castle safe res ok side castle
  exact ⟨eq ▸ res,h⟩

/-- One and the same castle reference is used by all surviving original
    officers for any admissible table of ordinary distances. -/
theorem Shared.price {mode : Option Bool} {p : Pos} {l : Labels}
    (share : Shared mode p l) {d : Kind → Sq → Sq → Nat} (good : Admissible d)
    {s : Sq} {z : Kind} (occ : p.board s=some (white,z)) (rank : (l s).origin.2=0) :
    refCost mode (l s).origin + d z (refSquare mode (l s).origin) s ≤ (l s).paid := by
  obtain ⟨n,w,cost⟩ := share _ _ occ rank
  have bound := w.lower good
  omega

#print axioms Trace.from_start
#print axioms Trace.pre_castle
#print axioms Shared.price

end Chess.Ledger
