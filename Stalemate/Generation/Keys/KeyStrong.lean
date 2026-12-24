import Stalemate.Generation.Keys.KeyFronts

/-! If a horizontal or diagonal pin has no room beyond a pawn, or a
    friend blocks the inner segment, it cannot waive the blocker. -/
namespace Chess.Keys
open Kind Ledger Endpoint Reconstruct

def edge (k s : Sq) : Bool :=
  decide ((s.1=0 ∧ k.1>s.1) ∨ (s.1=7 ∧ k.1<s.1) ∨
      (s.2=0 ∧ k.2>s.2) ∨ (s.2=7 ∧ k.2<s.2))

def mandatory (occ : List Sq) (k s : Sq) : Bool :=
  mustStop k s || edge k s || occ.any (between s k)

def strongFronts (key : List Int) : List Sq :=
  let k := royalSquare key
  let occ := survivors key
  ((active key).filter fun a => ordinary key a &&
    mandatory occ k (endpoint key a) && !occ.contains (ahead (endpoint key a))).map
      (fun a => ahead (endpoint key a))

variable {a s t : Sq} {q : Pos} {l : Labels}

theorem edge_free (ha : a ∈ squares) {k : Sq} (mid : between a k s = true) :
    edge k s = false := by
  obtain ⟨fa,ra⟩ := (mem_squares _).mp ha
  simp only [between,Chess.mid,decide_eq_true_eq] at mid
  unfold edge; apply decide_eq_false
  rcases mid with one|two|three|four <;> omega

theorem mandatory_sound (g : Valid 5 q.board l) (h : Terminal q)
    (hs : s ∈ squares) (needed : mandatory (survivors (signature q l)) (q.royal white) s=true) :
    ¬∃ a, AbsolutePin q s a ∧ s.1≠(q.royal white).1 := by
  rintro ⟨a,pin,ne⟩
  simp only [mandatory,Bool.or_eq_true,List.any_eq_true] at needed
  rcases needed with (must|bad)|⟨t,mem,line⟩
  · exact stop_sound h must ⟨a,pin,ne⟩
  · have inLine := pin.2.2.1
    rw [h.whiteTurn] at inLine
    rw [edge_free pin.1 inLine] at bad
    contradiction
  · obtain ⟨ht,own⟩ := (survivor_iff g t).mp mem
    exact (h.screen (occ:=Friendly q) (fun _ present => present) hs pin).1 t ht line own

theorem strongFront_enemy (g : Valid 5 q.board l) (h : Terminal q) {t : Sq}
    (mem : t ∈ strongFronts (signature q l)) : t ∈ squares ∧ Enemy q t := by
  simp only [strongFronts,List.mem_map,List.mem_filter,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at mem
  obtain ⟨a,⟨ha,⟨ord,stop⟩,clear⟩,rfl⟩ := mem
  have occ := ordinary_pawn g ha ord
  have hs := (located ha).1
  have next : ahead (endpoint (signature q l) a) ∈ squares := by
    have bound := h.pawns _ hs occ
    exact (mem_squares _).mpr ⟨((mem_squares _).mp hs).1,by simp only [ahead]; omega⟩
  rw [king_eq g h] at stop
  exact ⟨next,h.blocker hs occ (fun own => clear ((survivor_iff g _).mpr ⟨next,own⟩))
    (mandatory_sound g h hs stop)⟩

#print axioms strongFront_enemy
end Chess.Keys
