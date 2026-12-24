import Stalemate.Generation.Keys.KeyFacts

/-! Unconditional blockers read from a row. Absence from the list does
    not assert freedom to move. Additional blocked pawn fronts may be
    forced after checking exact pins. -/
namespace Chess.Keys
open Kind Ledger Endpoint Reconstruct

def royalSquare (key : List Int) := endpoint key (4,0)

def ordinary (key : List Int) (a : Sq) : Bool :=
  decide (a.2=1 ∧ get key a < 64)

def mustStop (k s : Sq) : Bool :=
  decide (s.1=k.1 ∨ (s.2≠k.2 ∧ diag s k=false))

def fronts (key : List Int) : List Sq :=
  let k := royalSquare key
  let occ := survivors key
  ((active key).filter fun a => ordinary key a &&
    mustStop k (endpoint key a) && !occ.contains (ahead (endpoint key a))).map
      (fun a => ahead (endpoint key a))

variable {a s t : Sq} {q : Pos} {l : Labels}

theorem king_eq (g : Valid 5 q.board l) (h : Terminal q) :
    royalSquare (signature q l) = q.royal white := by
  have e := (endpoint_origin g (h.bounds white) (h.royals white)).2
  rw [royal_origin g h] at e
  exact e

theorem ordinary_pawn (g : Valid 5 q.board l)
    (ha : a ∈ active (signature q l)) (ord : ordinary (signature q l) a = true) :
    q.board (endpoint (signature q l) a) = some (white,pawn) := by
  obtain ⟨hs,orig,z,own⟩ := located ha
  obtain ⟨rank,small⟩ := of_decide_eq_true ord
  have e := position g hs own
  rw [orig] at e
  rw [e] at small
  by_cases p : z=pawn
  · rw [own,p]
  · simp only [encode,if_pos (show a.2=1 ∧ z≠pawn from ⟨rank,p⟩)] at small
    split at small <;> repeat first | split at small | omega

theorem stop_sound (h : Terminal q) (stop : mustStop (q.royal white) s=true) :
    ¬∃ a, AbsolutePin q s a ∧ s.1≠(q.royal white).1 := by
  rintro ⟨a,pin,ne⟩
  have line := pin.2.2.1
  rw [h.whiteTurn] at line
  obtain ⟨side,nd⟩ := (of_decide_eq_true stop).resolve_left ne
  simp only [diag,decide_eq_false_iff_not] at nd
  simp only [between,decide_eq_true_eq] at line
  omega

theorem front_enemy (g : Valid 5 q.board l) (h : Terminal q) {t : Sq}
    (mem : t ∈ fronts (signature q l)) : t ∈ squares ∧ Enemy q t := by
  simp only [fronts,List.mem_map,List.mem_filter,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at mem
  obtain ⟨a,⟨ha,⟨ord,stop⟩,clear⟩,rfl⟩ := mem
  have occ := ordinary_pawn g ha ord
  have hs := (located ha).1
  have next : ahead (endpoint (signature q l) a) ∈ squares := by
    have bound := h.pawns _ hs occ
    exact (mem_squares _).mpr ⟨((mem_squares _).mp hs).1,by simp only [ahead]; omega⟩
  rw [king_eq g h] at stop
  exact ⟨next,h.blocker hs occ (fun own => clear ((survivor_iff g _).mpr ⟨next,own⟩))
    (stop_sound h stop)⟩

#print axioms king_eq
#print axioms front_enemy
end Chess.Keys
