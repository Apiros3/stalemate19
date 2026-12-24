import Stalemate.Generation.Keys.KeyStrong

/-! Check also the first square beyond a pawn toward a possible slider.
    Any friendly man there rules out a pin on that line. -/
namespace Chess.Keys
open Kind Ledger Endpoint Reconstruct

def extendCoord (k s : Nat) : Nat := if k=s then s else if k<s then s+1 else s-1

def extendSquare (k s : Sq) : Sq := (extendCoord k.1 s.1,extendCoord k.2 s.2)

def blocked (occ : List Sq) (k s : Sq) : Bool :=
  mandatory occ k s || occ.contains (extendSquare k s)

def fullFronts (key : List Int) : List Sq :=
  let k := royalSquare key
  let occ := survivors key
  ((active key).filter fun a => ordinary key a &&
    blocked occ k (endpoint key a) && !occ.contains (ahead (endpoint key a))).map
      (fun a => ahead (endpoint key a))

variable {a s t : Sq} {q : Pos} {l : Labels}

theorem extend_unique {k : Sq} (nearby : Near s a) (onLine : between a k s = true) :
    extendSquare k s = a := by
  simp only [between,mid,decide_eq_true_eq] at onLine
  unfold Near at nearby
  apply Prod.ext <;> simp only [extendSquare,extendCoord] <;> split <;>
    repeat first | split | omega

theorem blocked_sound (g : Valid 5 q.board l) (h : Terminal q) (hs : s ∈ squares)
    (need : blocked (survivors (signature q l)) (q.royal white) s=true) :
    ¬∃ a, AbsolutePin q s a ∧ s.1≠(q.royal white).1 := by
  rintro ⟨a,pin,ne⟩
  simp only [blocked,Bool.or_eq_true,List.contains_iff_mem] at need
  rcases need with must|guard
  · exact mandatory_sound g h hs must ⟨a,pin,ne⟩
  · obtain ⟨u,_,n,b,no⟩ := (h.screen (occ:=Friendly q) (fun _ a => a) hs pin).2
    rw [extend_unique n b] at guard
    exact no ((survivor_iff g u).mp guard).2

theorem fullFront_enemy (g : Valid 5 q.board l) (h : Terminal q) {t : Sq}
    (mem : t ∈ fullFronts (signature q l)) : t ∈ squares ∧ Enemy q t := by
  simp only [fullFronts,List.mem_map,List.mem_filter,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at mem
  obtain ⟨a,⟨ha,⟨ord,stop⟩,clear⟩,rfl⟩ := mem
  have occ := ordinary_pawn g ha ord
  have hs := (located ha).1
  have next : ahead (endpoint (signature q l) a) ∈ squares := by
    have bound := h.pawns _ hs occ
    exact (mem_squares _).mpr ⟨((mem_squares _).mp hs).1,by simp only [ahead]; omega⟩
  rw [king_eq g h] at stop
  exact ⟨next,h.blocker hs occ (fun own => clear ((survivor_iff g _).mpr ⟨next,own⟩))
    (blocked_sound g h hs stop)⟩

#print axioms fullFront_enemy
end Chess.Keys
