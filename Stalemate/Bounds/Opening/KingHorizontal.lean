import Stalemate.Bounds.Opening.Gate
namespace Chess
open Kind

theorem barrier_tight {q : Pos} (turn : q.turn=white) (mate : stale q = true)
    (g : Barrier q) (rank : (q.royal q.turn).2 = home q.turn) (k : q.board (q.royal q.turn) = some (q.turn,king))
    {x y : Nat} (hx : x<8) (hy : y<8)
    (lx : ready q.board q.turn x = true) (ly : ready q.board q.turn y = true)
    (lt : x<y) : False := by

  · obtain ⟨a,pa,j,atA,kindA⟩ := horizontal_pinned mate rank hx lx
    obtain ⟨b,pb,i,atB,kindB⟩ := horizontal_pinned mate rank hy ly
    have ne := distinct pa pb (opposite hx hy lx ly lt pa pb k)
    obtain ⟨u,uq⟩ := g.queenOnly
    have sole : ∀ v n z, Pin q n v → q.board v = some (!q.turn,z) →
        (z=rook ∨ z=queen) → v=u := by
      intro v n z pn occ o
      have one := (horizontal_line rank pn.2.2.1).1
      rw [turn] at one occ
      rcases o with rfl|rfl
      · rcases g.rooks v pn.1 occ with h|h <;> simp [h,home,white] at one
      · exact uq v pn.1 occ
    exact ne ((sole a x j pa atA kindA).trans (sole b y i pb atB kindB).symm)
theorem barrier_limit {q : Pos} (turn : q.turn=white) (mate : stale q = true)
    (h : Barrier q) (rank : (q.royal q.turn).2 = home q.turn) (k : q.board (q.royal q.turn) = some (q.turn,king)) :
    (liveFiles q.board q.turn).length ≤ 1 := by
  generalize e : liveFiles q.board q.turn = l
  match l with
  | [] | [_] => simp
  | x::y::rest =>
    have sort := ordered q.board q.turn
    rw [e] at sort
    simp only [List.pairwise_cons,List.forall_mem_cons] at sort
    have hxy : x<y := sort.1.1
    obtain ⟨hx,lx⟩ := live_mem.mp (show x ∈ liveFiles q.board q.turn by rw [e]; simp)
    obtain ⟨hy,ly⟩ := live_mem.mp (show y ∈ liveFiles q.board q.turn by rw [e]; simp)
    exact (barrier_tight turn mate h rank k hx hy lx ly hxy).elim

/-- With seven plies remaining and at least seven ready pawns, placing
    the king on the rank of its own pawns forces an intact home rank
    in the sense of Clean. -/
theorem king_horizontal {p q : Pos} {ms : List Move}
    (t : Tight p white) (g : Guard p) (clean : Clean p)
    (high : ∀ a ∈ squares, p.board a = some (black,pawn) → 4 ≤ a.2)
    (run : play p ms = some q) (len : ms.length=7)
    (live : 7 ≤ (liveFiles p.board white).length) (turn : q.turn=white)
    (mate : stale q = true) (occ : q.board (q.royal q.turn) = some (q.turn,king))
    (rank : (q.royal white).2=1) : Clean q := by
  have due : entryDue p = 1 := by simp [entryDue,t.station,back,white]
  have used : entryDue q = 0 := by simp [entryDue,rank]
  have bound := two_pins mate occ
  rw [turn] at bound
  change filesLeft q ≤ 2 at bound
  change 7 ≤ filesLeft p at live
  rcases one_spare g clean high run (by omega) with h|b
  · exact h
  · have limit := barrier_limit turn mate b (by rw [turn]; exact rank) occ
    rw [turn] at limit
    change filesLeft q ≤ 1 at limit
    exact (basic_tail run (by omega)).1 clean

#print axioms king_horizontal
end Chess
