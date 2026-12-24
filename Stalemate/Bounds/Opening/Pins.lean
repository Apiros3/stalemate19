import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Chess.Geometry
namespace Chess
open Kind

def Pin (p : Pos) (x : Nat) (a : Sq) : Prop :=
  a ∈ squares ∧ (∃ d z, p.board a = some (d,z) ∧ d ≠ p.turn ∧
    (z=rook ∨ z=bishop ∨ z=queen)) ∧
  between a (p.royal p.turn) (x,home p.turn) = true ∧
  clear (shift p.board (x,home p.turn) (x,front p.turn) (p.turn,pawn))
    a (p.royal p.turn) = true

theorem pinned {p : Pos} (h : stale p = true) {x : Nat}
    (hx : x<8) (live : ready p.board p.turn x = true) : ∃ a, Pin p x a := by
  have hc : inCheck p = false := by
    simpa using (show (!inCheck p) = true from ((Bool.and_eq_true ..).mp h).1)
  exact push_exposes hc (no_push h hx live)

-- A pawn interposing on its own file still interposes after advancing one square.
theorem pin_side {p : Pos} {x : Nat} (hx : x<8) {a : Sq} (ph : Pin p x a)
    (live : ready p.board p.turn x = true)
    (occupied : p.board (p.royal p.turn) = some (p.turn,king)) :
    x ≠ (p.royal p.turn).1 := by
  obtain ⟨_,⟨d,z,atA,_,_⟩,seg,cl⟩ := ph
  have free := (of_decide_eq_true live).2
  let u := (x,front p.turn)
  have hu : u ∈ squares := (mem_squares u).mpr ⟨hx,by simp [u,front]; split <;> decide⟩
  have ha : a ≠ u := by intro h; rw [h] at atA; exact Option.noConfusion (atA.symm.trans free)
  have hk : p.royal p.turn ≠ u := by
    intro h; rw [h] at occupied; exact Option.noConfusion (occupied.symm.trans free)
  intro he
  have hit : between a (p.royal p.turn) u = true := by
    have h₁ : ¬(a.1=x ∧ a.2=front p.turn) := fun j => ha (Prod.ext j.1 j.2)
    have h₂ : ¬((p.royal p.turn).1=x ∧ (p.royal p.turn).2=front p.turn) :=
      fun j => hk (Prod.ext j.1 j.2)
    have adj : (front p.turn + 1 = home p.turn ∨ home p.turn + 1 = front p.turn) := by
      cases p.turn <;> decide
    simp only [between,decide_eq_true_eq,mid,u] at seg ⊢
    left
    rcases seg with g|g|g|g <;> arith
  have h' := (clear_iff ..).mp cl u hu hit
  simp [shift,u] at h'

private theorem onRay {a k : Sq} {x r : Nat}
    (h : between a k (x,r) = true) :
    x=k.1 ∨ r=k.2 ∨ x+r=k.1+k.2 ∨ x+k.2=k.1+r := by
  simp only [between,decide_eq_true_eq] at h
  rcases h with g|g|g|g <;> omega

private theorem nearer_interposes {a b k : Sq} {x y r : Nat}
    (h : between a k (x,r) = true) (f : between b k (y,r) = true)
    (closer : mid x k.1 y) : between a k (y,r) = true := by
  have same : r=k.2 := by
    have ex := onRay h
    have ey := onRay f
    unfold mid at closer
    rcases ex with u|u|u|u <;> rcases ey with v|v|v|v <;> arith
  simp only [between,decide_eq_true_eq,mid] at h closer ⊢
  right; left
  rcases h with g|g|g|g <;> arith

-- Two interposing pawns to the same side of the king cannot both be pinned.
theorem unique_on_side {p : Pos} {x y : Nat} (hy : y<8)
    {a b : Sq} (pa : Pin p x a) (pb : Pin p y b)
    (ly : ready p.board p.turn y = true)
    (closer : mid x (p.royal p.turn).1 y) : False := by
  have h := pa.2.2.1
  have f := pb.2.2.1
  have hit : between a (p.royal p.turn) (y,home p.turn) = true := by
    exact nearer_interposes h f closer
  have hu : (y,home p.turn) ∈ squares :=
    (mem_squares _).mpr ⟨hy,by simp [home]; split <;> decide⟩
  have cl := (clear_iff ..).mp pa.2.2.2 _ hu hit
  have ne : y ≠ x := by unfold mid at closer; omega
  simp [shift,ne,(of_decide_eq_true ly).1] at cl

def liveFiles (b : Board) (c : Side) := files.filter (ready b c)

theorem live_mem {b : Board} {c : Side} {x : Nat} :
    x ∈ liveFiles b c ↔ x<8 ∧ ready b c x = true := by
  simp [liveFiles, files]

theorem ordered (b : Board) (c : Side) : (liveFiles b c).Pairwise (· < ·) := by
  exact List.Pairwise.filter _ (by decide : files.Pairwise (· < ·))

theorem two_pins {p : Pos} (mate : stale p = true)
    (occupied : p.board (p.royal p.turn) = some (p.turn,king)) :
    (liveFiles p.board p.turn).length ≤ 2 := by
  generalize h : liveFiles p.board p.turn = l
  match l with
  | [] | [_] | [_,_] => simp
  | x::y::z::rest =>
    have sort := ordered p.board p.turn
    rw [h] at sort
    simp only [List.pairwise_cons,List.forall_mem_cons] at sort
    have hxy : x<y := sort.1.1
    have hyz : y<z := sort.2.1.1
    obtain ⟨hx,lx⟩ := live_mem.mp (show x ∈ liveFiles p.board p.turn by rw [h]; simp)
    obtain ⟨hy,ly⟩ := live_mem.mp (show y ∈ liveFiles p.board p.turn by rw [h]; simp)
    obtain ⟨hz,lz⟩ := live_mem.mp (show z ∈ liveFiles p.board p.turn by rw [h]; simp)
    obtain ⟨a,pa⟩ := pinned mate hx lx
    obtain ⟨b,pb⟩ := pinned mate hy ly
    obtain ⟨d,pd⟩ := pinned mate hz lz
    have ne := pin_side hy pb ly occupied
    by_cases lt : y < (p.royal p.turn).1
    · exact False.elim (unique_on_side hy pa pb ly (by unfold mid; arith))
    · exact False.elim (unique_on_side hy pd pb ly (by unfold mid; arith))

end Chess
