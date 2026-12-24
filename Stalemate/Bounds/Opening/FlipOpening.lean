import Stalemate.Chess.MirrorDef
import Stalemate.Bounds.Opening.Clean
import Stalemate.Bounds.Opening.GuardOpening
import Stalemate.Chess.Minimum

namespace Chess
open Kind

/-! The first move of each side. Overapproximate the legal moves by ignoring
    self-check. Check that no candidate pawn reaches its promotion rank. -/
private def flipAll (p : Pos) (test : Pos → Bool) : Bool :=
  squares.all fun src => match p.board src with
    | none => true
    | some (c,k) => if c = p.turn then
      squares.all fun dst =>
        if canLand p dst && pseudo p k ⟨src,dst,queen⟩ then
          if promotes p.turn k dst then false
          else test (after p k ⟨src,dst,queen⟩)
        else true
      else true

private theorem flipAll_sound {p q : Pos} {m : Move} {test : Pos → Bool}
    (h : flipAll p test = true) (step : move? p m = some q) : test q = true := by
  rcases m with ⟨s,t,prom⟩
  unfold move? at step
  split at step
  · rename_i c k hp
    split at step
    · rename_i ok
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,inside] at ok
      obtain ⟨⟨⟨⟨⟨⟨isin,isout⟩,src⟩,land⟩,pr⟩,ps⟩,_⟩ := ok
      have hv := List.all_eq_true.mp h s ((mem_squares s).mpr isin)
      change p.board s = some (p.turn,k) at src
      rw [src] at hv
      simp only [↓reduceIte] at hv
      have hw := List.all_eq_true.mp hv t ((mem_squares t).mpr isout)
      have pq : pseudo p k ⟨s,t,queen⟩ = true := ps
      change canLand p t = true at land
      simp only [pq,land,Bool.true_and,↓reduceIte] at hw
      split at hw
      · contradiction
      · rename_i no
        simp [no] at pr
        change prom = queen at pr
        subst prom
        cases step
        exact hw
    · contradiction
  · contradiction


private def lastRow (p : Pos) (n : Nat) (c : Side) : Bool :=
  files.all fun x => decide (p.board (x,n) = none ∨ p.board (x,n) = some (c,baseKind x))

private def flipOK (s : Pos) : Bool :=
  let q := mirror s
  lastRow q 0 white &&
  decide (q.board (0,0) = some (white,rook) ∧ q.board (7,0) = some (white,rook) ∧
    q.royal white = (4,0) ∧ 7 ≤ (liveFiles q.board white).length) &&
  [0,7].all (fun x => [4,5,6].any (fun r => decide (q.board (x,r) = some (black,pawn)))) &&
  squares.all (fun a => match q.board a with
    | none => true
    | some (d,k) => decide ((d=white → k=king → a=(4,0)) ∧
      (d=black → k=rook → a=(0,7) ∨ a=(7,7)) ∧
      (d=black → k=queen → a=(3,7)) ∧
      (d=black → k=pawn → 4 ≤ a.2) ∧
      (d=black → k=rook ∨ k=bishop ∨ k=queen → a.2=7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem flip_cert : flipAll start (fun p => lastRow p 7 black && flipAll p flipOK) = true := by
  decide +kernel

private theorem outside_step {p q : Pos} {m : Move} (h : move? p m = some q)
    (out : ∀ x y, 8 ≤ x → p.board (x,y) = none) : ∀ x y, 8 ≤ x → q.board (x,y) = none := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp h
  intro x y hx
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src : x ≠ m.src.1 := by omega
  have dst : x ≠ m.dst.1 := by omega
  have ct : x ≠ (transit p.turn (short m)).1 := by simp [transit]; split <;> omega
  have cc : x ≠ (corner p.turn (short m)).1 := by simp [corner]; split <;> omega
  have nd : (x,y) ≠ m.dst := fun e => dst (congrArg Prod.fst e)
  have nt : (x,y) ≠ transit p.turn (short m) := fun e => ct (congrArg Prod.fst e)
  have nc : (x,y) ≠ corner p.turn (short m) := fun e => cc (congrArg Prod.fst e)
  simp only [after]
  split
  · simp [shift,nt,nc,nd,src,dst,out _ _ hx]
  · split <;> simp [shift,nd,src,dst,out _ _ hx]

private theorem lastRowNo {p : Pos} {n : Nat} {c : Side}
    (row : lastRow p n c = true)
    (out : ∀ x, 8 ≤ x → p.board (x,n) = none) :
    ∀ x k, p.board (x,n) ≠ some (!c,k) := by
  intro x k
  by_cases hx : x<8
  · have mem : x ∈ files := List.mem_range.mpr hx
    rcases of_decide_eq_true (List.all_eq_true.mp row x mem) with e | e <;> simp [e]
  · simp [out x (by omega)]

private theorem flip_data {m n : Move} {p q : Pos} (h : move? start m = some p)
    (g : move? p n = some q) (data : (lastRow p 7 black && flipOK q) = true) :
    Tight (mirror q) white ∧ Guard (mirror q) ∧ Clean (mirror q) ∧
    (∀ a ∈ squares, (mirror q).board a = some (black,pawn) → 4 ≤ a.2) ∧
    7 ≤ (liveFiles (mirror q).board white).length ∧
    (∀ x k, (mirror q).board (x,0) ≠ some (black,k)) ∧
    (∀ x k, p.board (x,7) ≠ some (white,k)) := by
  have outP := outside_step h (by intro x y hx; simp [start,hx])
  have outQ := outside_step g outP
  have outM : ∀ x, 8 ≤ x → (mirror q).board (x,0) = none := by
    intro x hx
    simp [mirror,mirrorBoard,mirrorSq,outQ _ _ hx]
  simp only [flipOK,Bool.and_eq_true,decide_eq_true_eq] at data
  obtain ⟨rowP,⟨⟨rowM,⟨left,right,stat,files⟩⟩,screen⟩,pieces⟩ := data
  have scene (a : Sq) (ha : a ∈ squares) (d : Side) (k : Kind)
      (occ : (mirror q).board a = some (d,k)) :
      (d=white → k=king → a=(4,0)) ∧
      (d=black → k=rook → a=(0,7) ∨ a=(7,7)) ∧
      (d=black → k=queen → a=(3,7)) ∧
      (d=black → k=pawn → 4 ≤ a.2) ∧
      (d=black → k=rook ∨ k=bishop ∨ k=queen → a.2=7) := by
    have v := List.all_eq_true.mp pieces a ha
    rw [occ] at v
    exact of_decide_eq_true v
  refine ⟨⟨stat,?_,?_⟩,⟨?_,?_,⟨(3,7),?_⟩,?_⟩,⟨?_,?_⟩,?_,files,lastRowNo rowM outM,
    lastRowNo rowP (fun x hx => outP x 7 hx)⟩
  · intro a ha k occ
    exact (scene a ha _ _ occ).1 rfl
  · intro a ha d k occ neq slide
    have dark : d=black := by cases d <;> simp [white,black] at neq ⊢
    exact .inl ((scene a ha _ _ occ).2.2.2.2 dark slide)
  · intro x e
    obtain ⟨r,mem,hr⟩ := List.any_eq_true.mp (List.all_eq_true.mp screen x (by simp; exact e))
    simp at mem
    exact ⟨r,by omega,by omega,of_decide_eq_true hr⟩
  · intro a ha occ
    exact (scene a ha _ _ occ).2.1 rfl rfl
  · intro a ha occ
    exact (scene a ha _ _ occ).2.2.1 rfl rfl
  · intro a ha z occ slide
    exact .inl ((scene a ha _ _ occ).2.2.2.2 rfl slide)
  · intro x e
    rcases e with rfl|rfl
    · exact left
    · exact right
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp rowM x (List.mem_range.mpr hx))
  · intro a ha occ
    exact (scene a ha _ _ occ).2.2.2.1 rfl rfl

theorem flip_open {m n : Move} {p q : Pos} (h : move? start m = some p)
    (g : move? p n = some q) :
    Tight (mirror q) white ∧ Guard (mirror q) ∧ Clean (mirror q) ∧
    (∀ a ∈ squares, (mirror q).board a = some (black,pawn) → 4 ≤ a.2) ∧
    7 ≤ (liveFiles (mirror q).board white).length ∧
    (∀ x k, (mirror q).board (x,0) ≠ some (black,k)) ∧
    (∀ x k, p.board (x,7) ≠ some (white,k)) := by
  obtain ⟨row,next⟩ := (Bool.and_eq_true ..).mp (flipAll_sound flip_cert h)
  exact flip_data h g ((Bool.and_eq_true ..).mpr ⟨row,flipAll_sound next g⟩)

#print axioms flip_open
end Chess
