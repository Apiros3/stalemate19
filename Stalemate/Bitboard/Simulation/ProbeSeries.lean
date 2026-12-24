import Stalemate.Bitboard.Simulation.ProbeLimit
namespace BitSearch.Correct.Physical
open Chess.Cpp
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
variable {cfg : Config} {r : Chess.Cpp.Config} {rel : Frame → Node → Prop}

def Ready (cfg : Config) (r : Chess.Cpp.Config) (plies : Nat) : Prop :=
  ∃ rel, Direct ⟨cfg,false,0⟩ r rel ∧
    (if plies=18 then Begin cfg r rel Chess.white 9 9 ∧ bytes r rel
     else Begin cfg r rel Chess.black 8 9 ∧ Begin cfg r rel Chess.white 8 8)

theorem at_root {c : Chess.Side} {w a : Nat} (beg : Begin cfg r rel c w a)
    (data : Direct ⟨cfg,false,0⟩ r rel) (fields : bytes r rel) :
    (BitSearch.root ⟨cfg,true,0⟩ (if c then 0 else 1) w a 0).status =
      (search r (Chess.Cpp.root r c w a 0)).found.toNat := by
  exact (simulate data fields (x:=initial cfg c w a) (n:=Chess.Cpp.root r c w a 0)
    beg (d:=w+a) rfl (a:=⟨0,0,Array.replicate 32768 none⟩) rfl Memo.safe_empty).1

attribute [local irreducible] BitSearch.root search Chess.Cpp.root

def shell (fn : Run → Nat → Nat → Nat → Nat → BitSearch.Acc) (r : Config) (n : Nat) (memo : Bool) (prior : Nat := 0) : Nat × Nat :=
  let opt := Run.mk r memo (if n==18 && !memo then 1500000 else 0)
  let first := if n==18 then fn opt 0 9 9 prior else fn opt 1 (n/2) ((n+1)/2) prior
  let last := if n != 18 && first.status==0 then fn opt 0 (n/2) (n/2) first.count else first
  (last.status,last.count-prior)

theorem unfurl (cfg : Config) (n prior : Nat) (memo : Bool) :
    BitSearch.run cfg n memo prior = shell BitSearch.root cfg n memo prior := rfl
theorem select (fn : Run → Nat → Nat → Nat → Nat → BitSearch.Acc) (cfg : Config) :
    (shell fn cfg 18 true 0).1 = (fn ⟨cfg,true,0⟩ 0 9 9 0).status := rfl
theorem physicalRun (cfg : Config) :
    (BitSearch.run cfg 18 true 0).1 = (BitSearch.root ⟨cfg,true,0⟩ 0 9 9 0).status :=
  (congrArg Prod.fst (unfurl cfg 18 0 true)).trans (select BitSearch.root cfg)

theorem logicalRun (r : Chess.Cpp.Config) :
    (Chess.Cpp.run r 18).found = (search r (Chess.Cpp.root r Chess.white 9 9 0)).found := rfl

theorem boolToNat {x : Nat} {b : Bool} (e : x=b.toNat) : (x==1)=b := by
  cases b <;> subst x <;> rfl

theorem cached (beg : Begin cfg r rel Chess.white 9 9)
    (data : Direct ⟨cfg,false,0⟩ r rel) (fields : bytes r rel) :
    ((BitSearch.run cfg 18 true 0).1==1) = (Chess.Cpp.run r 18).found := by
  apply boolToNat
  exact (physicalRun _).trans ((at_root beg data fields).trans (congrArg Bool.toNat (logicalRun _).symm))
variable {load : Row → Config} {pot : Row → Potential} {xs : List Row} {x : Row}

def Covers (load : Row → Config) (pot : Row → Potential) (xs : List Row) (plies : Nat) :=
  ∀ x ∈ xs, Ready (load x) (fromInput x (pot x)) plies

theorem odd_pass (h : Covers load pot xs 17) :
    exhaustive load 17 false xs = evaluate.loop pot 17 xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨rel,data,s⟩ := h y List.mem_cons_self
    rw [if_neg (by decide)] at s
    rw [exhaustive,evaluate.loop,Physical.odd data s.1 s.2,Indexed.run_eq]
    rw [ih (fun z mem => h z (List.mem_cons_of_mem _ mem))]
    generalize Chess.Cpp.run _ _ = z
    cases z with
    | mk found nodes => cases found <;> rfl

theorem cached_all (h : Covers load pot xs 18) :
    (exhaustive load 18 true xs).found=(evaluate.loop pot 18 xs).found := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨rel,data,s⟩ := h y List.mem_cons_self
    rw [if_pos rfl] at s
    rw [exhaustive,evaluate.loop,MemoDFS.or_found,MemoDFS.or_found]
    have left := cached s.1 data s.2
    have right := ih (fun z mem => h z (List.mem_cons_of_mem _ mem))
    dsimp only
    rw [left,right]
private theorem resume {q : Nat} {a : Option Answer} {b c : Nat → Option Answer}
    (f : ∀ i ≤ q, b i=c i) : MemoDFS.resume q a b = MemoDFS.resume q a c := by
  cases a with
  | none => rfl
  | some v => simp only [MemoDFS.resume,f _ (Nat.sub_le q v.nodes)]

theorem cut_all (h : Covers load pot xs 18) {q : Nat} (small : q ≤ 1500000) :
    limited load xs q = MemoDFS.earlyList pot 18 xs q := by
  induction xs generalizing q with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨rel,data,s⟩ := h y List.mem_cons_self
    rw [if_pos rfl] at s
    rw [limited,MemoDFS.earlyList,Physical.even_cut (restrict data 1500000) s.1 (by omega),
      Nat.sub_sub_self small]
    exact resume (fun i le => ih (fun z mem => h z (List.mem_cons_of_mem _ mem)) (by omega))

theorem restart {plies : Nat} (size : plies=17 ∨ plies=18)
    (h : Covers load pot (alternatives x) plies) (hash : Node → Nat) :
    (Correct.restart load x plies).found=(Indexed.restart pot hash 15 1500000 x plies).found := by
  rw [Indexed.decision, Correct.restart]
  rcases size with rfl|rfl
  · rw [if_neg (by decide),odd_pass h]; rfl
  · rw [if_pos rfl,cut_all h (Nat.le_refl _),MemoDFS.earlyList_cut,MemoDFS.cut]
    by_cases sm : (evaluate.loop pot 18 (alternatives x)).nodes ≤ 1500000
    · rw [if_pos sm];rfl
    · rw [if_neg sm];exact cached_all h

#print axioms restart
end BitSearch.Correct.Physical
