import Stalemate.Generation.Fees.FeeOrigin

/- An immutable memo table keyed by the sixteen stationary identities.
   The source identity and castling mode are separate dimensions. Unevaluated
   branches allocate no distance tables. The fallback handles keys of any size. -/
namespace Chess.Generator.Scan.Rapid.Origin
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim Chess.Cpp.Victim.Exec
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

@[noinline] def delayed {α : Type} (f : Unit → α) : Thunk α := Thunk.mk f

structure Map (α : Type) where
  get : Nat → α

@[noinline] def tree {α : Type} : Nat → (Nat → α) → Map α
  | 0,f =>
    let value := delayed fun _ => f 0
    ⟨fun i => if i=0 then value.get else f i⟩
  | n+1,f =>
    let zero := delayed fun _ => tree n (fun i => f (2*i))
    let one := delayed fun _ => tree n (fun i => f (2*i+1))
    ⟨fun i => if i%2=0 then zero.get.get (i/2) else one.get.get (i/2)⟩

theorem tree_eq {α : Type} (n : Nat) (f : Nat → α) : (tree n f).get=f := by
  induction n generalizing f with
  | zero =>
    rw [tree]
    funext i
    dsimp
    split
    · subst i; rfl
    · rfl
  | succ n ih =>
    rw [tree]
    funext i
    dsimp
    split
    · dsimp only [delayed,Thunk.get]
      rw [ih]
      have : 2*(i/2)=i := by omega
      rw [this]
    · dsimp only [delayed,Thunk.get]
      rw [ih]
      have : 2*(i/2)+1=i := by omega
      rw [this]

def frozen (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) (b : Sq) :=
  isHome cs tg extra b && !involved cs b

def fixedIdentity (cs : Option Bool) (tg : Targets) (e : Nat) (b : Sq) :=
  decide (lane cs b=false ∧ unpack e b=false) &&
  (tg b).any (fun t => decide (t.square=refSquare cs b ∧ (b.2=1 → t.kind=pawn))) &&
  !involved cs b

def pack : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | n+1,f => pack n f + 2^n * (f n).toNat

theorem pack_eq (n : Nat) (f : Nat → Bool) : pack n f=Survivor.encode n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pack,ih]
    clear ih
    induction n generalizing f with
    | zero => simp [Survivor.encode]
    | succ n ih =>
      let g := fun i => f (i+1)
      change 2 * Survivor.encode n g + (f 0).toNat + 2^(n+1) * (g n).toNat =
        2 * Survivor.encode (n+1) g + (f 0).toNat
      rw [←ih g,Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc 2,Nat.mul_add]
      omega

def code (cs : Option Bool) (tg : Targets) (e : Nat) :=
  pack 16 fun j => fixedIdentity cs tg e (decodeSq j)

def entry (cs : Option Bool) (a : Sq) (z : Nat) :=
  let solid := (origins.filter fun b => z.testBit (index b) && decide (a≠b)).map (refSquare cs)
  fun s => solid.contains s

theorem code_test (cs : Option Bool) (tg : Targets) (e : Nat) {b : Sq} (hb : b ∈ origins) :
    (code cs tg e).testBit (index b)=frozen cs tg (unpack e) b := by
  obtain ⟨x,y,t⟩ := code_bounds hb
  have same : decodeSq (index b)=b := by
    apply Prod.ext <;> simp only [decodeSq,index] <;> omega
  rw [code,pack_eq,read_encode,decide_eq_true t,Bool.true_and,same]
  simp [fixedIdentity,frozen,isHome,hb]

theorem entry_eq (cs : Option Bool) (a : Sq) (tg : Targets) (e : Nat) :
    entry cs a (code cs tg e) = Fast.quickSolid cs tg (unpack e) a := by
  funext s
  apply Bool.eq_iff_iff.mpr
  simp only [entry,List.contains_iff_mem,List.mem_map,List.mem_filter,Bool.and_eq_true,
    decide_eq_true_eq,Fast.quickSolid,Fast.solidCells,List.any_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨b,⟨hb,y,ne⟩,eq⟩
    rw [code_test cs tg e hb] at y
    unfold frozen at y
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at y
    exact ⟨b,⟨hb,y⟩,Ne.symm ne,eq.symm⟩
  · rintro ⟨b,⟨hb,yes,no⟩,ne,eq⟩
    exact ⟨b,⟨hb,(code_test cs tg e hb).trans (Bool.and_eq_true_iff.mpr
      ⟨yes,by simp [no]⟩),Ne.symm ne⟩,eq.symm⟩

@[noinline] def wallCache (cs : Option Bool) (a : Sq) (z : Nat) :=
  let solid := (origins.filter fun b => z.testBit (index b) && decide (a≠b)).map (refSquare cs)
  cache (fun s => solid.contains s)

theorem wallCache_eq (cs : Option Bool) (a : Sq) (z : Nat) :
    wallCache cs a z=cache (entry cs a z) := rfl

def book (cs : Option Bool) :=
  Exec.officers fun a => tree 16 fun z =>
    Fast.distances (refSquare cs a) a (wallCache cs a z)

@[noinline] def library : Option Bool → Box (Map (Box Nat))
  | none => book none
  | some true => book (some true)
  | some false => book (some false)

theorem library_eq (cs : Option Bool) : library cs = book cs := by
  rcases cs with _|(_|_) <;> rfl

@[noinline] def table (cs : Option Bool) (tg : Targets) (e : Nat) : Deaths.Table :=
  let z := delayed fun _ => code cs tg e
  let all := library cs
  let pick := Exec.officers fun a => delayed fun _ => (all.run a).get z.get
  ⟨cs,Fast.quickSolid cs tg (unpack e),fun a => (pick.run a).get.run⟩

theorem table_eq (w : Fast.Work) (e : Nat) : table w.cs w.tg e = w.table e := by
  simp only [table,library_eq,book,wallCache_eq,officers_eq,tree_eq,Fast.Work.table,Fast.paths]
  dsimp only [delayed,Thunk.get]
  simp only [entry_eq]

#print axioms table_eq
end Chess.Generator.Scan.Rapid.Origin
