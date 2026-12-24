import Stalemate.Generation.Fees.CostPawns
import Stalemate.Generation.Scan.ScanSplit
/-! The stationary officer masks depend only on castling choice, king
    square and the active officers. Reuse them across pawn assignments. -/
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
open BitSearch.Fast
set_option maxHeartbeats 1050000
set_option maxRecDepth 30000

structure Officer where
  act : List Sq
  frozen : BitSearch.U
  asks : BitSearch.U
  ignored : BitSearch.U
  home : Int
  amount : Int

def closeTo (cs : Option Bool) (i : Sq) :=
  squares.filter fun t => decide (Nearby (baseKind i.1) (refSquare cs i) t)

def anchors (b : Seed) := officers.filter fun i => decide (b.fixed i)
def overlooked (b : Seed) (i : Sq) :=
  decide (MayIgnore b.still b.k (b.home i) (baseKind i.1))

def layout (box : Victim.Exec.Box (List Sq)) (b : Seed) : Officer :=
  let fixed := anchors b
  let f := boardMask (b.k :: fixed.map b.home)
  let canSkip := fixed.filter (overlooked b)
  let must := fixed.filter fun i => !(overlooked b i)
  let loose := boardMask (canSkip.map b.home)
  let required := boardMask (must.flatMap box.run) &&& (~~~f)
  ⟨b.act,f,required,loose,BitSearch.pop (required &&& 255),b.act.length⟩

def encoded (b : Seed) := layout (Victim.Exec.cache (closeTo b.cs)) b

@[noinline] def patterns (cs : Option Bool) (k : Sq) :=
  let box := Victim.Exec.cache (closeTo cs)
  (Endpos.subsets officers).map fun act => layout box ⟨(false,0),[],cs,k,act⟩

@[never_extract, noinline] def officerTables (cs : Option Bool) := Victim.Exec.cache (fun k => Thunk.mk (fun _ => patterns cs k))
def delayed : Option Bool → Thunk (Victim.Exec.Box (Thunk (List Officer)))
  | none => ⟨fun _ => officerTables none⟩
  | some false => ⟨fun _ => officerTables (some false)⟩
  | some true => ⟨fun _ => officerTables (some true)⟩

def catalog (cs : Option Bool) (k : Sq) := ((delayed cs).get.run k).get

theorem catalog_eq (cs : Option Bool) (k : Sq) (sh : Bool × Nat) (slots : List Int) :
    catalog cs k=(Endpos.subsets officers).map fun act => encoded ⟨sh,slots,cs,k,act⟩ := by
  have read : (delayed cs).get.run=fun j => Thunk.mk (fun _ => patterns cs j) := by
    rcases cs with _|(_|_) <;> exact Victim.Exec.cache_eq _
  rw [catalog,read]
  rfl

def Rep (word : BitSearch.U) (p : Chess.Generator.Cpp.Mask) :=
  ∀ s∈squares, bit word (index s)=true ↔ p s

variable {b : Seed} {s : Sq}

theorem frozen_eq (b : Seed) : Rep (encoded b).frozen b.still := by
  intro s hs
  simp only [encoded,layout,boardMask_eq _ hs,List.mem_cons,List.mem_map,anchors,
    List.mem_filter,decide_eq_true_eq,Seed.still,and_assoc]
  simp [eq_comm]

theorem ignored_eq (b : Seed) : Rep (encoded b).ignored b.maybe := by
  intro s hs
  simp only [encoded,layout,boardMask_eq _ hs,List.mem_map,anchors,List.mem_filter,
    overlooked,decide_eq_true_eq,Seed.maybe]
  constructor
  · rintro ⟨i,⟨⟨hi,f⟩,lo⟩,rfl⟩; exact ⟨i,hi,f,rfl,lo⟩
  · rintro ⟨i,hi,f,rfl,lo⟩; exact ⟨i,⟨⟨hi,f⟩,lo⟩,rfl⟩

theorem asks_eq (b : Seed) : Rep (encoded b).asks b.demand := by
  intro s hs
  have lt : index s<64 := by have := (mem_squares _).mp hs;unfold index;omega
  change bit (boardMask (((anchors b).filter fun i => !(overlooked b i)).flatMap
      (Victim.Exec.cache (closeTo b.cs)).run) &&& (~~~(encoded b).frozen)) (index s)=true ↔ _
  rw [bit_and,bit_not _ lt,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    frozen_eq b _ hs,boardMask_eq _ hs,Victim.Exec.cache_eq]
  simp only [List.mem_flatMap,List.mem_filter,anchors,closeTo,overlooked,Seed.demand,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq,Seed.home,hs,true_and]
  constructor
  · rintro ⟨⟨i,⟨⟨hi,f⟩,must⟩,on⟩,free⟩;exact ⟨free,i,hi,f,must,on⟩
  · rintro ⟨free,i,hi,f,must,on⟩;exact ⟨⟨i,⟨⟨hi,f⟩,must⟩,on⟩,free⟩

#print axioms asks_eq
end Chess.Generator.Scan.Rapid
