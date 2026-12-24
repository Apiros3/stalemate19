import Stalemate.Generation.Reconstruct

/-! A relaxation using only columns 1 to 16 of each original search row.
    Rows with identical survivor codes can share a reconstruction test.
    In particular castling and pin flags are not required by this test. -/
namespace Chess.Reconstruct
open Kind Ledger Branch Endpoint

def encode (a s : Sq) (z : Kind) : Int :=
  let tag : Nat := if a.2=1 ∧ z≠pawn then
    if z=knight then 128 else if z=bishop then 192 else 64
    else 0
  (tag + 8*s.2 + s.1 : Nat)

def field (q : Pos) (l : Labels) (a : Sq) : Int :=
  match squares.find? (fun s => decide ((l s).origin = a ∧ (q.board s).map Prod.fst=some white)) with
  | none => -1
  | some s => encode a s ((q.board s).getD (true,pawn)).2

def signature (q : Pos) (l : Labels) := origins.map (field q l)

theorem encoded {q : Pos} {l : Labels} (g : Valid 5 q.board l)
    {s : Sq} (hs : s ∈ squares) {z : Kind} (own : q.board s=some (white,z)) :
    field q l (l s).origin = encode (l s).origin s z := by
  unfold field
  split
  · next e =>
    have bad := List.find?_eq_none.mp e s hs
    simp [own] at bad
  · next t e =>
    have here := List.find?_some e
    obtain ⟨same,colour⟩ := of_decide_eq_true here
    cases o : q.board t with
    | none => simp [o] at colour
    | some u =>
      have eq := g.distinct _ _ _ _ o own same
      subst t; rw [own] at o; rw [← Option.some.inj o]; rfl

def lossTarget (fields : List Int) : Int := 0 - ((fields.filter (fun z => decide (0≤z))).length : Int)

def unplaced (q : Pos) : Placement q where
  occ := fun _ => False
  shown := fun _ _ => False
  partialOcc := fun _ f => f.elim
  located := fun _ _ f => f.elim

  occDec := fun _ => by infer_instance
  shownDec := fun _ _ => by infer_instance


theorem signature_loss {q : Pos} {l : Labels} (g : Valid 5 q.board l) :
    lossTarget (signature q l) ≤ mass 5 .losses q.board l := by
  let active := origins.filter (fun a => decide (0≤field q l a))
  have cover : ∀ s ∈ squares, unseen (unplaced q) s → (l s).origin ∈ active := by
    rintro s hs ⟨⟨z,occ⟩,_⟩
    apply List.mem_filter.mpr
    refine ⟨in_origins g occ,?_⟩
    simp [encoded g hs occ,encode]; omega
  have bound := free_bound g cover
  have eq : unseen (unplaced q) = Friendly q := by
    funext s; simp [unseen,unplaced]
  rw [count_congr eq] at bound
  rw [loss_sum]
  unfold lossTarget signature
  rw [List.filter_map,List.length_map]
  change 0 - (active.length : Int) ≤ _
  omega

def fromFields (fields : List Int) : Row :=
  ⟨fun q l => decide (signature q l = fields),[(.losses,lossTarget fields)]⟩

theorem accepts_signature {q : Pos} {l : Labels} (g : Valid 5 q.board l) :
    accepts (fromFields (signature q l)) q l = true := by
  simp [accepts,fromFields,signature_loss g]

def accounts (keys : List (List Int)) (W B : Nat) :=
  ∀ q l cs, EndpointCase W B q l cs → signature q l ∈ keys

theorem covers_keys {keys : List (List Int)} {W B : Nat} (all : accounts keys W B) :
    Covers (keys.map fromFields) W B := by
  intro q l cs c
  exact ⟨_,List.mem_map.mpr ⟨_,all q l cs c,rfl⟩,accepts_signature c.prices.valid⟩

/-- Both saved files contain this signature. One-based lines 3982 and 3983
    in the odd file, 17054 and 17055 in the even file. File membership is
    independently tested in the reproduction script, outside Lean. -/
def loydKey : List Int := [23,-1,-1,15,22,5,6,7,-1,-1,-1,-1,12,21,14,31]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem actual_key : signature Control.board (Control.logAt 5) = loydKey := by decide +kernel

theorem needed_in_both {odd even : List (List Int)}
    (a : accounts odd 8 9) (b : accounts even 9 9) : loydKey ∈ odd ∧ loydKey ∈ even := by
  rw [←actual_key]
  obtain ⟨ca,first⟩ := Control.false_positive (W:=8) (by decide)
  obtain ⟨cb,second⟩ := Control.false_positive (W:=9) (by decide)
  exact ⟨a _ _ ca first,b _ _ cb second⟩

theorem sufficient {odd even : List (List Int)}
    (a : accounts odd 8 9) (b : accounts even 9 9)
    (done : replayed (odd.map fromFields) (even.map fromFields)=true) : LeastStalemate 19 :=
  suffices_for_nineteen (covers_keys a) (covers_keys b) done

#check sufficient
#print axioms actual_key
#print axioms needed_in_both
#print axioms sufficient
end Chess.Reconstruct
