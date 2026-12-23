import ScanFees
/-! Mandatory blockers and pin sources in the unweighted cover test.
    Every option admitted by the proof has a finite representative here. -/
namespace Chess.Generator.Scan.Plain
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo
variable {row : Raw} {a t : Sq} {q : Pos} {j : Job} {op : Op}

structure Choice where
  op : Op
  see : DecidablePred op.hits
attribute [scoped instance] Choice.see

def debit (row : Raw) (t : Sq) : Int :=
  if (Match.input row).caps t then Cover.cheap t else 0
theorem debit_eq (row : Raw) : debit row=advance (Match.input row) := by
  funext u; unfold debit Cover.advance; congr 1

scoped instance dSupport (row : Raw) (j : Job) (a : Sq) :
    DecidablePred (supports (Match.input row) j a) := fun u => by
  cases j <;> simp only [supports] <;> infer_instance

theorem bound {u : Sq} (hu : supports (Match.input row) j a u) : u ∈ a::squares := by
  cases j with
  | single _ => exact List.mem_cons.mpr (.inl hu)
  | pin _ =>
    rcases hu with e|h
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr h.1.1.1)

def candidate (row : Raw) (j : Job) (a : Sq) (z y : Kind) : Choice :=
  let m := supports (Match.input row) j a
  let c := fun u => if u=a then z else y
  let bill := total fun u => if m u then (defenderPrice u (c u):Int)-debit row u else 0
  ⟨⟨attacksBy (Match.input row) m c,bill⟩,fun t =>
    decidable_of_iff (∃ u ∈ a::squares, m u ∧ (Match.input row).escape t ∧
      (Match.input row).attack u (c u) t)
    ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h⟩ => ⟨u,bound h.1,h⟩⟩⟩

theorem candidate_eq (row : Raw) (j : Job) (a : Sq) (z y : Kind) :
    (candidate row j a z y).op = propose (Match.input row) j a z y := by
  simp only [candidate,propose,spend,sumAt,Cover.cost,debit_eq]

def permitted (row : Raw) (j : Job) (a : Sq) (z : Kind) :=
  match j with
  | .pin t => decide ((Match.input row).ray t a ∧ (Match.input row).align t z)
  | .single t => decide (a=t)

def pool (row : Raw) (j : Job) : List Choice :=
  squares.flatMap fun a => kinds.flatMap fun z =>
    if permitted row j a z then
      (match j with | .pin _ => kinds | .single _ => [pawn]).flatMap fun y =>
        if ∀ u ∈ squares, supports (Match.input row) j a u →
          ¬Unscreenable (if u=a then z else y) u (Match.input row).king
        then [candidate row j a z y] else []
    else []

theorem kind (k : Kind) : k ∈ kinds := by cases k <;> decide

theorem acceptOption {m : Mask} {z : Sq → Kind} {y : Kind}
    (on : a ∈ squares) (yes : permitted row j a (z a)=true)
    (colour : y ∈ (match j with | .pin _ => kinds | .single _ => [pawn]))
    (shape : m = supports (Match.input row) j a)
    (same : ∀ u, m u → (if u=a then z a else y)=z u)
    (ok : ∀ u, m u → ¬Unscreenable (z u) u (Match.input row).king) :
    ∃ c ∈ pool row j, c.op=⟨attacksBy (Match.input row) m z,spend (Match.input row) m z⟩ := by
  subst m
  refine ⟨candidate row j a (z a) y,List.mem_flatMap.mpr ⟨a,on,
    List.mem_flatMap.mpr ⟨z a,kind _,?_⟩⟩,?_⟩
  · rw [if_pos yes]
    refine List.mem_flatMap.mpr ⟨y,colour,?_⟩
    have good : ∀ u ∈ squares, supports (Match.input row) j a u →
        ¬Unscreenable (if u=a then z a else y) u (Match.input row).king := by
      intro u _ vis; rw [same u vis]; exact ok _ vis
    rw [if_pos good]
    exact List.mem_cons_self
  · rw [candidate_eq]
    exact agree _ _ _ _ same

theorem pooled (v : Cover.Valid (Match.input row) q) (need : j.required (Match.input row))
    (good : Cover.allowed (Match.input row) j op) :
    ∃ c ∈ pool row j, c.op=op := by
  obtain ⟨m,z,pick,ok,rfl⟩ := good
  cases j with
  | single t =>
    have cap := (show (Match.input row).single t from need).1
    exact acceptOption (y:=pawn) (a:=t) (v.caps _ cap).1 (decide_eq_true rfl) List.mem_cons_self
      (funext fun u => propext (pick u))
      (by intro u hu; rw [if_pos ((pick u).mp hu), (pick u).mp hu]) ok
  | pin t =>
    obtain ⟨a,ray,align,which⟩ := pick
    have other : ∃ y, ∀ u, (Match.input row).shared t u → z u=y := by
      by_cases yes : ∃ u, (Match.input row).shared t u
      · obtain ⟨u,hu⟩ := yes
        exact ⟨z u,fun _ e => congrArg z (v.sharedOnce e hu)⟩
      · exact ⟨pawn,fun u e => (yes ⟨u,e⟩).elim⟩
    obtain ⟨y,h⟩ := other
    refine acceptOption (a:=a) (y:=y) ray.1.1 (decide_eq_true ⟨ray,align⟩) (kind y)
      (funext fun u => propext (which u)) ?_ ok
    intro u hu
    split
    · next e => rw [e]
    · next e => exact (h u (((which u).mp hu).resolve_left e)).symm

def extras (row : Raw) : List Choice :=
  squares.flatMap fun a => kinds.flatMap fun z =>
    if (Match.input row).free a ∧ ¬Unscreenable z a (Match.input row).king then
      [Choice.mk ⟨(Match.input row).attack a z,defenderPrice a z⟩ (fun _ => by
        simp only; infer_instance)]
    else []

theorem optional_mem (good : Cover.optional (Match.input row) op) :
    ∃ c ∈ extras row, c.op=op := by
  obtain ⟨a,on,z,free,safe,rfl⟩ := good
  refine ⟨Choice.mk ⟨(Match.input row).attack a z,defenderPrice a z⟩ (fun _ => by simp only; infer_instance),List.mem_flatMap.mpr ⟨a,on,List.mem_flatMap.mpr ⟨z,kind z,?_⟩⟩,rfl⟩
  rw [if_pos (And.intro free safe)]; exact List.mem_cons_self

#print axioms pooled
end Chess.Generator.Scan.Plain
