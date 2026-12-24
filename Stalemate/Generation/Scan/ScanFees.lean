import Stalemate.Generation.Scan.ScanPlan

/-! Construct the first successful cost from the candidate alone.
    A rook promotion code is also tried as a queen. -/
namespace Chess.Generator.Scan
open Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim
attribute [local irreducible] levels Deaths.trySet
variable {q : Pos} {l : Labels} {cs : Option Bool} {n : Nat} {sub : List Sq} {x : Run}
  {st : GState} {tg : Targets}

def affordable (cs : Option Bool) (q : Pos) (l : Labels) (maxCost : Nat) : List Nat :=
  let board := Exec.cache q.board
  let p := {q with board := board.run}
  let r := (Exec.cache l).run
  let a := (Exec.cache (actual p r)).run
  let probe := Exec.memoPlay cs p r a
  let test := Survivor.run (mask (optional cs a)) (forced cs a) probe
  let u := first test (maxCost+1) 0
  if Exec.initOK (Exec.bfs cs (fun _ _ => false)) p r && test u then [u] else []

theorem fee_exists (h : ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub)
    (ini : InitialGuards (cppPaths.empty cs) q l)
    (ag : Agrees tg q l) :
    used (cppPaths.paths cs (actual q l)) cs q l st.w ∈
      affordable cs (position tg) (identities tg) st.w := by
  have v := h.gen.through.actual.ok.valid
  have same := canonical ag v
  have init : Exec.initOK (Exec.bfs cs (fun _ _ => false)) (position tg) (identities tg)=true := by
    rw [Exec.init_eq,Exec.bfs_eq,same.guards]
    exact ini
  simp only [affordable,Exec.cache_eq,Exec.memoPlay_eq,Exec.play_eq]
  simp only [init,Bool.true_and,same.probe_eq v,same.targets]
  have good := h.success
  simp only [used,Survivor.test,trial] at good ⊢
  rw [if_pos good]
  exact List.mem_cons_self

namespace Run

def fees (x : Run) (n : Nat) (cs : Option Bool) (sub : List Sq) : List Nat :=
  (Chess.Cpp.alternatives (x.row n cs sub 0)).flatMap fun xs =>
    let tg := rowTargets xs
    affordable cs (position tg) (identities tg) x.s.w

theorem fees_mem (h : ReadyRow n (cppPaths.paths cs (actual q l)) q l cs x.s sub)
    (ini : InitialGuards (cppPaths.empty cs) q l) :
    used (cppPaths.paths cs (actual q l)) cs q l x.s.w ∈ x.fees n cs sub := by
  have cap := h.gen.through.actual.ok.limit .labor
  simp only [initial,budget,saving] at cap
  have count : (fields n cs x.s sub 0).size=23 := by simp [fields,tailFields,origins_length]
  have ids : (fields n cs x.s sub 0).toList.take 16=signature q l := by
    rw [fields,List.toList_toArray,List.take_append_of_le_length]
    · rw [List.take_of_length_le,h.gen.through.fields]
      · rfl
      · simp [origins_length]
    · simp [origins_length]
  obtain ⟨xs,mem,_,_,tg⟩ := signature_alternative h.gen.through.actual.ok.valid
    (by omega) count ids
  rw [fees,row_eq]
  exact List.mem_flatMap.mpr ⟨xs,mem,fee_exists h ini (tg:=rowTargets xs) tg⟩

end Run

structure Proposal where
  x : Run
  sub : List Sq
  k : Sq
  cs : Option Bool
  price : Nat
  u : Nat

def Proposal.raw (p : Proposal) (n : Nat) := p.x.row n p.cs p.sub p.u

def Run.offer (x : Run) (n : Nat) (cs : Option Bool) (k : Sq) (d : Nat) :=
  (x.endpos k).flatMap fun sub =>
    if x.plans k sub d 0 then
      (x.fees n cs sub).flatMap fun u =>
        if x.plans k sub d u ∧ (u:Int) ≤ (x.s.w:Int)-(18-(n:Int)) then
          [Proposal.mk x sub k cs d u]
        else []
    else []

def Seed.collect (b : Seed) (n : Nat) :=
  b.entries.flatMap fun y =>
    (Run.walk b.cs b.k b.totalPrice (y.s.act.length+1) y).flatMap fun x =>
      x.offer n b.cs b.k b.totalPrice

def shard (n : Nat) (sh : Bool × Nat) :=
  (Pawnset.kings sh).flatMap fun (slots,cs,k) =>
    (Endpos.subsets officers).flatMap fun act =>
      (Seed.mk sh slots cs k act).collect n

def proposed (n : Nat) := batches.flatMap (shard n)

theorem emits (h : ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub)
    (ini : InitialGuards (cppPaths.empty cs) q l) :
    ∃ x : Run, x.s=st ∧
      Proposal.mk x sub (q.royal white) cs (drops true (signature q l))
        (used (cppPaths.paths cs (actual q l)) cs q l st.w) ∈ proposed n := by
  have th := h.gen.through
  obtain ⟨sh,batch,part,eq,input⟩ := th.input
  obtain ⟨node,staged,_,_,_,a,ent,path⟩ := th.descent
  let seed := Seed.data q l cs sh
  obtain ⟨y,ym,ey⟩ := Seed.entered th.actual staged part eq ent
  obtain ⟨x,xm,ex⟩ := Run.cover path y (y.s.act.length+1) ey (by rw [ey]; omega)
  subst st
  refine ⟨x,rfl,List.mem_flatMap.mpr ⟨sh,batch,?_⟩⟩
  refine List.mem_flatMap.mpr ⟨_,input,?_⟩
  have act : seed.act ∈ Endpos.subsets officers := Endpos.among _ _
  refine List.mem_flatMap.mpr ⟨seed.act,act,?_⟩
  change _ ∈ seed.collect n
  have fee : seed.totalPrice = drops true (signature q l) := Seed.price_eq eq
  rw [Seed.collect]
  refine List.mem_flatMap.mpr ⟨y,ym,?_⟩
  rw [fee]
  refine List.mem_flatMap.mpr ⟨x,xm,?_⟩
  change _ ∈ x.offer n cs (q.royal white) (drops true (signature q l))
  rw [Run.offer]
  refine List.mem_flatMap.mpr ⟨sub,Run.end_mem _ _ _ th.reached,?_⟩
  rw [if_pos (Run.plans_ok _ _ h.gen.before)]
  refine List.mem_flatMap.mpr ⟨_,Run.fees_mem h ini,?_⟩
  rw [if_pos (And.intro (Run.plans_ok _ _ h.guards) h.corrected)]
  exact List.mem_cons_self

#print axioms emits
end Chess.Generator.Scan
