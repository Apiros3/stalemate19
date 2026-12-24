import Stalemate.Bitboard.Loader.ProbeCheck
import Stalemate.Bitboard.Loader.ProbeTable
/-! Independent loader checks. Both fallback and explicit masks are
    verified using the actual two loaders. No price proposals are needed. -/
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Generator.Scan BitSearch.Fast Chess.Ledger
set_option maxHeartbeats 145000
set_option maxRecDepth 26000

theorem set_ok {word : U} {xs : List Sq} (h : sameSet word xs=true) :
    (∀ s∈squares, bit word (index s)=decide (s∈xs)) ∧
    (∀ s∈xs, s∈squares) ∧ xs.Nodup := by
  simp only [sameSet,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,inside,
    decide_eq_true_eq] at h
  exact ⟨h.2,fun s hs => (mem_squares _).mpr (h.1.2 _ hs),h.1.1⟩

theorem pairs_ok {gs : List BitSearch.Group} {hs : List Chess.Groups.Group}
    (h : checkPairs gs hs=true) : Paired gs hs := by
  induction gs generalizing hs with
  | nil => cases hs with
    | nil => exact .nil
    | cons => contradiction
  | cons g gs ih =>
    cases hs with
    | nil => contradiction
    | cons h' rest =>
      simp only [checkPairs,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨a,b,c⟩ := set_ok h.1.1
      exact .cons ⟨a,b,c,h.1.2⟩ (ih h.2)

theorem Paired.valid {gs : List BitSearch.Group} {hs : List Chess.Groups.Group}
    (h : Paired gs hs) : ∀ g∈hs, ∀ s∈g.opt, s∈squares := by
  induction h with
  | nil => simp
  | cons head _ ih => rw [List.forall_mem_cons]; exact ⟨head.on,ih⟩

theorem tables_ok {cfg : BitSearch.Config} {r : Chess.Cpp.Config}
    (h : checkedTables cfg r=true) : Loaded cfg r := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨u,v,w⟩ := set_ok a
  exact ⟨u,v,w,pairs_ok b,(pairs_ok b).valid⟩

theorem sameHead (g : Geo) (xs ys : Array Int)
    (same : ∀ i, i<16 → xs[4+i]! = ys[4+i]!) :
    Load.head g xs=Load.head g ys := by
  have fold (is : List Nat) (h : Load.Data) (lim : ∀ i∈is, i<16) :
      is.foldl (fun h i => Load.push g xs i h) h =
      is.foldl (fun h i => Load.push g ys i h) h := by
    induction is generalizing h with
    | nil => rfl
    | cons i is ih =>
      have hi := lim i List.mem_cons_self
      have eq : Load.push g xs i h = Load.push g ys i h := by
        simp only [Load.push,Load.place,Load.piece,same i hi]
      rw [List.foldl_cons,List.foldl_cons,eq]
      exact ih _ (fun j hj => lim j (List.mem_cons_of_mem _ hj))
  have lim : ∀ i ∈ List.range' 0 16, i<16 := by
    intro i h
    obtain ⟨u,hu,eq⟩ := List.mem_range'.mp h
    omega
  exact (Load.head_eq g xs).trans ((fold _ Load.blank lim).trans (Load.head_eq g ys).symm)

theorem sameStart (g : Geo) (x : Raw) (p q : Potential) :
    Load.head g (vector x p)=Load.head g (vector x q) :=
  sameHead _ _ _ (fun i hi => (target x p i hi).trans (target x q i hi).symm)

theorem sameFields (g : Geo) (xs ys : Array Int) (h : Load.Data)
    (hp : xs[22]! = ys[22]!) (hb : xs[23]! = ys[23]!) :
    (Load.merge g xs h).block=(Load.merge g ys h).block ∧
    (Load.merge g xs h).groups=(Load.merge g ys h).groups := by
  obtain ⟨home,k,m,p,t⟩ := h
  unfold Load.merge; dsimp only
  unfold Load.finish
  simp only [Id.run,hp,hb]
  split <;> exact ⟨rfl,rfl⟩

theorem sameTables (g : Geo) (x : Raw) (p q : Potential) :
    checkedTables (config g x p) (fromInput x p) =
      checkedTables (config g x q) (fromInput x q) := by
  have h (i : Nat) (lo : i<27) : (vector x p)[i]! = (vector x q)[i]! := by
    rw [read _ _ i (by omega),read _ _ i (by omega),column,column]
    simp [lo]
  obtain ⟨block,groups⟩ := sameFields g _ _ (Load.head g (vector x q)) (h 22 (by decide)) (h 23 (by decide))
  rw [checkedTables,checkedTables,config,config,Load.split_eq,Load.split_eq,sameStart g x p q,block,groups]
  rfl

theorem table_ok {x : Raw} (h : checkedTable x=true) :
    Loaded (load x) (fromInput x (Propose.pot x)) := by
  have eq := (Bool.and_eq_true_iff.mp h).2
  apply tables_ok
  rw [load,sameTables geometry x _ Propose.blank]
  exact eq

theorem variants_loaded {x y : Raw} (pass : checkedRowTables x=true)
    (mem : y∈Chess.Cpp.alternatives x) : Loaded (load y) (fromInput y (Propose.pot y)) :=
  table_ok (List.all_eq_true.mp pass y mem)

#print axioms table_ok
#print axioms variants_loaded
end BitSearch.Correct.Physical
