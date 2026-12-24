import Stalemate.Bitboard.Simulation.ProbeDest
import Stalemate.Bitboard.Moves.ProbeSource
import Stalemate.Bitboard.Simulation.ProbePre
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1500000
set_option maxRecDepth 47000
variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {cap sp ex : Nat} {s : Sq} {tests : Tests}
  {src dst : U} {m : BitSearch.Move} {t : Chess.Move}

def acceptTest (r : Chess.Cpp.Config) (n : Node) (ex sp : Nat) (t : Chess.Move) :=
  let k := asKind n.p t.src
  stepOK r.tg n.p n.l n.pending ex sp k t &&
    decide (0 ≤ n.slack + change r n k t) && allowed n.p k t

def proposals (n : Node) (src dst : U) :=
  subsetMoves n src dst false ++ subsetMoves n src dst true

def Moves (cfg : Config) (r : Chess.Cpp.Config) :=
  ∀ x n v, History cfg r x n → Aligned r x n v → ∀ src dst,
    Correct.Paired (Mirrors cfg.g x n) (x.b.gen cfg.g x.c src dst).toList
      (proposals n src dst)

def Accepted (cfg : Config) (r : Chess.Cpp.Config) :=
  ∀ x n v m t, History cfg r x n → Aligned r x n v →
    provisional n.p (asKind n.p t.src) t=true → Mirrors cfg.g x n m t → ∀ ex sp,
    (attempt ⟨cfg,false,0⟩ x ex sp m).isSome = acceptTest r n ex sp t

theorem provisional_of_allowed {p : Pos} {k : Kind} (h : allowed p k t=true) :
    provisional p k t=true := (Bool.and_eq_true_iff.mp h).1

theorem stage_of_proposal (member : t∈proposals n src dst) :
    stage n src dst t=true := by
  simp only [proposals,subsetMoves,List.mem_append,List.mem_filter] at member
  rcases member with a|a <;> exact a.1.2

theorem proposal_of_stage (member : t∈offers n.p) (ok : stage n src dst t=true) :
    t∈proposals n src dst := by
  simp only [proposals,subsetMoves,List.mem_append,List.mem_filter,member,ok,true_and]
  cases isCastle (asKind n.p t.src) t <;> simp

theorem passGate (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (head : Header cfg r) (load : Loaded cfg r)
    (rates : Rates cfg r.tg) (row : RowMask cfg) (grid : Load.boardPrices cfg.g=true)
    (eval : Chess.Cpp.inspect r n=.branch ex sp tests) (t : Chess.Move) :
    let src := startMask cfg x ex
    let dst := endMask (summary cfg x sp (n.a-owed r n)) x sp (n.a-owed r n)
    (stage n src dst t && acceptTest r n ex sp t) = admissible r n ex sp tests t := by
  dsimp only [stage,acceptTest,admissible]
  cases ok : allowed n.p (asKind n.p t.src) t with
  | false => simp
  | true =>
    obtain ⟨hs,ht,own,_⟩ := moveData ok
    have valid := provisional_of_allowed ok
    have can := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    have own' : owns n.p n.p.turn t.src=true := by simp [owns,own]
    rw [source_at path h geo rates ex t hs own',destination path h geo head load rates row grid eval ht]
    simp only [valid,(Bool.and_eq_true_iff.mp valid).2,(Bool.and_eq_true_iff.mp can).2,
      Bool.and_true,Bool.and_assoc]

theorem filtered (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (head : Header cfg r) (load : Loaded cfg r)
    (rates : Rates cfg r.tg) (row : RowMask cfg) (grid : Load.boardPrices cfg.g=true)
    (eval : Chess.Cpp.inspect r n=.branch ex sp tests) :
    let src := startMask cfg x ex
    let dst := endMask (summary cfg x sp (n.a-owed r n)) x sp (n.a-owed r n)
    (proposals n src dst).filter (acceptTest r n ex sp) =
      Chess.Cpp.children r n ex sp tests := by
  let a := acceptTest r n ex sp
  have commute (l : List Chess.Move) (g : Chess.Move → Bool) :
      (l.filter g).filter a=(l.filter a).filter g := by
    rw [List.filter_filter,List.filter_filter];congr 1
    funext t;exact Bool.and_comm _ _
  have yes : (fun t : Chess.Move => isCastle (asKind n.p t.src) t == true) =
      fun t : Chess.Move => isCastle (asKind n.p t.src) t := by funext t;simp
  have no : (fun t : Chess.Move => isCastle (asKind n.p t.src) t == false) =
      fun t : Chess.Move => !(isCastle (asKind n.p t.src) t) := by funext t;simp
  dsimp only [proposals,subsetMoves,Chess.Cpp.children]
  rw [List.filter_append,yes,no]
  have valid (l : List Chess.Move) :
      (l.filter (stage n (startMask cfg x ex) (endMask (summary cfg x sp (n.a-owed r n))
        x sp (n.a-owed r n)))).filter a=l.filter (admissible r n ex sp tests) := by
    rw [List.filter_filter];congr 1
    funext t;rw [Bool.and_comm]
    exact passGate path h geo head load rates row grid eval t
  congr 1 <;> rw [commute,valid]

theorem pair_map {ms : List BitSearch.Move} {ts : List Chess.Move}
    (path : History cfg r x n) (h : Aligned r x n v)
    (ok : Accepted cfg r) (paired : Correct.Paired (Mirrors cfg.g x n) ms ts)
    (pre : ∀ t∈ts, provisional n.p (asKind n.p t.src) t=true) (ex sp : Nat) :
    Correct.Paired (Corresponds cfg x n ex sp)
      (ms.filterMap (attempt ⟨cfg,false,0⟩ x ex sp)) (ts.filter (acceptTest r n ex sp)) := by
  induction paired with
  | nil => exact .nil
  | @cons m t ms ts same _ ih =>
    have rule := ok x n v m t path h (pre t (by simp)) same ex sp
    have rest := ih fun u mem => pre u (List.mem_cons_of_mem _ mem)
    rw [List.filterMap_cons,List.filter_cons,←rule]
    cases e : attempt ⟨cfg,false,0⟩ x ex sp m with
    | none => exact rest
    | some y => exact .cons ⟨m,same.1,e,same.2⟩ rest

theorem pairs (geo : cfg.g=BitSearch.geometry) (head : Header cfg r) (load : Loaded cfg r)
    (rates : Rates cfg r.tg) (row : RowMask cfg) (grid : Load.boardPrices cfg.g=true)
    (moves : Moves cfg r) (step : Accepted cfg r) : Pairs cfg r := by
  intro x n v ex sp tests path h eval
  dsimp only
  have e := filtered path h geo head load rates row grid eval
  dsimp only at e
  rw [←e]
  exact pair_map path h step (moves x n v path h _ _)
    (fun _ mem => (Bool.and_eq_true_iff.mp (stage_of_proposal mem)).2) _ _

#print axioms pairs
end BitSearch.Correct.Physical
