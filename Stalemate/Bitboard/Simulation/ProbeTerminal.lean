import Stalemate.Bitboard.Simulation.ProbeBind
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 50000
variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {m : BitSearch.Move} {t : Chess.Move}

def SafeKing (cfg : Config) (r : Chess.Cpp.Config) :=
  ∀ x n v m t, History cfg r x n → Aligned r x n v →
    provisional n.p (asKind n.p t.src) t=true → Mirrors cfg.g x n m t → ∀ pay : Nat,
    (x.b.make m pay).check cfg.g x.c =
      Chess.attacked (Chess.after n.p (asKind n.p t.src) t).board n.p.turn
        ((Chess.after n.p (asKind n.p t.src) t).royal n.p.turn)

def CheckKing (cfg : Config) (r : Chess.Cpp.Config) :=
  ∀ x n v, History cfg r x n → Aligned r x n v → x.b.check cfg.g x.c=inCheck n.p

theorem canMove_any (b : BitSearch.Board) (g : Geo) (c : Nat) :
    b.canMove g c = (b.gen g c (~~~0) (~~~0)).toList.any fun m => !(b.make m 0).check g c := by
  rw [BitSearch.Board.canMove,←Array.forIn_toList]
  generalize (b.gen g c (~~~0) (~~~0)).toList = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.forIn_cons,Id.run,Id.bind_eq,Id.pure_eq,List.any_cons] at ih ⊢
    cases check : (b.make m 0).check g c
    · rfl
    · exact ih

theorem proposal_any (n : Node) :
    ((proposals n (~~~0) (~~~0)).any fun t => allowed n.p (asKind n.p t.src) t)=hasMove n.p := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,hasMove_iff]
  constructor
  · rintro ⟨t,_,ok⟩
    exact ⟨t,_,step_iff.mpr ⟨_,ok,rfl⟩⟩
  · rintro ⟨t,q,e⟩
    obtain ⟨k,ok,_⟩ := step_iff.mp e
    obtain ⟨hs,ht,own,_⟩ := moveData ok
    have kind : asKind n.p t.src=k := by simp [asKind,own]
    refine ⟨t,proposal_of_stage (offered ok) ?_,by rwa [kind]⟩
    rw [stage,kind,provisional_of_allowed ok,bit_not _ (square_index_bound hs),bit_z,
      bit_not _ (square_index_bound ht),bit_z]
    rfl

theorem matching_any {ms : List BitSearch.Move} {ts : List Chess.Move}
    (path : History cfg r x n) (h : Aligned r x n v)
    (ok : SafeKing cfg r) (paired : Correct.Paired (Mirrors cfg.g x n) ms ts)
    (pre : ∀ t∈ts, provisional n.p (asKind n.p t.src) t=true) :
    (ms.any fun m => !(x.b.make m 0).check cfg.g x.c) =
      (ts.any fun t => allowed n.p (asKind n.p t.src) t) := by
  induction paired with
  | nil => rfl
  | @cons m t ms ts same _ ih =>
    have passed := pre t (by simp)
    have rule := ok x n v m t path h passed same 0
    have rest := ih fun u mem => pre u (List.mem_cons_of_mem _ mem)
    have current : allowed n.p (asKind n.p t.src) t = !(x.b.make m 0).check cfg.g x.c := by
      change (provisional n.p (asKind n.p t.src) t && _) = _
      rw [passed,Bool.true_and,rule]
    rw [List.any_cons,List.any_cons,current,rest]

theorem mate (moves : Moves cfg r) (check : CheckKing cfg r) (safe : SafeKing cfg r) :
    MateTest cfg r := by
  intro x n v path h turn
  have side : x.c=0 := by rw [h.color,turn];rfl
  have eq := matching_any path h safe (moves x n v path h (~~~0) (~~~0))
    (fun _ mem => (Bool.and_eq_true_iff.mp (stage_of_proposal mem)).2)
  rw [terminal,←side,check _ _ _ path h,canMove_any,eq,proposal_any]
  rfl

#print axioms mate
end BitSearch.Correct.Physical
