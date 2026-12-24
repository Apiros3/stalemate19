import Stalemate.Bitboard.Loader.ProbeRights

namespace BitSearch.Correct.Physical.Fort
open Chess Chess.Kind Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

variable {cfg : Config} {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {d : Side} {sh : Bool} {i a : Sq} {src dst : U}

def castleTest (p : Pos) (src dst : U) (sh : Bool) :=
  let d := p.turn
  let s := startSq d
  bit src (index s) && bit dst (index (finishSq d sh)) &&
    clear p.board s (corner d sh) &&
    !attacked p.board d s && !attacked p.board d (transit d sh)

private theorem inside_on {s : Sq} (h : s∈squares) : inside s=true :=
  decide_eq_true ((mem_squares _).mp h)

theorem ref_test (h : Aligned r x n v) (right : n.p.rights n.p.turn sh=true) (src dst : U) :
    accepts n src dst (action n.p.turn sh) = castleTest n.p src dst sh := by
  obtain ⟨kingAt,roy,rookAt,_⟩ := officers h right
  have k : asKind n.p (action n.p.turn sh).src=king := by
    change asKind n.p (startSq n.p.turn)=_
    rw [asKind,kingAt];rfl
  simp only [accepts,stage,provisional,k,joint,pseudo,show king≠pawn by decide,
    promotes,if_neg,ne_eq,decide_false,Bool.false_eq_true,not_false_eq_true,
    Bool.and_true,Bool.true_and,beq_self_eq_true,if_true,if_false,false_and,
    castleOK,short_action,castleTest,Chess.inCheck,roy]
  have endOk : inside (finishSq n.p.turn sh)=true := inside_on (finish_mem ..)
  have startOk : inside (startSq n.p.turn)=true := inside_on (start_mem ..)
  have srcEq : (action n.p.turn sh).src=startSq n.p.turn := rfl
  have dstEq : (action n.p.turn sh).dst=finishSq n.p.turn sh := rfl
  have prEq : (action n.p.turn sh).promote=queen := rfl
  have endpoints : (startSq n.p.turn=(4,back n.p.turn) ∧
      finishSq n.p.turn sh=(if sh then 6 else 2,back n.p.turn)) := ⟨rfl,rfl⟩
  simp only [srcEq,dstEq,prEq,startOk,endOk,kingAt,rookAt,right,decide_eq_true endpoints,decide_true,
    Bool.true_and,Bool.and_true,Bool.and_assoc]
  cases free : clear n.p.board (startSq n.p.turn) (corner n.p.turn sh)
  · simp
  have land : canLand n.p (finishSq n.p.turn sh)=true := by
    rw [canLand,clear_dest free]
  cases safe : attacked n.p.board n.p.turn (startSq n.p.turn)
  · simp [land,←transit_attack sh kingAt safe]
  · simp

private theorem num_iff (a : Sq) (ha : a∈ids) (i : Sq) (hi : i∈ids) :
    Memo.number a = Memo.number i ↔ a=i := by
  constructor
  · intro e
    exact (Memo.invert _ ha).symm.trans ((congrArg Memo.identityAt e).trans (Memo.invert _ hi))
  · exact congrArg _

theorem paired_action (h : Aligned r x n v) (right : n.p.rights n.p.turn sh=true)
    (free : clear n.p.board (startSq n.p.turn) (corner n.p.turn sh)=true) :
    Matched n (longMove x.b (col n.p.turn) sh.toNat)
      (asKind n.p (action n.p.turn sh).src) (action n.p.turn sh) := by
  obtain ⟨kingAt,_,_,rookAt⟩ := officers h right
  have k : asKind n.p (action n.p.turn sh).src=king := by
    change asKind n.p (startSq n.p.turn)=_
    rw [asKind,kingAt];rfl
  rw [k]
  constructor
  · exact end_sq h right
  · intro i hi
    obtain ⟨ident,number⟩ := start_data n.p.turn
    change kingId (col n.p.turn)=_ ↔ (n.l (startSq n.p.turn)).origin=i
    rw [←number,num_iff _ ident _ hi,royal_id h.book.valid kingAt]
    rfl
  · intro i hi
    obtain ⟨ident,_,number,_⟩ := cornerData n.p.turn sh
    change rookId (col n.p.turn) sh.toNat=_ ↔ _
    rw [joint,short_action,rookAt,←number,num_iff _ ident _ hi]
    simp
  · intro i hi
    change 32=Memo.number i ↔ _
    have small := Memo.number_lt i hi
    have dst : victim n.p king (action n.p.turn sh)=finishSq n.p.turn sh := rfl
    rw [dst,iff_false_intro (show 32≠Memo.number i by omega)]
    symm
    apply iff_false_intro
    intro loc
    obtain ⟨_,_,_,occ,_⟩ := loc_info loc
    rw [clear_dest free] at occ
    contradiction
  · rfl

#print axioms ref_test
#print axioms paired_action
end BitSearch.Correct.Physical.Fort
