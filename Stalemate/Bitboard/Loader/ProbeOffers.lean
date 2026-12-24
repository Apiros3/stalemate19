import Stalemate.Constructive.Lists
import Stalemate.Bitboard.Loader.ProbeTransit

namespace BitSearch.Correct.Physical.Fort
open Chess Chess.Kind Chess.Cpp Chess.Groups
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

def accepts (n : Node) (src dst : U) (t : Chess.Move) :=
  (isCastle (asKind n.p t.src) t == true) && stage n src dst t

private def choices (p : Pos) (s t : Sq) : List Chess.Move :=
  let k := asKind p s
  let ps := if promotes p.turn k t then [queen,rook,bishop,knight] else [queen]
  ps.map fun pr => ⟨s,t,pr⟩

private def plays (p : Pos) (s : Sq) :=
  if owns p p.turn s then bits.flatMap (choices p s) else []

theorem shape {n : Node} {src dst : U} {t : Chess.Move}
    (h : accepts n src dst t=true) :
    t.src=startSq n.p.turn ∧ t.dst=finishSq n.p.turn (short t) ∧ t.promote=queen ∧
    n.p.board t.src=some (n.p.turn,king) ∧ n.p.rights n.p.turn (short t)=true := by
  obtain ⟨cast,pass⟩ := Bool.and_eq_true_iff.mp h
  have c := beq_iff_eq.mp cast
  have k : asKind n.p t.src=king := of_decide_eq_true (Bool.and_eq_true_iff.mp c).1
  have good := (Bool.and_eq_true_iff.mp pass).2
  rw [k] at c good
  simp only [provisional,promotes,pseudo,castleOK,c,show king≠pawn by decide,ne_eq,
    not_false_eq_true,decide_false,Bool.false_eq_true,if_false,if_true,false_and,
    Bool.and_eq_true,decide_eq_true_eq] at good
  exact ⟨good.2.1.1.1.1.1.1,good.2.1.1.1.1.1.2,good.1.2,good.1.1.1.2,good.2.1.1.1.1.2⟩

private theorem restrict {α β : Type} (f : α → List β) (p : α → Bool) (l : List α)
    (h : ∀ x, p x≠true → f x=[]) : l.flatMap f=(l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : p x=true
    · simp only [List.filter_cons,if_pos e,List.flatMap_cons,ih]
    · simp only [List.filter_cons,if_neg e,List.flatMap_cons,h x e,List.nil_append,ih]

private theorem starts (d : Side) :
    bits.filter (fun s => decide (s=startSq d))=[startSq d] := by
  cases d <;> decide +kernel

private theorem ends (d : Side) :
    bits.filter (fun t => decide (t=finishSq d false ∨ t=finishSq d true))=
      [finishSq d false,finishSq d true] := by
  cases d <;> decide +kernel

def reference (n : Node) (src dst : U) (sh : Bool) :=
  let t := action n.p.turn sh
  if accepts n src dst t then [t] else []

private theorem take_side (n : Node) (src dst : U) (sh : Bool) :
    (choices n.p (startSq n.p.turn) (finishSq n.p.turn sh)).filter (accepts n src dst) =
      reference n src dst sh := by
  let t := action n.p.turn sh
  by_cases h : accepts n src dst t=true
  · have piece := (shape h).2.2.2.1
    have k : asKind n.p (startSq n.p.turn)=king := by
      change n.p.board (startSq n.p.turn)=_ at piece
      rw [asKind,piece];rfl
    have single : choices n.p (startSq n.p.turn) (finishSq n.p.turn sh)=[t] := by
      rw [choices,k];rfl
    rw [single]
    change [t].filter _=if accepts n src dst t then [t] else []
    simp [h]
  · change _=if accepts n src dst t then [t] else []
    rw [if_neg h]
    apply List.finite_filter_eq_nil_iff.mpr
    intro m mem ok
    obtain ⟨pr,_,rfl⟩ := List.mem_map.mp mem
    have prom : pr=queen := (shape ok).2.2.1
    subst pr
    exact h ok

theorem listed (n : Node) (src dst : U) :
    subsetMoves n src dst true = reference n src dst false ++ reference n src dst true := by
  rw [subsetMoves,List.filter_filter]
  change (bits.flatMap (plays n.p)).filter (accepts n src dst)=_
  rw [List.filter_flatMap,restrict _ (fun s => decide (s=startSq n.p.turn)) _ ?_,starts]
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,plays]
    split
    · rw [List.filter_flatMap,restrict _ (fun t => decide
        (t=finishSq n.p.turn false ∨ t=finishSq n.p.turn true)) _ ?_,ends]
      · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,take_side]
      · intro t out
        apply List.finite_filter_eq_nil_iff.mpr
        intro m mem ok
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        have eq : t=finishSq n.p.turn _ := (shape ok).2.1
        apply out
        apply decide_eq_true
        generalize short _ = sh at eq
        cases sh <;> first | exact .inl eq | exact .inr eq
    · next off =>
      have skip (sh : Bool) : reference n src dst sh=[] := by
        simp only [reference]
        split
        · next ok =>
          have own := (shape ok).2.2.2.1
          change n.p.board (startSq n.p.turn)=_ at own
          simp [owns,own] at off
        · rfl
      simp [skip]
  · intro s out
    apply List.finite_filter_eq_nil_iff.mpr
    intro m mem ok
    unfold plays at mem
    split at mem
    · obtain ⟨t,_,someM⟩ := List.mem_flatMap.mp mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp someM
      exact out (decide_eq_true (shape ok).1)
    · contradiction

#print axioms listed
end BitSearch.Correct.Physical.Fort
