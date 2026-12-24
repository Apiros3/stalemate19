import Stalemate.Bounds.Ledger.InitialIdentities
import Stalemate.Generation.Branch.BranchState

/-! Exact initial cost, gifts, and pending identities of the search root. -/
namespace Chess.Branch
open Ledger Endpoint Kind PawnPath
noncomputable section

variable {q : Pos} {l : Labels} {roof W B : Nat} {cs : Option Bool} {d : Table}

def seedNode (q : Pos) (l : Labels) (cs : Option Bool) (d : Table) (W : Nat) : Node q :=
  ⟨seed q l cs,seedActive q l cs,0,W - trip d cs (q.royal white) (4,0) king,0⟩

theorem seed_price (g : Valid roof q.board l) (h : Terminal q) (ad : Admissible d) :
    total (costAt (seed q l cs) l cs d) = (trip d cs (q.royal white) (4,0) king : Int) := by
  let w := costAt (seed q l cs) l cs d
  have atKing : w (q.royal white) = (trip d cs (q.royal white) (4,0) king : Int) := by
    simp only [w,costAt,if_pos (seed_king h),h.royals white,royal_origin g h]
  have off (s : Sq) (ne : s ≠ q.royal white) : w s = 0 := by
    by_cases placed : (seed q l cs).occ s
    · obtain ⟨hs,z,occ,r⟩ := placed
      have placed : (seed q l cs).occ s := ⟨hs,z,occ,r⟩
      have other : (l s).origin ≠ (4,0) := fun eq => ne ((royal_exclusive g h occ).mp eq)
      simp only [w,costAt,if_pos placed,occ,trip]
      rcases r.resolve_left ne with ⟨rank,e⟩|⟨rank,kind,e⟩
      · have free : refCost cs (l s).origin=0 := by
          cases cs <;> simp [refCost,other]
        rw [if_pos rank,←e,free,ad.1 z s hs]
        rfl
      · have row : s.2=1 := (congrArg Prod.snd e).trans rank
        simp [rank,kind,minMoves,row]
    · simp [w,costAt,placed]
  have zero : total (fun _ => 0) = 0 := by decide +kernel
  have eq : total w = total (fun _ => 0) - 0 + w (q.royal white) :=
    replace_sum (f:=fun _ => 0) (g:=w) squares_once (h.bounds white) off
  change total w = _
  rw [eq,zero,atKing,Int.sub_zero,Int.zero_add]

theorem seed_gifts (g : Valid roof q.board l) (h : Terminal q) :
    total (offerAt (seed q l cs) l) = 0 := by
  have zero : total (fun _ => 0) = 0 := by decide +kernel
  rw [←zero]
  congr 1
  funext s
  by_cases placed : (seed q l cs).occ s
  · obtain ⟨hs,z,occ,r⟩ := placed
    have placed : (seed q l cs).occ s := ⟨hs,z,occ,r⟩
    simp only [offerAt,if_pos placed,occ,sacrifices]
    rcases r with eq|⟨rank,_⟩|⟨_,_,e⟩
    · rw [eq,h.royals] at occ
      have ze := (Prod.mk.inj (Option.some.inj occ)).2; rw [←ze]; rfl
    · have np := (officer_journey (g.path _ _ occ) rank).2.2.1
      simp [np]
    · have file := congrArg Prod.fst e
      simp [minOffers,dx,file]
  · simp [offerAt,placed]

theorem seed_faithful (b : Bounds roof q.board l W B) (h : Terminal q)
    (sh : Shared cs q l) (ad : Admissible d) :
    Faithful (seedNode q l cs d W) l cs d W := by
  have g := b.valid
  refine ⟨seed_active_nodup,?_,?_,seed_compatible,?_,?_,?_⟩
  · intro i mem
    have nonKing : i ≠ (4,0) := by
      intro eq; subst i; exact seed_active_nonking g h mem
    have origin := (seed_active_mem.mp mem).1
    simp only [origins,List.mem_append,List.mem_map,files,List.mem_range] at origin
    rcases origin with ⟨x,hx,eq⟩|⟨x,hx,eq⟩ <;> subst i <;> exact ⟨hx,by simp,nonKing⟩
  · intro t ht own
    constructor
    · intro active occ
      exact (seed_active_mem.mp active).2 (placed_mem.mpr ⟨t,ht,occ,rfl⟩)
    · intro ne; exact seed_covers g _ ht ⟨own,ne⟩
  · simpa [seedNode] using seed_count (cs:=cs) g
  · have price := seed_price (cs:=cs) g h ad
    have cap := spent_bound g sh ad (seed_compatible (cs:=cs))
    rw [price] at cap
    have upper := b.limit .labor
    simp only [budget,initial,saving] at upper
    have nonneg := nonneg_count (unseen (seed q l cs))
    simp only [seedNode,price]
    omega
  · exact seed_gifts g h

#print axioms seed_faithful
end
end Chess.Branch
