import Stalemate.Search.Captures.DeathPaths
namespace Chess.Cpp.Deaths
open Ledger Kind Groups

variable {d : Table} {p q : Pos} {k z : Kind} {l out : Labels} {m : Move}
  {s a : Sq} {pending rem : Option Bool} {ms : List Move} {sh : Bool}

def Aligned (d : Table) (pending : Option Bool) := pending=none ∨ pending=d.mode

theorem Aligned.next (matchup : Aligned d (earlier p k m rem)) (ok : allowed p k m=true)
    (perm : possibleCastle (after p k m) rem=true) : Aligned d rem := by
  unfold earlier at matchup
  split at matchup
  · next h => exact .inl (castle_last ok h.1 h.2 perm)
  · exact matchup

theorem Aligned.castle (matchup : Aligned d (earlier p k m rem))
    (side : p.turn=white) (cs : isCastle k m=true) :
    d.mode=some (short m) := by
  simp only [Aligned,earlier,if_pos (And.intro side cs)] at matchup
  exact (matchup.resolve_left (by simp)).symm

theorem pending_lift (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (old : p.board s=some (white,z)) (ne : s≠m.src)
    (ne' : isCastle k m=true → s≠corner p.turn (short m))
    (no : involved rem (l s).origin=false) :
    involved (earlier p k m rem) (l s).origin=false := by
  unfold earlier
  split
  · next yes =>
    obtain ⟨side,cs⟩ := yes
    simp only [involved,decide_eq_false_iff_not]
    obtain ⟨kingTag,rookTag⟩ := castle_unmoved clean ok side cs
    rintro (hk|hr)
    · exact ne (g.distinct _ _ _ _ old (moveData ok).2.2.1 (by rw [kingTag]; exact hk))
    · exact ne' cs (g.distinct _ _ _ _ old (castle_info ok cs).2.2.2.1
        (by rw [side,rookTag];exact hr))
  · exact no

theorem Tracks.step (geom : Geometry d) (g : Valid 5 p.board l)
    (clean : Pristine p l) (ok : allowed p k m=true)
    (aligned : Aligned d (earlier p k m rem))
    (shield : Blocked d (earlier p k m rem) p l)
    (tracks : Tracks d (earlier p k m rem) p l) :
    Tracks d rem (after p k m) (record 5 p l k m) := by
  intro s z occ
  rcases occupied_record (roof:=5) (l:=l) ok occ with
    ⟨old,ne,ne',tag⟩|⟨dst,unit,tag⟩|⟨cs,place,unit,tag⟩
  · rw [tag]
    intro no
    exact tracks _ _ old (pending_lift g clean ok old ne ne' no)
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    have new : z=bornKind p k m := (Prod.mk.inj unit).2
    rw [tag,dst,new]
    by_cases cs : isCastle k m=true
    · have mode := aligned.castle side cs
      have home := geom.home (4,0) (by decide)
      rw [mode] at home
      rw [(castle_unmoved clean ok side cs).1,(castle_info ok cs).2.2.1,side]
      simp [refSquare] at home
      simp [Route,birth,Label.add,mode,refCost,back,white,home]
    · have un : earlier p k m rem=rem := by simp [earlier,cs]
      rw [un] at shield tracks
      exact ordinary geom g ok side cs shield tracks
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    have mode := aligned.castle side cs
    have mem : corner white (short m) ∈ origins := by cases short m <;> decide
    have home := geom.home _ mem
    have other : corner white (short m)≠(4,0) := by cases short m <;> decide
    rw [mode] at home
    simp [refSquare,other] at home
    rw [tag,place,side,(castle_unmoved clean ok side cs).2]
    simp [Route,birth,Label.add,mode,refCost,other,home,corner,back,white] at other home ⊢
    exact fun _ => ⟨other,home⟩

/-- Prefix budget for each disappearing identity. A man participates in
    the sum once per ordinary move, including any moves after promotion. -/
def Limit (tg : Targets) (room : Nat) (p : Pos) (l : Labels) (ms : List Move) :=
  ∀ s z, p.board s=some (white,z) → tg (l s).origin=none →
    (l s).paid + sumConsumes tg p l ms ≤ room

theorem Limit.step {tg : Targets} {room : Nat} (ok : allowed p k m=true)
    (king_kept : tg (4,0)≠none) (clean : Pristine p l)
    (budget : Limit tg room p l (m::ms)) :
    Limit tg room (after p k m) (record 5 p l k m) ms := by
  intro s z occ gone
  rcases occupied_record (roof:=5) (l:=l) ok occ with
    ⟨old,_,_,tag⟩|⟨_,unit,tag⟩|⟨cs,_,unit,tag⟩
  · rw [tag] at gone ⊢
    have le := budget _ _ old gone
    rw [sumConsumes_cons _ _ _ ok] at le
    omega
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    have own := (moveData ok).2.2.1
    rw [side] at own
    rw [tag] at gone ⊢
    change tg (l m.src).origin=none at gone
    have normal : isCastle k m≠true := by
      intro cs
      rw [(castle_unmoved clean ok side cs).1] at gone
      exact king_kept gone
    have le := budget _ _ own gone
    rw [sumConsumes_cons _ _ _ ok] at le
    have one : consumes tg p l k m=1 := by simp [consumes,side,white,normal,gone]
    simp only [Label.add]
    omega
  · have side : p.turn=white := (Prod.mk.inj unit).1.symm
    have own := (castle_info ok cs).2.2.2.1
    rw [side] at own
    rw [tag,side] at gone ⊢
    have le := budget _ _ own gone
    rw [sumConsumes_cons _ _ _ ok] at le
    simp only [Label.add]
    omega

def EnPassant (p : Pos) (l : Labels) :=
  ∀ t, p.turn=black → p.ep=some t →
    (l (t.1,3)).origin=(t.1,1) ∧ 1 ≤ (l (t.1,3)).paid

theorem ep_next (g : Valid 5 p.board l) (ok : allowed p k m=true) :
    EnPassant (after p k m) (record 5 p l k m) := by
  intro t turn ep
  obtain ⟨rfl,rank,dst,eq⟩ := ep_after ok turn ep
  have side : p.turn=white := by
    change (!p.turn)=black at turn
    cases h : p.turn <;> simp [h,black,white] at turn ⊢
  have own := (moveData ok).2.2.1
  rw [side] at own
  have h := journey_pawn_travel (g.path _ _ own)
  have file := h.2.2.2.2.1
  unfold PawnPath.dx at file
  have a : (l m.src).origin=(t.1,1) := by
    apply Prod.ext _ h.2.1
    have b := congrArg Prod.fst eq
    simp only at b
    omega
  rw [←dst]
  simp [record,isCastle,write,Label.add,a]

#print axioms Tracks.step
#print axioms Limit.step
end Chess.Cpp.Deaths
