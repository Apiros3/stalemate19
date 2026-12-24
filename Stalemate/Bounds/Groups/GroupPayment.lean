import Stalemate.Bounds.Groups.GroupDistance
namespace Chess.Groups
open Kind Ledger Cpp

variable {p q : Pos} {k z : Kind} {m : Move} {l out : Labels} {ms : List Move}
  {s i t : Sq} {b : Arrival} {tg : Targets} {pending : Option Bool} {d e : Nat}

/-- Every future capture of this origin can be traced back to the same
    live origin now. Its landing square has an Access witness with no
    more charges than ordinary White moves of that particular identity. -/
theorem access (plan : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l) (ends : EndsAt tg q out)
    (kingLive : tg (4,0) ≠ none)
    (mem : b ∈ events p l ms) (hit : b.hit=some i) :
    tg i=none ∧ b.dst ∈ squares ∧
      ∃ s z, s ∈ squares ∧ p.board s=some (white,z) ∧ (l s).origin=i ∧
        Access pending p i s b.dst z ((spenders tg p l ms).count i) := by
  induction plan with
  | nil => contradiction
  | @cons p q l out m ms k rem ok tail ih =>
    rcases event_mem ok mem with ⟨side,rfl⟩|later
    · exact ⟨taken_missing ok side g hit tail.trace ends,(side_data ok).2.1,
        first_access ok side hit _ _⟩
    · obtain ⟨absent,ht,a,z,ha,occ,id,reach⟩ :=
        ih (valid_step g ok) (pristine_step clean ok) ends later
      refine ⟨absent,ht,?_⟩
      rw [spending ok]
      rcases occupied_record (l:=l) (roof:=5) ok occ with
        ⟨before,_,_,tag⟩|⟨rfl,w,tag⟩|⟨cs,rfl,w,tag⟩
      · rw [tag] at id
        exact ⟨a,z,ha,before,id,reach.stationary ok tail.permitted before (by omega)⟩
      · have side := (Prod.mk.inj w).1.symm
        rw [tag] at id
        change (l m.src).origin=i at id
        have ordinary : isCastle k m ≠ true := by
          intro cs
          rw [(castle_unmoved clean ok side cs).1] at id
          change (4,0)=i at id
          exact kingLive (id.symm ▸ absent)
        have bill : consumes tg p l k m = 1 := by
          simp [consumes,side,white,ordinary,id,absent]
        rw [if_pos (And.intro bill id)]
        have src := (side_data ok).2.2
        rw [side] at src
        rw [(Prod.mk.inj w).2] at reach
        exact ⟨m.src,k,(side_data ok).1,src,id,Access.moving ok tail.permitted side ordinary g ht reach⟩
      · have side := (Prod.mk.inj w).1.symm
        have prior := (castle_info ok cs).2.2.2.1
        have off := (castle_unmoved clean ok side cs).2
        rw [side] at prior tag reach ha id
        rw [tag,off] at id
        change corner white (short m)=i at id
        rw [(Prod.mk.inj w).2] at reach
        have main : earlier p k m rem=some (short m) := by simp [earlier,side,cs]
        have hs : corner white (short m) ∈ squares := by cases short m <;> decide
        refine ⟨_,_,hs,prior,by rw [off]; exact id,.castle _ main id.symm ?_⟩
        have no := castle_last ok side cs tail.permitted
        cases reach with
        | direct dist =>
          by_cases equal : transit white (short m) = b.dst
          · exact .inr equal.symm
          · have positive : distance rook (transit white (short m)) b.dst ≠ 0 :=
              fun e => equal ((distance_zero ha ht).mp e)
            exact .inl (by omega)
        | promoted bad | currentEP bad | laterEP bad => contradiction
        | castle sh someCastle => rw [no] at someCastle; contradiction

def initialLost (tg : Targets) (p : Pos) (l : Labels) (pending : Option Bool) :=
  victimMask p (missingLive tg p l) pending

theorem inMissing (hs : s ∈ squares) (occ : p.board s=some (white,z)) (absent : tg (l s).origin=none) :
    s ∈ missingLive tg p l := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_filter.mpr ⟨(mem_bits _).mpr hs,by simp [owns,occ]⟩,by simp [absent]⟩

theorem Access.withoutPayment (path : Access pending p i s t z d)
    (hs : s ∈ squares) (ht : t ∈ squares) (zero : d=0)
    (occ : p.board s=some (white,z)) (absent : tg (l s).origin=none) :
    t ∈ initialLost tg p l pending := by
  simp only [initialLost,victimMask,List.mem_append]
  cases path with
  | direct dist =>
    have eq := (distance_zero hs ht).mp (by omega : distance z s t = 0)
    subst t; exact .inl (.inl (inMissing hs occ absent))
  | promoted _ _ _ _ advance => omega
  | currentEP _ _ _ side ep => right; simp [side,ep]
  | laterEP _ pay => omega
  | castle sh plan _ witness =>
    have land := witness.resolve_left (by omega)
    left; right; simp [plan,land]

theorem bounded (plan : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (clean : Pristine p l) (ends : EndsAt tg q out)
    (kingLive : tg (4,0) ≠ none) :
    (costly (initialLost tg p l pending) (events p l ms)).length ≤ (spenders tg p l ms).length := by
  apply inject_count (rel:=fun event id => event.hit = some id)
  · exact ((once plan.trace g).filter _).filter _
  · intro event h
    obtain ⟨paid,miss⟩ := List.mem_filter.mp h
    obtain ⟨mem,hit⟩ := List.mem_filter.mp paid
    cases e : event.hit with
    | none => rw [e] at hit; contradiction
    | some id =>
      obtain ⟨absent,ht,s,z,hs,occ,eq,path⟩ := access plan g clean ends kingLive mem e
      have no : event.dst ∉ initialLost tg p l pending := by simpa using miss
      have debt : id ∈ spenders tg p l ms := by
        apply Decidable.byContradiction; intro notin
        rw [←eq] at absent
        exact no (path.withoutPayment hs ht (List.count_eq_zero_of_not_mem notin) occ absent)
      exact ⟨id,debt,rfl⟩

#print axioms access
#print axioms bounded
end Chess.Groups
