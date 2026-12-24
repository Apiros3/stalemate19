import Stalemate.Bounds.Groups.GroupArrival
namespace Chess.Groups
open Kind Ledger Cpp

variable {p q : Pos} {k : Kind} {m : Move} {l out : Labels} {ms : List Move}
  {s i : Sq} {b : Arrival} {tg : Targets}

theorem side_data (ok : allowed p k m=true) :
    m.src ∈ squares ∧ m.dst ∈ squares ∧ p.board m.src=some (p.turn,k) := by
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨(mem_squares _).mpr ok.1.1.1.1.1.1,(mem_squares _).mpr ok.1.1.1.1.1.2,ok.1.1.1.1.2⟩

theorem was_hit (ok : allowed p k m=true) (side : p.turn=black)
    (hit : (arrival p l k m).hit=some i) :
    ∃ z, p.board (victim p k m)=some (white,z) ∧ (l (victim p k m)).origin=i := by
  rcases enemy_only ok with no|⟨z,h⟩
  · simp [arrival,no] at hit
  · simp only [arrival,h,Option.map_some,Option.some.injEq] at hit
    rw [side] at h; exact ⟨z,h,Option.some.inj hit⟩

theorem bring_back (ok : allowed p k m=true) {z : Kind} {s : Sq}
    (occ : (after p k m).board s = some (white,z))
    (same : (record 5 p l k m s).origin=i) :
    ∃ s z, p.board s=some (white,z) ∧ (l s).origin=i := by
  rcases occupied_record (l:=l) (roof:=5) ok occ with
      ⟨atP,_,_,eq⟩|⟨_,own,eq⟩|⟨cs,_,own,eq⟩
  · exact ⟨s,z,atP,by rw [eq] at same; exact same⟩
  · exact ⟨m.src,k,by rw [(Prod.mk.inj own).1]; exact (side_data ok).2.2,
      by rw [eq] at same; exact same⟩
  · exact ⟨corner p.turn (short m),rook,by rw [(Prod.mk.inj own).1]; exact (castle_info ok cs).2.2.2.1,
      by rw [eq] at same; exact same⟩

theorem exists_pre (tr : Trace 5 p l ms q out) (mem : b ∈ events p l ms) (hit : b.hit=some i) :
    ∃ s z, p.board s=some (white,z) ∧ (l s).origin=i := by
  induction tr with
  | nil => contradiction
  | cons ok _ ih =>
    rcases event_mem ok mem with ⟨side,rfl⟩|after
    · obtain ⟨z,h⟩ := was_hit ok side hit
      exact ⟨_,z,h⟩
    · obtain ⟨_,_,occ,eq⟩ := ih after
      exact bring_back ok occ eq

theorem gone (ok : allowed p k m=true) (side : p.turn=black)
    (g : Valid 5 p.board l) (hit : (arrival p l k m).hit=some i)
    {z : Kind} {s : Sq} (occ : (after p k m).board s=some (white,z))
    (same : (record 5 p l k m s).origin=i) : False := by
  obtain ⟨u,taken,id⟩ := was_hit ok side hit
  rcases occupied_record (l:=l) (roof:=5) ok occ with
      ⟨atP,_,_,eq⟩|⟨_,own,_⟩|⟨_,_,own,_⟩
  · rw [eq] at same
    have e := g.distinct _ _ _ _ atP taken (same.trans id.symm)
    subst s
    by_cases ep : takeEP p k m=true
    · have cs : isCastle k m=false := by simp [isCastle,(ep_facts ok ep).1]
      simp [after,cs,ep,victim] at occ
    · by_cases cs : isCastle k m=true
      · have loc := (castle_info ok cs).2.2.1
        have neq : m.dst ≠ transit p.turn (short m) := by rw [loc]; cases short m <;> simp [transit]
        have diff : m.dst ≠ corner p.turn (short m) := by rw [loc]; cases short m <;> simp [corner]
        simp only [victim,if_neg ep,after,if_pos cs,shift,if_neg neq,if_neg diff,ite_true] at occ
        simp [side,white,black] at occ
      · simp [victim,after,ep,cs,shift,side,white,black] at occ
  · simp [side,white,black] at own
  · simp [side,white,black] at own

theorem taken_missing (ok : allowed p k m=true) (side : p.turn=black)
    (g : Valid 5 p.board l) (hit : (arrival p l k m).hit=some i)
    (tail : Trace 5 (after p k m) (record 5 p l k m) ms q out)
    (endpt : EndsAt tg q out) : tg i=none := by
  obtain ⟨_,taken,id⟩ := was_hit ok side hit
  have birth := in_origins g taken
  rw [id] at birth
  cases target : tg i with
  | none => rfl
  | some goal =>
    obtain ⟨_,occ,e⟩ := findWhite_info (endpt i birth goal target)
    obtain ⟨_,_,seen,t⟩ := Routes.pull_back tail occ
    exact (gone ok side g hit seen (t.trans e)).elim

theorem once (tr : Trace 5 p l ms q out) (g : Valid 5 p.board l) :
    (events p l ms).Pairwise (fun a b => ∀ id, a.hit=some id → b.hit≠some id) := by
  induction tr with
  | nil => simp [events]
  | @cons p q l out m ms k ok tail ih =>
    rw [events_cons ok]
    dsimp only
    split
    · next side =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih (valid_step g ok)⟩
      intro b hb id h e
      obtain ⟨_,_,seen,t⟩ := exists_pre tail hb e
      exact gone ok side g h seen t
    · exact ih (valid_step g ok)

def spenders (tg : Targets) (p : Pos) (l : Labels) : List Move → List Sq
  | [] => []
  | m::ms =>
    let k := asKind p m.src
    let rest := spenders tg (after p k m) (record 5 p l k m) ms
    if consumes tg p l k m=1 then (l m.src).origin :: rest else rest

theorem spending (ok : allowed p k m=true) (tg : Targets) (l : Labels) (ms : List Move) (i : Sq) :
    (spenders tg p l (m::ms)).count i =
      (spenders tg (after p k m) (record 5 p l k m) ms).count i +
      (if consumes tg p l k m=1 ∧ (l m.src).origin=i then 1 else 0) := by
  rw [spenders,mover ok]
  by_cases h : consumes tg p l k m=1 <;> simp [h,List.count_cons]

#print axioms once
#print axioms taken_missing
end Chess.Groups
