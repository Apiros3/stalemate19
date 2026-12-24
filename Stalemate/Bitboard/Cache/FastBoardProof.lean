import Stalemate.Bitboard.Engine.StreamingSearch
namespace BitSearch.Fast
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

private def moved (b : Board) (i k a t : Nat) (bytes : ByteArray) (w bl : U) :=
  let mask := sq a ||| sq t
  let u := b.toggle k mask
  let ep := if k==5 && (a+16==t || t+16==a) then (a+t)/2 else 64
  {u with idx:=bytes,w:=w,b:=bl,flags:=remRights b.flags i,ep:=ep}

private def colored (b : Board) (i k a t : Nat) (bytes : ByteArray) :=
  let mask := sq a ||| sq t
  if i<16 then moved b i k a t bytes (b.w ^^^ mask) b.b
  else moved b i k a t bytes b.w (b.b ^^^ mask)

private def movedAux (b : Board) (i k a t pay : Nat) :=
  let xs := ((b.idx.set! a 32).set! t i.toUInt8).set! (64+i) t.toUInt8
  if pay==1 then colored b i k a t (xs.set! (128+i) (xs[128+i]! + 1))
  else colored b i k a t xs

private theorem moved_eq (b : Board) (i k a t : Nat) (bytes : ByteArray) (w bl : U) :
    moved b i k a t bytes w bl =
    let mask := sq a ||| sq t
    let ep := if k==5 && (a+16==t || t+16==a) then (a+t)/2 else 64
    ⟨bytes,w,bl, if k==0 then b.ro ^^^ mask else b.ro, if k==1 then b.kn ^^^ mask else b.kn,
    if k==2 then b.bi ^^^ mask else b.bi, if k==3 then b.qu ^^^ mask else b.qu,
    if k==4 then b.ki ^^^ mask else b.ki, if k≥5 then b.pa ^^^ mask else b.pa,
    remRights b.flags i, ep⟩ := by
  unfold moved Board.toggle
  split <;> try rfl
  rename_i h₀ h₁ h₂ h₃ h₄
  change k ≠ 0 at h₀
  change k ≠ 1 at h₁
  change k ≠ 2 at h₂
  change k ≠ 3 at h₃
  change k ≠ 4 at h₄
  have hk : k≥5 := by omega
  simp only [beq_iff_eq,h₀,h₁,h₂,h₃,h₄,hk,if_false,if_true]

private theorem aux_eq (b : Board) (i k a t pay : Nat) :
    quiet b i k a t pay = movedAux b i k a t pay := by
  by_cases paid : (pay==1)=true <;> by_cases side : i<16 <;>
    simp only [quiet,movedAux,colored,paid,side,Bool.false_eq_true,if_true,if_false,moved_eq]

theorem quiet_eq (b : Board) (i t pay : Nat) :
    quiet b i (b.kind i) (b.pos i) t pay = b.make ⟨i,t,32,6,32⟩ pay := by
  rw [aux_eq]
  rfl

theorem make_eq (b : Board) (i t cap pr rook pay : Nat) :
    make b i (b.kind i) (b.pos i) t cap pr rook pay =
    b.make ⟨i,t,cap,pr,rook⟩ pay := by
  unfold make
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    exact quiet_eq b i t pay
  · rfl

private abbrev Flag := MProd (Option Bool) PUnit
private def startFlag : Flag := ⟨none,PUnit.unit⟩
private def checkRay (g : Geo) (s : Nat) (occ : U) (a : Nat) (_ : Flag) :
    Id (ForInStep Flag) :=
  if g.between[a*64+s]! &&& occ == 0 then .done ⟨some true,PUnit.unit⟩ else .yield startFlag

private def loop (g : Geo) (s : Nat) (occ : U) (fuel : Nat) (x : U) :=
  match (foldBits (checkRay g s occ) fuel x startFlag).fst with
  | none => false
  | some a => a

private def asFlag (ans : Bool) : Flag :=
  if ans then ⟨some true,PUnit.unit⟩ else startFlag

private theorem raw_eq (g : Geo) (s : Nat) (occ : U) (fuel : Nat) (x : U) :
    foldBits (checkRay g s occ) fuel x startFlag = asFlag (ray g s occ fuel x) := by
  induction fuel generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [foldBits,ray]
    by_cases z : (x==0)=true
    · rw [if_pos z,if_pos z]; rfl
    · rw [if_neg z,if_neg z]
      generalize b : (g.between[lsb x*64+s]! &&& occ == 0) = yes
      cases yes
      · rw [show checkRay g s occ (lsb x) startFlag = .yield startFlag from by
          unfold checkRay; rw [b]; rfl]
        exact ih (eraseLow x)
      · rw [show checkRay g s occ (lsb x) startFlag = .done ⟨some true,PUnit.unit⟩ from by
          unfold checkRay; rw [b]; rfl]
        rfl

private theorem loop_eq (g : Geo) (s : Nat) (occ : U) (fuel : Nat) (x : U) :
    loop g s occ fuel x = ray g s occ fuel x := by
  rw [loop,raw_eq]
  cases ray g s occ fuel x <;> rfl

theorem inCheck_eq (b : Board) (g : Geo) (c : Nat) :
    inCheck b g c = b.check g c := by
  unfold inCheck Board.check Board.attacked
  simp only [Id.run, pure_bind]
  split
  · rfl
  · rw [←loop_eq]
    suffices ∀ x : U, (x != 0 && loop g (b.pos (c*16+4)) (b.w ||| b.b) 64 x) =
        loop g (b.pos (c*16+4)) (b.w ||| b.b) 64 x by exact this _
    intro x
    by_cases h : x=0
    · rw [h,loop_eq,ray]
      rfl
    · simp [h]

#print axioms quiet_eq
#print axioms make_eq
#print axioms inCheck_eq
end BitSearch.Fast
