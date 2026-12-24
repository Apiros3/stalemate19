import Stalemate.Generation.Capture.CapWave
/-! The functional form of visit is a pointwise definition. Return a
    structure at each step to force construction of the array before
    the next wave is entered, including under Lean's eta expansion. -/
namespace Chess.Post.Wave

structure Box where
  run : Labels

@[noinline] def tab (f : Labels) : Box :=
  let a := ((List.range 64).map fun i => f (i%8,i/8)).toArray
  ⟨fun s => if s.1<8 ∧ s.2<8 then
    match a[s.1+8*s.2]? with
    | some y => y
    | none => f s
  else f s⟩

theorem tab_eq (f : Labels) : (tab f).run=f := stored _

@[noinline] def waves (e : Arc) : Nat → List Sq → Box → Box
  | 0,_,d => d
  | n+1,xs,d =>
    let c := best d.run xs top
    if c<top then
      let wave := front xs d.run c
      let row := tab (fun t => best (fun s => c + e s t) wave (d.run t))
      waves e n (rest xs d.run c) row
    else d

def quick (e : Arc) (seed : Labels) : Box :=
  waves e 64 squares (tab (fun s => min top (seed s)))

theorem waves_eq (e : Arc) (n : Nat) (xs : List Sq) (d : Box) :
    (waves e n xs d).run=sweep e n xs d.run := by
  induction n generalizing d xs with
  | zero => rfl
  | succ n ih =>
    rw [waves,sweep]
    split
    · rw [ih]; rfl
    · rfl

theorem quick_eq (e : Arc) (seed : Labels) : (quick e seed).run=visit e seed := by
  rw [quick,waves_eq]
  rfl

#print axioms quick_eq
end Chess.Post.Wave
