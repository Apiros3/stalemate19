import Stalemate.Generation.Capture.SeedGate
/-! Cache king-to-pawn geometry and classify each pawn only once. Use the
    list of unpinned pawns for both king-wide compulsory-blocker counts.
    Duplicates and off-board points in an input array need no assumptions. -/
namespace Chess.Generator.Scan.Gate
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed

structure Rays where
  gap : List Sq
  back : List Sq

def rays (k t : Sq) : Rays :=
  ⟨squares.filter fun u => between t k u,
   squares.filter fun u => decide (Near t u ∧ between u k t=true)⟩

def allRays := Victim.Exec.cache fun k => Victim.Exec.cache (rays k)

def screened (k : Sq) (ps : List Sq) (t : Sq) : Bool :=
  let r := (allRays.run k).run t
  r.back.any (fun u => decide (u ≠ k ∧ u∉ps)) &&
  r.gap.all (fun u => decide (u ≠ k ∧ u∉ps))

theorem screen (k : Sq) (ps : List Sq) (t : Sq) :
    screened k ps t=true ↔ Endpoint.Screen (fun u => u∈ps ∨ u=k) k t := by
  simp only [screened,allRays,Victim.Exec.cache_eq,rays,Endpoint.Screen,
    Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,⟨on,near,between⟩,ne,no⟩,gap⟩
    refine ⟨?_,u,on,near,between,fun h => h.elim no ne⟩
    intro x hx line
    obtain ⟨off,clear⟩ := gap x ⟨hx,line⟩
    exact fun h => h.elim clear off
  · rintro ⟨gap,u,on,near,line,free⟩
    refine ⟨⟨u,⟨on,near,line⟩,fun e => free (.inr e),fun e => free (.inl e)⟩,?_⟩
    rintro x ⟨hx,px⟩
    exact ⟨fun e => gap x hx px (.inr e),fun e => gap x hx px (.inl e)⟩

def loose (k : Sq) (ps : List Sq) := ps.filter fun t => !(screened k ps t)

def fronts (k : Sq) (ps mobile : List Sq) :=
  (ps.filter fun t => decide (ahead t∉ps ∧ ahead t≠k ∧ (t.1=k.1 ∨ t∈mobile))).map ahead

def liable (mobile caps : List Sq) :=
  caps.filter fun u => mobile.any fun t => decide (u.2=t.2+1 ∧ one t.1 u.1=true)

variable (b : Seed)

def unpinned := loose b.k (Pawnset.taken b.slots)
def blocks := fronts b.k (Pawnset.taken b.slots) (unpinned b)
def frontOwn := liable (unpinned b) (blocks b)

theorem loose_eq (t : Sq) :
    t∈unpinned b ↔ t∈Pawnset.taken b.slots ∧ ¬Endpoint.Screen b.pk b.k t := by
  simp only [unpinned,loose,List.mem_filter,Bool.not_eq_true',Seed.pk,Seed.p]
  apply and_congr_right; intro _
  exact Bool.eq_false_iff.trans (not_congr (screen b.k (Pawnset.taken b.slots) t))

theorem front_eq (u : Sq) : u ∈ blocks b ↔ b.caps u := by
  simp only [blocks,fronts,List.mem_map,List.mem_filter,decide_eq_true_eq,loose_eq]
  constructor
  · rintro ⟨t,⟨mem,off,ne,c⟩,rfl⟩
    refine ⟨fun h => h.elim off ne,t,mem,rfl,?_⟩
    rintro ⟨pin,file⟩
    exact c.elim file (fun h => h.2 pin)
  · rintro ⟨off,t,mem,rfl,no⟩
    refine ⟨t,⟨mem,fun h => off (.inl h),fun h => off (.inr h),?_⟩,rfl⟩
    by_cases file : t.1=b.k.1
    · exact .inl file
    · exact .inr ⟨mem,fun pin => no ⟨pin,file⟩⟩

theorem own_eq (u : Sq) : u ∈ frontOwn b ↔ b.own u := by
  simp only [frontOwn,liable,List.mem_filter,front_eq,List.any_eq_true,loose_eq,decide_eq_true_eq,
    Seed.own,and_assoc]

@[noinline] def evaluate (h d w total : Nat) (caps own : List Sq) : Bool :=
  let count := capD (fun u => u ∈ caps)
  decide ((h:Int) + d + count - w ≤ 9 ∧
    (total:Int) + count + taxD (fun u => u∈caps) ≤ 9 + 2*w ∧
    countD (fun u => u.2<6 ∧ u∈own) ≤ w)

@[noinline] def fastCommon : Bool :=
  let x := b.run
  let ps := Pawnset.taken b.slots
  let mobile := loose b.k ps
  let caps := fronts b.k ps mobile
  evaluate x.s.h x.s.d x.s.w b.totalPrice caps (liable mobile caps)

theorem fastCommon_eq : fastCommon b=common b := by
  change evaluate b.run.s.h b.run.s.d b.run.s.w b.totalPrice (blocks b) (frontOwn b) = _
  apply Bool.eq_iff_iff.mpr
  simp only [evaluate,common,decide_eq_true_eq,capD_eq,taxD_eq,countD_eq,front_eq,own_eq]
  rfl

#print axioms fastCommon_eq

def quickTest (n : Nat) (go : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) : Bool :=
  if fastCommon ⟨sh,slots,cs,k,[]⟩ then
    ((bank cs).run k).all (entry n go sh slots cs k)
  else true

theorem quickTest_eq (n : Nat) (go : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) :
    quickTest n go sh slots cs k =
      (Endpos.subsets officers).all (fun a => visit n go ⟨sh,slots,cs,k,a⟩) := by
  rw [quickTest,fastCommon_eq,read]
  exact simple .. 

def quickShard (n : Nat) (go : CheckRow) (sh : Bool × Nat) :=
  scanCalls sh.1 pawns {rem:=sh.2} fun slots =>
    modes.all fun cs =>
      (squares.filter fun k => decide
        (k ∉ Pawnset.taken slots ∧ sh.2 + trip officerDistance cs k (4,0) king ≤ 9)).all fun k =>
        quickTest n go sh slots cs k

def quickAll (n : Nat) (go : CheckRow) := batches.all (quickShard n go)

theorem quickShard_eq (n : Nat) (go : CheckRow) (sh : Bool × Nat) :
    quickShard n go sh=checkShard n go sh := by
  simp only [quickShard,checkShard,quickTest_eq]

theorem quickAll_eq (n : Nat) (go : CheckRow) :
    quickAll n go = (generatedRows n).all go := by
  unfold quickAll
  rw [show quickShard n go=checkShard n go from funext (quickShard_eq _ _)]
  exact checkAll_eq _ _

#print axioms quickAll_eq
end Chess.Generator.Scan.Gate
