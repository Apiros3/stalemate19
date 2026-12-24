import Stalemate.Generation.Cover.PlainQuick
import Stalemate.Generation.Cover.CoverChecks
import Stalemate.Generation.Cover.MatchFast
import Stalemate.Search.Victims.VictimGrid

/- Shared finite geometry and cached deciders. Each comparison is valid even
when the raw row is malformed and an off-board square is queried. -/
namespace Chess.Generator.Scan.Sprint
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Plain
open Chess.Cpp.Victim.Exec
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

structure Field (p : Sq → Prop) where
  eval : Sq → Bool
  spec : ∀ a, eval a = true ↔ p a

def Field.read {p : Sq → Prop} (f : Field p) : DecidablePred p :=
  fun a => decidable_of_iff (f.eval a=true) (f.spec a)

def stored {p : Sq → Prop} (v : Sq → Bool) (h : ∀ a, v a=true ↔ p a) : Field p :=
  ⟨(cache v).run,by rw [cache_eq];exact h⟩

def slab (k a : Sq) := squares.filter (between k a)
def slabs := cache fun k => cache (slab k)
def gap (k a : Sq) := ((slabs.run k).run a)

theorem gap_eq (k a : Sq) : gap k a = squares.filter (between k a) := by
  simp only [gap,slabs,cache_eq,slab]

def legalExtra (k a : Sq) :=
  decide (∃ t ∈ squares, t≠k ∧ Near k t ∧ ∃ z, attacks (fun _ => none) black z a t=true)
@[never_extract, noinline] def extraTable (k : Sq) := cache (legalExtra k)
def extras := cache fun k => Thunk.mk fun _ => extraTable k
def rawAt (k a : Sq) := ((extras.run k).get).run a
theorem rawAt_eq (k a : Sq) : rawAt k a = legalExtra k a := by
  rw [rawAt,extras,cache_eq]
  change (cache (legalExtra k)).run a=_
  rw [cache_eq]

def seats (r : Raw) := origins.filterMap (fun o => ((rowTargets r o).map Match.silhouette).map Prod.fst)

theorem seats_spec (r : Raw) (a : Sq) : a ∈ seats r ↔ (Match.input r).friends a := by
  simp only [seats,List.mem_filterMap,Match.input,Match.seated]
  apply exists_congr
  intro o
  apply and_congr_right
  intro _
  rcases (rowTargets r o).map Match.silhouette with _|⟨u,_|_⟩ <;> simp

structure BoardView (r : Raw) where
  fr : Field (Match.input r).friends
  cap : Field (Match.input r).caps
  pin : Field (Match.input r).pins
  esc : Field (Match.input r).escape
  obstacle : Sq → Bool
  correct : obstacle=(Match.input r).obs
  free : Thunk (Field (Match.input r).free)

@[noinline] def fromSeats (r : Raw) (fr : Field (Match.input r).friends) : BoardView r :=
  let c := Cpp.blockList r
  let cap : Field (Match.input r).caps :=
    ⟨fun a => decide (a ∈ c),fun _ => decide_eq_true_iff⟩
  let p := pinList r
  let pin : Field (Match.input r).pins :=
    ⟨fun a => decide (a ∈ p),fun _ => decide_eq_true_iff⟩
  let k := (Match.input r).king
  let obstacle := (cache fun a => (fr.eval a || cap.eval a) && decide (a≠k)).run
  let esc : Field (Match.input r).escape :=
    stored (fun a => decide (a.1<8 ∧ a.2<8 ∧ a≠k ∧ Near k a) && !fr.eval a) (by
      intro a
      simp only [Input.escape,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,fr.spec,decide_eq_true_eq,mem_squares,k,and_assoc])
  let free := Thunk.mk fun _ =>
    stored (p:=(Match.input r).free) (fun a => !fr.eval a && !cap.eval a &&
      !p.any (fun v => between v k a) && rawAt k a) (by
       intro a
       have e : rawAt k a=true ↔ (Match.input r).raw a := by
          rw [rawAt_eq,legalExtra,decide_eq_true_eq];rfl
       simp only [Input.free,e,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
         List.any_eq_true,fr.spec,cap.spec,and_assoc]
       rfl)
  ⟨fr,cap,pin,esc,obstacle,by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [obstacle,cache_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Input.obs,fr.spec,cap.spec,k],free⟩

@[noinline] def prepare (r : Raw) : BoardView r :=
  let seat := seats r
  let fr : Field (Match.input r).friends :=
    stored (fun a => decide (a ∈ seat)) (fun a => decide_eq_true_iff.trans (seats_spec r a))
  fromSeats r fr

variable {r : Raw} (v : BoardView r)

def BoardView.see (a : Sq) (z : Kind) (t : Sq) : Bool :=
  decide (a≠t) && match z with
  | pawn => nextRank black a.2 t.2 && one a.1 t.1
  | knight => (one a.1 t.1 && two a.2 t.2) || (two a.1 t.1 && one a.2 t.2)
  | bishop => diag a t && (gap a t).all (fun u => !v.obstacle u)
  | rook => orth a t && (gap a t).all (fun u => !v.obstacle u)
  | queen => (orth a t || diag a t) && (gap a t).all (fun u => !v.obstacle u)
  | king => near a.1 t.1 && near a.2 t.2

theorem BoardView.see_spec (a : Sq) (z : Kind) (t : Sq) :
    v.see a z t=true ↔ (Match.input r).attack a z t := by
  have path : (gap a t).all (fun u => !v.obstacle u)=clear (maskBoard (Match.input r).obs) a t := by
    rw [gap_eq,v.correct]
    apply Bool.eq_iff_iff.mpr
    simp only [clear,List.all_eq_true,List.mem_filter,and_imp,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_true_eq,maskBoard]
    apply forall_congr'
    intro u
    cases between a t u <;> cases (Match.input r).obs u <;> simp
  cases z <;> simp only [see,Input.attack,attacks,path]

def BoardView.ray (t a : Sq) :=
  let k := (Match.input r).king
  decide (a.1<8 ∧ a.2<8) && between a k t && !v.fr.eval a &&
    (gap a k).all (fun u => !(between u k t) || !v.obstacle u)

theorem BoardView.ray_spec (t a : Sq) : v.ray t a=true ↔ (Match.input r).ray t a := by
  simp only [ray,gap_eq,Input.ray,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,v.fr.spec,List.all_eq_true,List.mem_filter,line,mem_squares,v.correct,and_assoc]
  simp only [and_imp]
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
  repeat' first | apply and_congr_right; intro _ | apply forall_congr'; intro _
  constructor
  · exact fun h b => h.resolve_left (fun e => e b)
  · intro h; exact Decidable.byCases (fun e => Or.inr (h e)) (fun e => Or.inl e)

end Chess.Generator.Scan.Sprint
