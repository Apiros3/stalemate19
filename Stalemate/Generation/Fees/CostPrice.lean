import Stalemate.Generation.Scan.ScanStream
import Stalemate.Search.Victims.VictimGrid
/-! Pawn prices depend only on the supplemental-branch flag, origin file
    and target square. Use exact finite tabulation, preserving the original
    behavior outside the cached range. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Cpp Chess.Cpp.Victim.Exec

private def prices : Bool → Box (Box Nat)
  | false => cache (fun a => cache (drop false a.1))
  | true => cache (fun a => cache (drop true a.1))

private theorem prices_eq (supp : Bool) (a t : Sq) :
    ((prices supp).run a).run t=drop supp a.1 t := by
  cases supp <;> simp only [prices,cache_eq]

def cachedPrice (supp : Bool) (a : Sq) (c : Int) : Nat :=
  if 0≤c then if a.2=1 ∧ c<64 then ((prices supp).run a).run (Keys.dest c) else 0 else 0

theorem cachedPrice_eq (supp : Bool) (a : Sq) (c : Int) :
    cachedPrice supp a c=price supp a c := by
  simp only [cachedPrice,prices_eq,price,dropAt]

@[noinline] def cachedTotal (b : Seed) : Nat :=
  account b.value (cachedPrice b.sh.1) pawns

theorem cachedTotal_eq (b : Seed) : cachedTotal b=b.totalPrice := by
  simp only [cachedTotal,Seed.totalPrice,account,cachedPrice_eq]

#print axioms cachedTotal_eq
end Chess.Generator.Scan.Rapid
