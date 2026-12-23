import ScanCombined

/-! Profiling data, kept separate from certificate generation. -/
open Chess Chess.Generator Chess.Generator.Scan Chess.Kind Chess.Cpp Chess.Ledger
open Chess.Endpoint Chess.Reconstruct Chess.Generator.Cpp

def main : IO Unit := do
  let out ← IO.getStdout
  for supp in [false,true] do
    for a in pawns do
      for rem in List.range 10 do
        for prom in [false,true] do
          let st : Pawnset.State := { rem, prom }
          let opts := (Pawnset.choices a rem prom).filter fun c => decide (Pawnset.pcost a c ≤ rem)
          out.putStrLn s!"opts {supp.toNat} {a.1} {rem} {prom.toNat} {opts.length}"
          for c in opts do
            let nx := st.next supp a c
            let t := if c<0 then 64 else index (Keys.dest c)
            out.putStrLn s!"{c} {nx.rem} {nx.prom.toNat} {nx.miss} {nx.d+nx.e} {nx.saved} {t}"
  for sh in batches do
    out.putStrLn s!"batch {sh.1.toNat} {sh.2} {modes.length}"
    for cs in modes do
      let ks := squares.filter fun k => decide (sh.2 + trip officerDistance cs k (4,0) king ≤ 9)
      out.putStrLn s!"{ks.length} {String.intercalate " " (ks.map fun s => toString (index s))}"
