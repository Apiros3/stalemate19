import RapidSegments
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket

def readWindow (s : String) : IO (List Raw) := do
  let x ← IO.FS.readFile s
  if x.isEmpty then return []
  let some rs := lines (if x.endsWith "\n" then x.dropRight 1 else x)
    | throw (IO.userError "Invalid archive")
  return rs

def main (args : List String) : IO Unit := do
  let a::b::batch::path := args | throw (IO.userError "Expected ODD EVEN BATCH [PATH...]")
  let some i := batch.toNat? | throw (IO.userError "Expected batch number")
  let some js := path.mapM String.toNat? | throw (IO.userError "Expected path")
  let some w := Split.select i js | throw (IO.userError "Invalid path")
  IO.println s!"batch={i} path={js} children={(Split.children w).length}"
  if a=="--width" then return
  let started ← IO.monoMsNow
  let (o,e) ← if a=="-" then pure ((fun _ => false),(fun _ => false)) else do
    let odds ← readWindow a
    let evens ← readWindow b
    IO.println s!"odd={odds.length} even={evens.length}"
    pure (Ticket.index odds,Ticket.index evens)
  let loaded ← IO.monoMsNow
  IO.println s!"load_ms={loaded-started}"
  (← IO.getStdout).flush
  let ok := Rapid.runWork o e w
  IO.println s!"passed={ok} elapsed_ms={(← IO.monoMsNow)-loaded}"
  unless ok do throw (IO.userError "Rejected subtree")
