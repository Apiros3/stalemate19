import CheckFast
import MatchFast
import PlainQuick
/-! A direct replay of the sampled plain and matching tests. -/
open Chess Chess.Cpp Chess.Generator.Scan
def main (args : List String) : IO Unit := do
  let [suite,mode] := args | throw (IO.userError "expected suite and mode")
  let out ← IO.getStdout
  for line in (← IO.FS.lines "plain_samples.txt") do
    let fields := line.splitOn " "
    if fields[0]! == suite then
      let slow := mode=="original"
      let row := ((fields.drop (if suite=="plain" then 3 else if suite=="weight" then 7 else 5)).map String.toInt!).toArray
      unless row.size==23 do throw (IO.userError "bad raw row")
      let start ← IO.monoNanosNow
      let result := if suite=="plain" then
          let cap := fields[2]!.toInt!
          if slow then Plain.test row cap else Plain.Fast.quick row cap
        else if suite=="weight" then
          let st : GState := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False,
            List.replicate fields[2]!.toNat! (0,0),fields[3]!.toNat!,fields[4]!.toNat!,
            fields[5]!.toNat!,fun _ => 0⟩
          let d := fields[6]!.toNat!
          if slow then Post.Check.fourTests row st d else Post.Check.Fast.checks row st d
        else
          let w := fields[2]!.toNat!
          let z := fields[3]!.toNat!
          let b := fields[4]!.toNat!
          if slow then Post.Match.Scan.test row w z b else Post.Match.Scan.Fast.test row w z b
      out.putStr s!"{suite} {mode} row {fields[1]!} result {result}"
      let stop ← IO.monoNanosNow
      out.putStrLn s!" wall_us {(stop-start)/1000}"
      out.flush
