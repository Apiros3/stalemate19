import ScanCertificate
/-! Small execution controls. No recorded potential, bid or move tree is
    passed to verify. These guards are regression tests. -/
namespace Chess.Generator.Scan
open Chess.Cpp
def controls : List (Nat × Nat × Raw) :=
  [(17,41,#[-1,1,-1,-1,6,-1,13,7,8,-1,10,-1,12,-1,-1,15,0,4,8194,9764864,0,0,0]),
   (17,384,#[22,21,-1,14,13,5,6,7,-1,-1,10,-1,12,-1,23,15,0,0,6295552,2147745792,1,0,0]),
   (18,608,#[21,11,4,5,12,14,6,7,-1,-1,-1,-1,-1,13,23,15,0,0,2099200,2147483648,1,0,0]),
   (18,634,#[-1,12,15,6,13,5,21,7,-1,-1,-1,-1,-1,22,14,-1,0,1,2101248,1073741824,1,1,1])]
#eval show IO Unit from do
  for (n,i,x) in controls do
    let start ← IO.monoMsNow
    unless verify n x do throw (IO.userError s!"Control {n}/{i} failed")
    IO.println s!"Checked {n}/{i} in {(← IO.monoMsNow)-start} ms"
end Chess.Generator.Scan
