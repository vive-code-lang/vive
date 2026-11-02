import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

def main (argv : List String) : IO Unit := do
  let [source,tape] := argv | throw (IO.userError "expected checked source and histories")
  let p ← Vive.Compiler.load source
  let mut cases := 0
  for line in (← IO.FS.readFile tape).splitOn "\n" do
    if line.isEmpty then continue
    let fields ← (line.splitOn " ").mapM fun s =>
      match s.toNat? with | some v => pure v | none => throw (IO.userError s)
    let n::m::first::stop::halt::mode::denied::ok::edge::image := fields | throw (IO.userError line)
    let original : ByteArray := ⟨Array.replicate ((n+m+2)*8) 255⟩
    let input := .mutbytes original :: [n,m,first,stop,halt,mode].map (fun w => HostInput.word w.toUInt64)
    let policy : RunPolicy := { denyAttempt := if denied == 99999 then none else some denied }
    let (r,views) ← IO.ofExcept (runHostObserved p "clone_case" input 2000000 policy)
    let mut expected := ByteArray.empty
    for x in image do
      for j in [:8] do expected := expected.push ((x >>> (8*j)).toUInt8)
    unless r.fault.isNone && r.ok == (ok==1) && r.word == (if ok==1 then some edge.toUInt64 else none) &&
        r.ownersCreated == r.ownersReleased.size && r.elementsHeld == 0 &&
        views.map ByteArray.data == #[(if ok==1 then expected else original).data] do
      throw (IO.userError s!"{line}: {repr r}")
    cases := cases+1
  IO.println s!"{cases} complete clone-from histories"
