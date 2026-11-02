import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

private def decode (s : String) : IO Nat := IO.ofExcept <|
  s.toNat?.elim (.error s!"invalid integer {s}") Except.ok

def main (args : List String) : IO Unit := do
  let [src, corpus] := args | throw (IO.userError "expected source and reference tape")
  let p ← Vive.Compiler.load src
  let mut checked := 0
  for line in (← IO.FS.readFile corpus).trim.splitOn "\n" do
    let fields ← (line.splitOn " ").mapM decode
    let inputs := .mutbytes ⟨Array.replicate 192 255⟩ ::
      (fields.take 7).map (fun n => HostInput.word n.toUInt64)
    let ok := fields[7]! == 1
    let output := fields.drop 8
    let expected := output.head?.map Nat.toUInt64
    let mut bytes := ByteArray.empty
    for word in output.drop 1 do
      for shift in [:8] do bytes := bytes.push ((word >>> (8*shift)).toUInt8)
    let image := bytes.data ++ Array.replicate (192 - bytes.size) 255
    let (r,images) ← IO.ofExcept (runHostObserved p "word_trace" inputs 200000)
    unless r.ok == ok && r.fault.isNone && r.word == expected && r.elementsHeld == 0 &&
           r.ownersCreated == r.ownersReleased.size && images.map ByteArray.data == #[image] do
      throw (IO.userError s!"slice join {fields.take 7}: {repr r}")
    checked := checked + 1
  IO.println s!"{checked} slice concat/join histories"
