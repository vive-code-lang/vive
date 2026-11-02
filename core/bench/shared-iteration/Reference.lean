import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def word (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw (IO.userError s)
  return n.toUInt64

def main (args : List String) : IO Unit := do
  let [source, entry, file] := args | throw (IO.userError "expected source, entry, cases")
  let p ← Vive.Compiler.load source
  let mut total := 0
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let [n, reserve, edit, pattern, limit, mode, rows, left, held, wire] := line.splitOn " "
      | throw (IO.userError line)
    let args ← [n, reserve, edit, pattern, limit, mode].mapM word
    let expected ← [rows, left, held].mapM word
    let cap := (args[0]!).toNat * 24 + 5
    let original := Array.replicate cap (0xb9 : UInt8)
    let encoded ← if wire == "-" then pure [] else (wire.splitOn ",").mapM word
    let bytes := encoded.flatMap fun x => (List.range 8).map fun i => (x >>> (i*8).toUInt64).toUInt8
    let final := bytes.toArray ++ original.extract bytes.length cap
    let (r, regions) ← IO.ofExcept (runHostObserved p entry
      (args.map HostInput.word ++ [.mutbytes ⟨original⟩]) 2000000)
    unless r.ok && r.fault.isNone && r.outputs.map Prod.snd == expected &&
        regions.map ByteArray.data == #[final] do throw (IO.userError s!"{line} {repr r}")
    total := total + 1
  IO.println s!"{total} interpreted {entry} frames matched all words and destination bytes"
