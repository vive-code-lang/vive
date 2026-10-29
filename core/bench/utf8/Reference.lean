import Vive.Values.Run

open Vive.Values

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected Vive source and Rust controls")
  let p ← IO.ofExcept (check (← readProgram source))
  let mut scans := 0
  let mut owned := 0
  for line in (← IO.FS.readFile cases).trimAscii.toString.splitOn "\n" do
    let code :: mask :: octets ← (line.splitOn " ").mapM number
      | throw (IO.userError "expected Rust validation result and boundary mask")
    let bytes : ByteArray := ⟨(octets.map Nat.toUInt8).toArray⟩
    let (scan, regions) ← IO.ofExcept (runHostObserved p "scan" [.bytes bytes])
    unless scan.ok && scan.word == some code.toUInt64 && regions.map ByteArray.data == #[bytes.data] do
      throw (IO.userError s!"scan {octets} {code} {repr scan}")
    scans := scans + 1
    for index in [0, bytes.size / 2, bytes.size, bytes.size + 1].eraseDups do
      for denied in [false,true] do
        let dst : ByteArray := ⟨Array.replicate (bytes.size + 2) 165⟩
        let policy : RunPolicy := {denyAttempt := if denied then some 0 else none}
        let (report, memory) ← IO.ofExcept (runHostObserved p "owned"
          [.bytes bytes, .mutbytes dst, .word index.toUInt64, .word 1] 100000 policy)
        let valid := code % 8 == 0
        let wantsAlloc := valid && !bytes.isEmpty
        let admitted := valid && !(denied && wantsAlloc)
        let boundary := (mask / 2^index) % 2
        let result := 4*bytes.size + (if bytes.isEmpty then 2 else 0) + boundary
        let output := if admitted then some result.toUInt64 else none
        let dest := if admitted then #[165] ++ bytes.data ++ #[165] else dst.data
        unless report.ok == admitted && report.word == output && report.fault.isNone &&
            report.allocationsAttempted == (if wantsAlloc then 1 else 0) && report.elementsHeld == 0 &&
            report.ownersCreated == report.ownersReleased.size && memory.map ByteArray.data == #[bytes.data,dest] do
          throw (IO.userError s!"owned {octets} {index} {denied} {repr report}")
        owned := owned + 1
  IO.println s!"{scans} Rust validation outcomes and {owned} owned Reference outcomes"
