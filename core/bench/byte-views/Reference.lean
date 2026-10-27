import Vive.Values.Run
import Vive.Values.Check

open Vive.Values

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def same (got expected : Array ByteArray) := got.map ByteArray.data == expected.map ByteArray.data

private def verify (name : String) (test : Bool) : IO Unit :=
  unless test do throw <| IO.userError s!"failed byte-view check: {name}"

private def checkCopies (p : Checked) (src dst : ByteArray) : IO Unit := do
  let copy := fun (src dst : ByteArray) (i : UInt64) =>
    IO.ofExcept <| runHostObserved p "copy_pair" [.bytes src, .mutbytes dst, .word i]
  let (r, buffers) ← copy src dst 0
  verify "shared reborrow, exclusive write, fixed lengths" <|
    r.ok && r.word == some 246 && same buffers #[src, bytes [240, 8, 9]] && r.allocationsAttempted == 0
  let (r, buffers) ← copy src dst 1
  verify "256 refuses without truncating" (!r.ok && same buffers #[src, dst])
  let (r, buffers) ← copy src dst 2
  verify "last byte is accessible" (r.ok && r.word == some 6 && same buffers #[src, bytes [7, 8, 0]])
  for idx in [3, 18446744073709551615] do
    let (r, buffers) ← copy src dst idx
    verify "OOB reads preserve both views" (!r.ok && same buffers #[src, dst])
  let (r, buffers) ← copy src (bytes []) 0
  verify "OOB write preserves a zero-length destination" (!r.ok && same buffers #[src, bytes []])
  let (r, buffers) ← copy (bytes []) dst 0
  verify "zero-length source refuses" (!r.ok && same buffers #[bytes [], dst])

private def checkFailures (p : Checked) (dst : ByteArray) : IO Unit := do
  let (r, buffers) ← IO.ofExcept <| runHostObserved p "rejected" [.mutbytes dst]
  verify "refusal leaves the preceding successful store in host memory" <|
    !r.ok && r.fault.isNone && same buffers #[bytes [255, 8, 9]]
  let (r, buffers) ← IO.ofExcept <| runHostObserved p "faulting" [.mutbytes dst]
  verify "fault leaves the caller's bytes intact" <|
    !r.ok && r.fault.isSome && same buffers #[bytes [42, 8, 9]] && r.ownersReleased.isEmpty
  verify "read-only host value is not writable" <|
    match runHostObserved p "rejected" [.bytes dst] with | .error _ => true | .ok _ => false

def main : IO Unit := do
  let p ← IO.ofExcept <| check (← readProgram "bench/byte-views/reference.vive")
  let src := bytes [120, 128, 0]
  let dst := bytes [7, 8, 9]
  checkCopies p src dst
  checkFailures p dst
  let loans ← IO.ofExcept <| check (← readProgram "bench/byte-views/native.vive")
  let (r, buffers) ← IO.ofExcept <| runHostObserved loans "reborrow" [.mutbytes src, .word 1]
  verify "two readers of one writable argument followed by a write" <|
    r.ok && r.word == some 256 && same buffers #[bytes [120, 42, 0]]
  for (a, n, want) in ([(1, 63, 0x8000000000000000), (3, 64, 3), (5, 65, 10),
                         (0x8000000000000000, 1, 0)] : List (UInt64 × UInt64 × UInt64)) do
    let (ok, result) ← IO.ofExcept <| runWords p "left_shift" [a, n]
    verify "left shifts wrap and mask the count" (ok && result == some want)
  IO.println "byte views: shared calls, successful writes, bounds, refusal, fault and masked shifts passed"
