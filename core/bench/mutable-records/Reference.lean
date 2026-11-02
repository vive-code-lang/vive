import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

private def bytesOf (s : String) : IO ByteArray := do
  if s == "-" then return ByteArray.empty
  let xs ← (s.splitOn ",").mapM fun x => do
    let some v := x.toNat? | throw (IO.userError x)
    return v.toUInt8
  return ⟨xs.toArray⟩

def main (args : List String) : IO Unit := do
  let [src, path] := args | throw (IO.userError "expected record source and input tape")
  let p ← Vive.Compiler.load src
  let mut total := 0
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let [initial, base, count, stride, i, j, field, ok, result, final] := line.splitOn " "
      | throw (IO.userError line)
    let original ← bytesOf initial
    let expected ← bytesOf final
    let words ← [base,count,stride,i,j,field].mapM fun s => do
      let some n := s.toNat? | throw (IO.userError s)
      return HostInput.word n.toUInt64
    let (report, views) ← IO.ofExcept (runHostObserved p "record_case" (.mutbytes original :: words))
    let good := ok == "1"
    unless report.fault.isNone && report.ok == good && report.allocationsAttempted == 0 &&
        report.word == (if good then result.toNat?.map Nat.toUInt64 else none) &&
        views.map ByteArray.data == #[expected.data] do
      throw (IO.userError s!"{line}: {repr report}")
    total := total + 1
  IO.println s!"{total} exact mutable record images"
