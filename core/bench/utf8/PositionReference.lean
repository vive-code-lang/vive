import Vive.Values.Run

open Vive.Values

def main (args : List String) : IO Unit := do
  let [source, pairs, cases] := args | throw (IO.userError "expected raw and paired sources and Rust position cases")
  let p ← IO.ofExcept (check (← readProgram source))
  let mut total := 0
  for line in (← IO.FS.readFile cases).trim.splitOn "\n" do
    let root :: start :: count :: expected :: rest := line.splitOn " "
      | throw (IO.userError "malformed Rust position case")
    let bytes : ByteArray := ⟨(rest.map (fun s => s.toNat!.toUInt8)).toArray⟩
    let input := if root == "raw_mutable_input" then HostInput.mutbytes bytes else HostInput.bytes bytes
    let inputs := if root == "raw_window" || root == "raw_related_window"
      then [input,.word start.toNat!.toUInt64,.word count.toNat!.toUInt64] else [input]
    let (report, memory) ← IO.ofExcept (runHostObserved p root inputs)
    let result := expected.toNat?.map Nat.toUInt64
    unless report.ok == result.isSome && report.word == result && report.fault.isNone &&
        report.allocationsAttempted == 0 && memory.map ByteArray.data == #[bytes.data] do
      throw (IO.userError s!"{line}: {repr report}")
    total := total + 1
  IO.println s!"{total} raw byte-position Reference calls agree with Rust; inputs intact and zero modeled allocations"
  let paired ← IO.ofExcept (check (← readProgram pairs))
  let rows : List (List UInt8 × List UInt8 × Option UInt64) :=
    [([255,97],[97],none), ([],[195,169],some 195), ([97],[98],some 98),
     ([97],[97],some 97), ([97],[],none)]
  for (a,b,expected) in rows do
    let (report,memory) ← IO.ofExcept (runHostObserved paired "right_first"
      [.bytes ⟨a.toArray⟩, .bytes ⟨b.toArray⟩])
    unless report.ok == expected.isSome && report.word == expected && report.fault.isNone &&
        report.allocationsAttempted == 0 && memory.map ByteArray.data == #[a.toArray,b.toArray] do
      throw (IO.userError s!"pair {a}, {b}: {repr report}")
  IO.println s!"{rows.length} paired byte-position Reference calls agree with Rust"
