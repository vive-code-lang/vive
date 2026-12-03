-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Surface.Frame.CodeLookup

def source : String := include_str "std/code_lookup.vive"

private def width (bound : Nat) : String :=
  if bound < 256 then "u8" else if bound < 65536 then "u16" else "u32"

/-- A power-of-two number of buckets keeps space linear in the input.
    Only the exact comparison in CodeLookup decides membership. -/
def tables (group : String) (names : Array String) : Array String × Nat × Nat := Id.run do
  let count := if names.size < 2 then 1 else 2 ^ ((names.size-1).log2 + 1)
  let mut buckets : Array (Array (String × Nat)) := Array.replicate count #[]
  let mut bytes := 0
  let mut longest := 0
  for i in [:names.size] do
    let name := names[i]!
    let chars := name.toUTF8
    let n := chars.size
    bytes := bytes + n
    longest := max longest n
    let key := (n * 257 + chars[0]!.toNat * 131 + chars[n/2]!.toNat * 17 + chars[n-1]!.toNat) % count
    buckets := buckets.modify key (·.push (name,i))
  let mut rows := #[s!"private table {group}_names u8 offsets {group}_offsets {width bytes}"]
  let mut tags := #[]
  let mut boundaries := #["0"]
  for bucket in buckets do
    let sorted := bucket.qsort fun a b =>
      if a.1.utf8ByteSize == b.1.utf8ByteSize then a.1 < b.1 else a.1.utf8ByteSize < b.1.utf8ByteSize
    for (name,ordinal) in sorted do
      rows := rows.push ("  \"" ++ name ++ "\"")
      tags := tags.push (toString ordinal)
    boundaries := boundaries.push (toString tags.size)
  rows := rows.push "end"
  for (suffix,values) in [("tags",tags),("buckets",boundaries)] do
    rows := rows ++ #[s!"private table {group}_{suffix} {width names.size}",
      "  " ++ String.intercalate " " values.toList, "end"]
  return (rows,longest,count-1)

end Vive.Surface.Frame.CodeLookup
