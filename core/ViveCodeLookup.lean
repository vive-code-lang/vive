-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Surface.Frame.CodeLookup

def source : String := include_str "std/code_lookup.vive"

private def width (bound : Nat) : String :=
  if bound < 256 then "u8" else if bound < 65536 then "u16" else if bound < 2^32 then "u32" else "u64"

/-- A power-of-two number of buckets keeps space linear in the input.
    Only the exact comparison in CodeLookup decides membership. -/
def tables (group : String) (names : Array (String × Nat)) : Array String × Nat × Nat := Id.run do
  let count := if names.size < 2 then 1 else 2 ^ ((names.size-1).log2 + 1)
  let mut buckets : Array (Array (String × Nat)) := Array.replicate count #[]
  let mut longest := 0
  let mut largest := 0
  for (name,ordinal) in names do
    let chars := name.toUTF8
    let n := chars.size
    longest := max longest n
    largest := max largest ordinal
    let key := (n * 257 + chars[0]!.toNat * 131 + chars[n/2]!.toNat * 17 + chars[n-1]!.toNat) % count
    buckets := buckets.modify key (·.push (name,ordinal))
  let mut words := #[]
  let mut offsets := #["0"]
  let mut tags := #[]
  let mut boundaries := #["0"]
  for bucket in buckets do
    let sorted := bucket.qsort fun a b =>
      if a.1.utf8ByteSize == b.1.utf8ByteSize then a.1 < b.1 else a.1.utf8ByteSize < b.1.utf8ByteSize
    for (name,ordinal) in sorted do
      let chars := name.toUTF8
      let n := chars.size
      -- The next name starts at the next word boundary. The unrounded
      -- end records the exact length even when the final word overlaps.
      offsets := offsets.push (toString (8*words.size + n))
      for k in [:(n+7)/8] do
        let start := min (8*k) (n-8)
        let mut value : UInt64 := 0
        for pos in [start:min (start+8) n] do
          value := (value <<< 8) ||| chars[pos]!.toUInt64
        words := words.push (toString value)
      tags := tags.push (toString ordinal)
    boundaries := boundaries.push (toString tags.size)
  let mut rows := #[]
  let wordWidth := width (2^(8 * min 8 longest) - 1)
  for (suffix,values,ty) in [
      ("names",words,wordWidth), ("offsets",offsets,width (8*words.size)),
      ("tags",tags,width largest), ("buckets",boundaries,width names.size)] do
    rows := rows ++ #[s!"private table {group}_{suffix} {ty}",
      "  " ++ String.intercalate " " values.toList, "end"]
  return (rows,longest,count-1)

end Vive.Surface.Frame.CodeLookup
