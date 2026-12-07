-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.ResultTables
open IR (WordWidth)

def minimumArms := 6

def width (x : UInt64) : WordWidth :=
  if x ≤ 0xff then .u8 else if x ≤ 0xffff then .u16 else if x ≤ 0xffffffff then .u32 else .u64

structure Shape where
  widths : List Nat
  storage : WordWidth
  total : Bool

private def fit? (bounds : List Nat) (total : Bool) : Option Shape := do
  let widths : List Nat := bounds.map (·.log2 + 1)
  guard (widths.sum <= 64)
  let top := (bounds.zip widths).foldr (fun (x,bits) hi => (hi <<< bits) ||| x) 0
  return ⟨widths,width (UInt64.ofNat top),total⟩

/-- Price the lookup and its data against one word per comparison,
    reserving one word for the lookup itself. Also accept compact
    intervals with up to four rows per key, regardless of word width. -/
def shape? (keys span : Nat) (rows : Array (List Nat)) (otherwise? : Option (List Nat)) :
    Option Shape := do
  guard (keys >= minimumArms && span <= 8*keys)
  let first ← rows[0]?
  guard (rows.any (· != first))
  let bounds := rows.foldl (List.zipWith max) first
  let plain ← fit? bounds false
  let budget := max (4 * keys * plain.storage.bits) (64 * (keys - 1))
  guard (span * plain.storage.bits <= budget)
  if keys < span then
    if let some wild := otherwise? then
      if let some shape := fit? (bounds.zipWith max wild) true then
        if (span+1)*shape.storage.bits <= budget then return shape
  return plain

end Vive.Core.ResultTables
