-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Hex
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Tables

/-! Literal payloads for indexed code names and byte columns. -/
namespace Vive.Surface.Frame

/-- Pack each word's low bytes in little-endian order for a literal load. -/
def BytePool.words (values : Array Nat) (width : Nat) : String :=
  (values.foldl (fun out n => put width n.toUInt64 out) "\"").push '"'
where
  put : Nat → UInt64 → String → String
    | 0, _, out => out
    | i+1, n, out => put i (n >>> 8) (Core.ByteLiterals.appendHexByte (out ++ "\\x") n.toUInt8)

/-- Select the smallest native load that represents the final offset. -/
def BytePool.layoutFor (limit : Nat) : Core.ByteLayout :=
  if limit < 2^8 then .u8 else if limit < 2^16 then .u16le else if limit < 2^32 then .u32le else .u64le

/-- Uniformly spaced tags need no key table. Otherwise search the
    sorted words at the same stride as their spelling offsets. -/
inductive NameIndex where
  | range (first step : Nat)
  | sorted (keys : String)

def NameIndex.regular (rows : Array (String × Nat)) (first step : Nat) : Bool :=
  go rows.size
where
  go : Nat → Bool
    | 0 => true
    | i+1 => rows[i]!.2 == first + i * step && go i

def NameIndex.range? (rows : Array (String × Nat)) : Option NameIndex :=
  let first := rows[0]!.2
  let step := rows[1]?.elim 1 (fun item => item.2 - first)
  if regular rows first step then some (.range first step) else none

/-- A regular declaration already has its runtime order. Otherwise
    sort assigned values and check again for an arithmetic progression. -/
def NameIndex.arrange (members : Array (String × Nat)) : Array (String × Nat) × NameIndex :=
  if let some index := range? members then (members,index) else
  let rows := (members.toList.mergeSort fun a b => a.2 ≤ b.2).toArray
  match range? rows with
  | some index => (rows,index)
  | none => (rows,.sorted (BytePool.words (rows.map Prod.snd) Core.ByteLayout.u64le.bytes))

/-- A sparse key and its offset share a word-sized byte position. -/
def NameIndex.layout (index : NameIndex) (limit : Nat) : Core.ByteLayout :=
  match index with
  | .range .. => BytePool.layoutFor limit
  | .sorted .. => .u64le

/-- Adjacent offsets delimit a spelling, including the final row. -/
def CodeGroup.spellings (g : CodeGroup) : NameIndex × BytePool :=
  let (rows,index) := NameIndex.arrange g.members
  let (labels,offsets) := rows.foldl (fun (labels,offsets) (name,_) =>
    let labels := labels ++ name
    (labels,offsets.push labels.utf8ByteSize)) ("",#[0])
  let layout := index.layout offsets.back!
  let table := BytePool.words offsets layout.bytes
  (index,⟨rows.size,layout,table,"\"" ++ labels ++ "\""⟩)

end Vive.Surface.Frame
