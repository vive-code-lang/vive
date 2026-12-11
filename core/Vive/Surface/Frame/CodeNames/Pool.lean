-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.BytePool

/-! Indexed code names in tag order. -/
namespace Vive.Surface.Frame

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

/-- Contiguous tags use direct word loads for their offsets. Sparse keys
    share the same stride as their offsets. Only strided ranges pack offsets. -/
def NameIndex.layout (index : NameIndex) (limit : Nat) : Core.ByteLayout :=
  match index with
  | .range _ step => if step = 1 then .u64le else BytePool.layoutFor limit
  | .sorted .. => .u64le

/-- Adjacent offsets delimit a spelling, including the final row. -/
def NameIndex.pack (members : Array (String × Nat)) : NameIndex × BytePool :=
  let (rows,index) := NameIndex.arrange members
  let (labels,offsets) := rows.foldl (fun buf row => BytePool.append String.utf8ByteSize buf row.1) ("",#[0])
  let layout := index.layout offsets.back!
  let table := BytePool.words offsets layout.bytes
  (index,⟨rows.size,layout,table,"\"" ++ labels ++ "\""⟩)

end Vive.Surface.Frame
