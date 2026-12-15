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
  rows.size.all fun i h => rows[i].2 == first + i * step

def NameIndex.range? (rows : Array (String × Nat)) : Option (Nat × Nat) :=
  let first := rows[0]!.2
  let step := rows[1]?.elim 1 (fun item => item.2 - first)
  if regular rows first step then some (first,step) else none

def NameIndex.ascending (rows : Array (String × Nat)) : Bool :=
  (rows.size - 1).all fun i h => rows[i].2 ≤ rows[i+1].2

/-- Keep ascending declarations in source order. If sorting is needed,
    check the ordered tags for an arithmetic progression. -/
def NameIndex.arrange (members : Array (String × Nat)) : Array (String × Nat) × Option (Nat × Nat) :=
  if let some interval := range? members then (members,some interval) else
  if ascending members then (members,none) else
  let rows := (members.toList.mergeSort fun a b => a.2 ≤ b.2).toArray
  (rows,range? rows)

/-- Both endpoints and sparse keys use the narrowest shared stride.
    The last ordered key bounds every tag in the binary search. -/
def NameIndex.plan (rows : Array (String × Nat)) (interval : Option (Nat × Nat))
    (last : Nat) : NameIndex × Core.ByteLayout :=
  if let some (first,step) := interval then (.range first step,BytePool.layoutFor last) else
  let layout := BytePool.layoutFor (max last rows.back!.2)
  (.sorted (BytePool.words (rows.map Prod.snd) layout.bytes),layout)

/-- Adjacent offsets delimit a spelling, including the final row. -/
def NameIndex.pack (members : Array (String × Nat)) : NameIndex × BytePool :=
  let (rows,interval) := NameIndex.arrange members
  let (labels,offsets) := rows.foldl (fun buf row => BytePool.append String.utf8ByteSize buf row.1) ("",#[0])
  let (index,layout) := NameIndex.plan rows interval offsets.back!
  let table := BytePool.words offsets layout.bytes
  (index,⟨rows.size,layout,table,"\"" ++ labels ++ "\""⟩)

end Vive.Surface.Frame
