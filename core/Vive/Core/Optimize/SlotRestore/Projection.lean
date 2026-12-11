-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Core.Optimize.SlotRestore.Holder

namespace Vive.Core.SlotRestore

namespace Fields
abbrev Positions := Std.HashMap Nat Nat

/-- An unpack leaves only the last write to each output visible. -/
def last (fields : List Nat) : Positions :=
  Analysis.Indexed.foldl fields (.emptyWithCapacity fields.length) fun m i slot => m.insert slot i

def packed (dst : Nat) (ok : Bool) (m : Positions) (h : Holder) : Option Holder :=
  match m[h.slot]? with
  | none => if h.slot == dst then none else some h
  | some j => if ok then some ⟨dst,j :: h.fields⟩ else none

def unpacked (src : Nat) (ok : Bool) (m : Positions) (fields : Array Nat)
    (h : Holder) : Option Holder :=
  if src == h.slot then do
    guard ok
    let j :: rest := h.fields | none
    let dst ← fields[j]?
    guard (m[dst]? == some j)
    return ⟨dst,rest⟩
  else if m.contains h.slot then none else some h

/-- Batch writes to a product. With many arguments and many fields, index
    the written slots once instead of scanning the list for every origin. -/
def invalidate (origins : Array (Option Holder)) (slots : List Nat) :=
  Analysis.withMembers (min origins.size slots.length) slots fun changed =>
    origins.map fun place => place.filter fun h => !changed h.slot

-- Share this loop across instructions without a write summary or a product index.
def ordinary (op : Op) (ok : Bool) (origins : Array (Option Holder)) :=
  origins.map fun place => place.bind (·.payload? op ok)

end Fields

/-- For a product, share the lookup over all fields. A pack follows
    the first use of each input, an unpack follows the last output. -/
def project (op : Op) (ok : Bool) (origins : Array (Option Holder)) :=
  let run (step : Holder → Option Holder) := origins.map fun h => h.bind step
  match op with
  | .pack dst fields =>
    if origins.size == 1 then Fields.ordinary op ok origins
    else run (Fields.packed dst ok (Analysis.Indexed.firstPositions fields id))
  | .unpack src fields =>
    if origins.size == 1 then Fields.ordinary op ok origins
    else run (Fields.unpacked src ok (Fields.last fields) fields.toArray)
  | .returnOctets .. => Fields.ordinary op ok origins
  | _ =>
    match Range.writtenSlots ok op with
    | some [] => origins
    | some writes => Fields.invalidate origins writes
    | none => Fields.ordinary op ok origins

end Vive.Core.SlotRestore
