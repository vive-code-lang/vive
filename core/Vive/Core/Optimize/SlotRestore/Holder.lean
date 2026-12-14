-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model
import Vive.Core.IR.Arg

namespace Vive.Core.SlotRestore

/-- Logical location of a store. Packing follows it into an enclosing
    product and unpacking takes it out again. -/
structure Holder where
  slot : Nat
  fields : List Nat := []
  deriving DecidableEq

/-- The original element and its first-level projections all start in
    the take's output. Position zero represents the whole slot. -/
def Holder.part (slot : Nat) : Nat → Holder
  | 0 => ⟨slot,[]⟩
  | j+1 => ⟨slot,[j]⟩

def Holder.relocated? (h : Holder) : Op → Option Holder
  | .pack dst fields => do
    let j ← fields.findIdx? (· == h.slot)
    return ⟨dst,j :: h.fields⟩
  | .unpack src fields => do
    guard (src == h.slot)
    let j :: rest := h.fields | none
    let dst ← fields[j]?
    guard (!(fields.drop (j+1)).contains dst)
    return ⟨dst,rest⟩
  | _ => none

def Holder.after? (h : Holder) (op : Op) (ok : Bool) :=
  if CallFrame.keeps {} h.slot ok op then some h else if ok then h.relocated? op else none

/-- Returning a buffer loan leaves the descriptor in its original
    place. Edits went straight to its separately allocated elements. -/
def Holder.payload? (h : Holder) (op : Op) (ok : Bool) :=
  match op with
  | .restore src _ (.buffer _) _ _ => if h == Holder.mk src [] then some h else h.after? op ok
  | _ => h.after? op ok

def stableIndex (idx : Arg) (op : Op) (ok : Bool) : Bool :=
  idx.onRegister fun i => CallFrame.keeps {} i ok op

/-- An indexed fact needs the original key even if the table changes place. -/
@[inline] def Holder.indexedAfter? (table : Holder) (idx : Arg) (op : Op) (ok : Bool) : Option Holder :=
  if stableIndex idx op ok then table.after? op ok else none

/-- Writes that simply invalidate a key or a location. Transfers into
    products and buffer loan returns must follow the individual holder. -/
@[inline] def overwrites? (op : Op) (ok : Bool) : Option (List Nat) :=
  match op with
  | .pack .. | .unpack .. | .restore _ _ (.buffer _) _ _ => none
  | _ => inline (ScalarInputs.written ok op)

end Vive.Core.SlotRestore
