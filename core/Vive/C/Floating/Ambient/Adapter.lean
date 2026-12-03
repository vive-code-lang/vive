-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Function
import Vive.C.Floating.Model
import Vive.C.Floating.Ambient.Guard
import Vive.IEEE.Ambient.Instruction

/-!
# A scalar C adapter running in the calling environment

A C worker transports each scalar in an unsigned integer of its
physical width. Check the parsed guard in unsigned arithmetic before
converting the incoming operand. After that check an integer cast
takes the actual narrowed or sign-extended operand. An out-of-range
floating-to-integer cast has no defined execution. A result reaches
the caller through its output pointer on success.
-/

namespace Vive.C.Floating.Ambient

open IEEE IEEE.Ambient

def storage : Port → Scalar.CType
  | .word => .u64
  | .fp p => carrier p

inductive Test where
  | absent
  | shifted
  | unsigned
  | cut (bounds : Interval)
  deriving DecidableEq, Repr

def Test.rejects (v : UInt64) : Test → Bool
  | .absent => false
  | .shifted => narrowRejects .i32 v
  | .unsigned => narrowRejects .u32 v
  | .cut g => g.rejects v.toNat

def Test.required : Instruction → Test
  | .fromInt _ .i32 => .shifted
  | .fromInt _ .u32 => .unsigned
  | .truncate p k => .cut (interval p k)
  | _ => .absent

def unchecked : Checks where
  fromInt p k x := some (.invoke (.fromInt p k (castInteger k x)))
  truncate p k x := (truncate? p k x).map (fun z => .invoke (.truncate p k x z))

structure Adapter where
  name : String
  params : List Scalar.Variable
  test : Test
  operation : Instruction
  deriving Repr

def Adapter.signature (a : Adapter) :=
  let op := a.operation
  a.params.map Scalar.Variable.ty = (op.inputs ++ [op.output]).map storage ∧
    (a.params.map Scalar.Variable.name).Nodup ∧ (a.params.getLast?).any Scalar.Variable.pointer = true

instance : Decidable (Adapter.signature a) := by unfold Adapter.signature; infer_instance

def Adapter.prepare (a : Adapter) (xs : List UInt64) : Option Action :=
  if a.test.rejects (xs.headD 0) then some .refuse else a.operation.prepareWith unchecked xs

def Adapter.Exec (a : Adapter) (env : Environment σ) (xs : List UInt64)
    (before : σ) (out : Option UInt64) (after : σ) :=
  Supplied a.operation.inputs xs ∧ ∃ action, a.prepare xs = some action ∧ Execute env before action out after

end Vive.C.Floating.Ambient
