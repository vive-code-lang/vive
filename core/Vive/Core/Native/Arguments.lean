-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess
import Vive.Core.IR.Operands
import Vive.Core.IR.Program

/-! Decide what crosses a worker boundary. Package planning and C emission
    use the same argument modes for retained values and borrowed places. -/
namespace Vive.Core.Native

/-- Argument positions supplied by each bound frame, keyed by worker symbol. -/
abbrev BoundWorker.Positions := List Nat
abbrev BoundWorker.Frames := Std.HashMap String BoundWorker.Positions

def rawValue (retained : Bool) (s : Slot) :=
  retained && (s.ty.isScalar || (s.ty matches .ref _))

/-- A descriptor issued for a call needs an address only for that call.
    User-opened windows may be reused. A fork needs stable storage through
    the join, beyond the expression that initializes the child frame. -/
def callViews (q : CheckedProc) : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => Id.run do
  let mut views := {}
  for ins in q.code do
    match ins with
    | .step (.host (.shareBytes i _)) .. | .step (.lendOctets i _) .. | .step (.object (.lend i ..)) .. =>
      views := views.insert i
    | .step .joinStart .. => return {}
    | _ => pure ()
  return views

/-- Only an address can replace the caller's whole slot. The other
    forms give the worker a value or a temporary descriptor. -/
inductive Passing where
  | address | value | scalarCopy
  | readOnly (value : Bool)
  | window (range : CallWindow) (value guard : Bool)
  deriving Inhabited

structure Argument where
  slot : Nat
  ty : Ty
  passing : Passing
  deriving Inhabited

def Argument.writes (a : Argument) : Bool := a.passing matches .address

@[inline] def wholeArgument (views : Thunk (Std.HashSet Nat)) (value : Bool) (repeated : Nat → Bool)
    (i : Nat) (formal : Slot) (actual : Ty) : Argument :=
  let localView := !value && formal.live && formal.ty.isWindow && !formal.ty.isExclusiveView &&
    views.get.contains i
  -- Repeated read-only scalars need distinct objects at a restrict boundary.
  let mode := if actual.reborrowsAs formal.ty || localView then .readOnly value
    else if value then .value else if formal.ty.isScalar && repeated i then .scalarCopy else Passing.address
  ⟨i,formal.ty,mode⟩

def arguments (typeAt : Nat → Result Ty) (views : Thunk (Std.HashSet Nat)) (values : List Nat)
    (formals : List Slot) (args : List Nat) (windows : List CallWindow) : Result (List Argument) :=
  let repeated := repeatedSlots args
  (args.zip formals).zipIdx.mapM fun ((i,formal),pos) => do
    let value := values.contains pos
    if let some w := windows.find? (·.position == pos) then
      return ⟨i,formal.ty,.window w value (w.needsBounds args windows)⟩
    return wholeArgument views value repeated i formal (← typeAt i)

end Vive.Core.Native
