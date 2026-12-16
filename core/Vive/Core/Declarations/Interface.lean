-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Formal
import Vive.Core.IR.ByteFields
import Vive.Core.IR.Interface
import Vive.Core.IR.OwnerRead
import Vive.Core.IR.Record
import Vive.Core.Requirements.Uses

/-! Public declaration data shared by the checked Core projection and its native clients. -/
namespace Vive.Core.Declarations

/-- Conditions inherited by a selected method from an authored input. -/
inductive InputDuty where
  | sharedBank (input position : Nat)
  | readOnly (input position : Nat)
  | ownerRead (input : Option Nat) (position : Nat)
  | retained (input position : Nat)

/-- `none` requests the whole method. A position requests a read.
    Only a request outside the executable graph has positional paths. -/
structure ApplicationReview where
  paths? : Option Nat → Option (List (List ReadTrigger)) := fun _ => none

structure InputUse where
  bankWrites : List Nat := []
  scalarWrites : List Nat := []
  ownerWrites : List Nat := []
  ownerReads : List OwnerRead := []
  forwarded : Std.HashMap ProcInstance (List InputDuty) := {}
  descriptorWrites : List Nat := []

structure ReceiverBinding where
  receiver : Ty
  keyParams : List String
  orderParams : List String
  deriving Repr

structure Procedure where
  name : String
  params : List String
  keyParams : List String
  orderParams : List String
  formals : List Formal
  floatParams : List String := []
  /-- An abstract method lists its concrete type tuples without exposing private bodies. -/
  methodBindings? : Option (List (List Ty)) := none
  interfaceMember? : Option IR.InterfaceMember := none
  methodFamilies? : Option (List (List Ty)) := none
  methodReceiverBindings? : Option (List ReceiverBinding) := none
  requirements : List Requirements.Use := []
  defaultOverrides : List (List Ty) := []
  explainRequirements : Bool := false
  deadlockFree : Bool := false
  spawn : Bool := false
  deriving Repr

structure ReadableField where
  name : String
  ty : Ty
  deriving Repr

structure Nominal where
  name : String
  params : List String
  resource : Bool
  hostOwned : Bool
  /-- Source anchor as written, in this nominal's type parameters. -/
  anchor : Option Ty
  /-- The exact type required of the named view slot. -/
  anchorView? : Option Ty
  /-- Visible only inside the module that can pack or unpack the nested position. -/
  anchorField? : Option String := none
  pairedRoots? : Option (Ty × Ty) := none
  pairedFields? : Option (String × String) := none
  /-- Caller can use pack/unpack. Publicly readable fields alone do not grant this. -/
  constructible : Bool
  fields : List ReadableField
  alternatives : List (String × List Ty) := []
  uses : List String := []
  /-- Borrowed host-view declaration; distinct from opaque host ownership. -/
  hostView : Bool := false
  openMethods : List String := []
  reprC : Bool := false
  alignment : Option Nat := none
  allocator : Option StorageAllocator := none
  disposer : Option String := none
  deriving Repr

structure Interface where
  procedures : List Procedure
  nominals : List Nominal
  byteLayouts : List ByteFields := []
  deriving Repr

end Vive.Core.Declarations
