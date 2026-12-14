-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.AmbientOp
import Vive.Core.IR.Assembly
import Vive.Core.IR.ResourceEffect

namespace Vive.Core

/-- A descriptor transport is parametric in its buffer element. The trusted provider moves
    whole descriptors without observing or disposing their elements and may cross threads. -/
inductive ForeignMode where
  | localCall | threadSafe | transport
  /-- A noescape driver that establishes default FP controls for each callback. -/
  | defaultFP (threadSafe : Bool)
  /-- A driver restores incoming controls without supplying defaults. -/
  | savedFP (threadSafe : Bool)
  | noescape (threadSafe : Bool := false) (providerControls : Bool := false)
  deriving Repr, Inhabited, DecidableEq

/-- The scoped callback executes with controls selected by its provider. -/
def ForeignMode.lendsControls (mode : ForeignMode) : Bool :=
  mode matches .noescape _ true

def ForeignMode.establishesDefault (mode : ForeignMode) : Bool :=
  mode matches .defaultFP _

def ForeignMode.scopesControls (mode : ForeignMode) : Bool :=
  mode matches .defaultFP _ | .savedFP _

def ForeignMode.borrowsBytes : ForeignMode → Bool
  | .noescape .. | .defaultFP _ | .savedFP _ => true
  | _ => false

/-- A caller can preserve this input when the listed type arguments
    contain no destination arena in storage. -/
structure OwnerRead where
  position : Nat
  withoutDestinations : List Nat
  deriving Repr, Inhabited

/-- Internal native call to an independently admitted concrete worker. The
    package linker issues these only after specialization and grant checking. -/
structure LinkedWorker where
  symbol : String
  retained : List Nat
  readOnly : List Nat
  ownerReads : List OwnerRead
  /-- A mandatory read can already see an arena in fixed storage (none). -/
  withoutDestinations : List (Option Nat)
  mayFault : Bool
  banks : Bool
  /-- Byte formals whose auxiliary bank can change, independently of writes to the bytes. -/
  byteBankWrites : List Nat
  fp : Bool
  /-- A reachable native call may change the caller's floating-point controls. -/
  clobbersFP : Bool
  parallel : Bool
  workerSafe : Bool
  isolated : Bool
  resourceFlow : Option Effects.Flow
  grants : List String
  deriving Repr, Inhabited

/-- A package call carries the producer's checked outcome even when its body
    is supplied by an object file. -/
structure LinkedCall extends LinkedWorker where
  withoutRefusal : Bool
  deriving Repr, Inhabited

/-- Ordinary field loans and the five intrinsic operations use the same
    two-word region declaration. Decode it once, before checking the frame. -/
inductive RegionOp where
  | lend (address extent : String)
  | initialize | construct | location | layout | edit
  deriving Repr, Inhabited

def RegionOp.ofFields : String → String → RegionOp
  | "initialize", "-" => .initialize
  | "construct", "-" => .construct
  | "location", "-" => .location
  | "layout", "-" => .layout
  | "edit", "-" => .edit
  | address, extent => .lend address extent

def RegionOp.fields : RegionOp → String × String
  | .lend address extent => (address, extent)
  | .initialize => ("initialize", "-")
  | .construct => ("construct", "-")
  | .location => ("location", "-")
  | .layout => ("layout", "-")
  | .edit => ("edit", "-")

@[simp] theorem RegionOp.fields_ofFields (address extent : String) :
    (ofFields address extent).fields = (address, extent) := by
  unfold ofFields
  split <;> simp_all [fields]

inductive NativeLeaf where
  | linked (worker : LinkedCall)
  | external (symbol : String)
  | indirect (member : String)
  | assembly (variants : List Assembly.Variant)
  | ambient (op : AmbientOp)
  | region : RegionOp → NativeLeaf
  deriving Repr, Inhabited

def NativeLeaf.clobbersFP : NativeLeaf → Bool
  | .linked w => w.clobbersFP
  | .external _ | .indirect _ | .assembly _ => true
  | .ambient _ | .region .. => false

end Vive.Core
