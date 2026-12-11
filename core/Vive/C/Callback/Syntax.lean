-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Normalized syntax for one generated C callback trampoline and its enclosing provider adapter. The receiver is a stack-borrowed context, the final result is a staged word. Intermediate operands identify the parameters actually read, including each half of a view. -/
namespace Vive.C.Callback

inductive Status where
  | failure
  | success
  | fault
  deriving DecidableEq, Repr

def Status.ofBool (ok : Bool) := if ok then Status.success else .failure
def Status.code : Status → Int
  | .failure => 0
  | .success => 1
  | .fault => -1

structure FormalType where
  base : String
  immutable : Bool := false
  pointer : Bool := false
  deriving Repr, DecidableEq

def contextType : FormalType := ⟨"void",false,true⟩
def stageType : FormalType := ⟨"uint64_t",false,true⟩
def sizeType : FormalType := ⟨"size_t",false,false⟩

structure Formal where
  ty : FormalType
  name : String
  deriving Repr, DecidableEq

structure Signature where
  name : String
  exceptional : Bool
  receiver : Formal
  params : List Formal
  output : String
  deriving Repr, DecidableEq

/-- Bind a raw host argument, or construct a descriptor from a pointer
    and an extent. Indices exclude both the receiver and the result. -/
inductive Capture where
  | argument (index : Nat)
  | descriptor (typeName : String) (data count : Nat)
  deriving Repr, DecidableEq

structure Use where
  source : Capture
  address : Bool
  deriving Repr, DecidableEq

inductive Projection where
  | value (index : Nat)
  | data (index : Nat)
  | count (index : Nat)
  deriving Repr, DecidableEq

structure Publish where
  success : Bool
  failure : Bool
  deriving Repr, DecidableEq

def Publish.when (p : Publish) (ok : Bool) := if ok then p.success else p.failure
def Publish.result : Publish := ⟨true,false⟩

structure Trampoline where
  name : String
  context : List Formal
  flag : Bool
  guardFault : Bool
  raw : List FormalType
  target : String
  inputs : List Use
  catchFault : Bool
  publish : Publish
  deriving Repr, DecidableEq

structure Adapter where
  callback : Trampoline
  worker : Signature
  symbol : String
  inputs : List Projection
  raiseFault : Bool
  publish : Publish
  deriving Repr, DecidableEq

structure Prototype where
  callback : List FormalType
  inputs : List FormalType
  deriving Repr, DecidableEq

/-- Type, shape and address mode at the two sides of a slot.
    Both a raw pointer and the immediately following size argument
    belong to the same view. -/
structure Input where
  native : FormalType
  exposed : FormalType
  view : Bool
  deriving Repr, DecidableEq

def Input.params (s : Input) := if s.view then [s.exposed,sizeType] else [s.exposed]
def Input.send (s : Input) (i : Nat) := if s.view then [Projection.data i,.count i] else [.value i]
def Input.take (s : Input) (i : Nat) : Use :=
  ⟨if s.view then .descriptor s.native.base i (i+1) else .argument i,s.native.pointer⟩

def sends : List Input → Nat → List Projection
  | [],_ => []
  | s::rest,i => s.send i ++ sends rest (i+1)

def takes : List Input → Nat → List Use
  | [],_ => []
  | s::rest,i => s.take i :: takes rest (i+s.params.length)

structure Profile where
  worker : String
  context : List FormalType
  inputs : List Input
  deriving Repr, DecidableEq

def Profile.raw (p : Profile) := p.inputs.flatMap Input.params

def Profile.fits (p : Profile) (s : Signature) :=
  s.name = p.worker ∧ s.receiver.ty :: s.params.map Formal.ty = p.context ++ p.inputs.map Input.native

instance : Decidable (Profile.fits p s) := by unfold Profile.fits; infer_instance

end Vive.C.Callback
