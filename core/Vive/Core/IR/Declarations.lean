-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lookup
import Vive.Source.Instruction
import Vive.Core.IR.Slot
import Vive.Core.IR.MethodBindings
import Vive.Core.IR.NativeLeaf
import Vive.Core.IR.CCall
import Vive.Core.IR.Grants
import Vive.Core.IR.Interface
import Vive.Core.IR.TypeBound
import Vive.Std.Manifest

/-! Source declarations before instruction resolution. -/
namespace Vive.Core

structure Line where
  location : String
  content : Vive.Source.Instruction
  /-- Type arguments of calls and layout queries, resolved in lexical scope
      before a nominal record and a parameter can share a spelling. -/
  resolvedCall : Option (List Ty) := none
  literalTable : Option WordTable := none
  grantCut : Option IR.GrantCut := none
  isolatedCall : Bool := false
  effectLimit : Option (List Effects.Permit) := none
  /-- A selected implementation can be weaker than the requested callable. -/
  requiresSpawn : Bool := false
  totalFork : Bool := false
  tailCall : Bool := false
  /-- Preserve the input home of a key snapshot during worker rechecking. -/
  keySnapshot : Bool := false
  /-- Declaration owner, or the issuers of private workers in target
      order. Ordinary calls have no grant. -/
  issuers : Array (Option String) := #[]
  /-- Ordered registrations. Open fields of one owner share a release scope. -/
  priorities : List (List Nat) := []
  deriving Repr, Inhabited

def Line.issuedIn (ln : Line) := ln.issuers[0]?.join

/-- Expanding a multi-target row must retain only the selected grant. -/
def Line.forTarget (ln : Line) (i : Nat) := {ln with issuers := ln.issuers[i]?.toArray}

def Line.words (ln : Line) := ln.content.words

/-- Native code may cache the ordinary result for inputs `0 .. count - 1`.
    Preserve the author’s name and location through private specialization. -/
structure TableSpec where
  count : Nat
  width : Option WordWidth
  sourceName : String := ""
  location : String := ""
  deriving Repr, Inhabited

def TableSpec.maxCount : Nat := 65536

def TableSpec.checkCount (n : Nat) : Result Unit :=
  unless n > 0 && n ≤ maxCount do throw s!"table count must be between 1 and {maxCount}"

inductive MapCapture where
  | word | bytes
  deriving BEq, Repr, Inhabited

def MapCapture.ty : MapCapture → Ty
  | .word => .word
  | .bytes => .bytes

structure MapSpec where
  input : ByteLayout
  /-- Without a separate output view, update each input element in place. -/
  separateOutput : Option ByteLayout
  mapper : String
  /-- A template can select a private mapper from its defining file. -/
  issuer? : Option String := none
  capture : Option MapCapture := none
  reverseInput : Bool := false
  /-- Preserve the source permission when rechecking the generated loop. -/
  spawn? : Option Bool := none
  deriving Repr, Inhabited

def MapSpec.output (s : MapSpec) := s.separateOutput.getD s.input
def MapSpec.inPlace (s : MapSpec) := s.separateOutput.isNone

/-- Private bounds slots for a child of the backing in slot zero. Only
    exclusive-slice lowering installs these on a bounded worker. -/
structure ChildWindow where
  first : Nat
  count : Nat
  deriving Repr, Inhabited

structure Proc where
  peer? : Option String := none
  name : String
  /-- Source identity survives lexical binding, instance selection and package renaming. -/
  sourceName : String := name
  sourceSlots : List (String × String) := []
  params : List String
  args : List Slot
  locals : List Slot
  yes : List String
  no : List String
  labels : List (String × Nat)
  body : Array Line
  location : String
  origin : String := ""
  /-- Public package identity when the implementation can move between source files. -/
  linkageOrigin : Option String := none
  /-- Resolved file that wrote this declaration, kept across body relabeling. -/
  issuedIn : Option String := none
  isPrivate : Bool := false
  bounds : List (TypeBound × String) := []
  tabulate : Option TableSpec := none
  byteMap : Option MapSpec := none
  /-- Live words whose source bindings hold private copies. -/
  valueInputs : List String := []
  /-- A logical exit can return a taken input in its original slot.
      Physical frames have no source-level takes. -/
  takenInputs? : Option (List String) := none
  /-- Logical ordinary-input positions to validate after concrete scalar resolution.
      These requests never certify readonly effects or alter the calling convention. -/
  requiredReadOnly : List Nat := []
  /-- Fresh scalar formals built in private locals and committed on success. -/
  stagedResults : List String := []
  nativeLeaf : Option NativeLeaf := none
  /-- First private owner lent for editing by an indirect method, counting the receiver. -/
  firstOwnerEdit? : Option Nat := none
  foreignMode : ForeignMode := .localCall
  cCall? : Option Foreign.CCall := none
  providerEffect : Option Effects.Provider := none
  deadlockFree : Bool := false
  /-- Public bounds survive private linkage. Only unannotated private bodies infer authority. -/
  spawn? : Option Bool := none
  /-- The synchronous target of a noescape provider. Its first slot receives the context. -/
  callback : Option (String × List Ty) := none
  /-- Defining file of a private callback selected by a template. -/
  callbackIssuer? : Option String := none
  /-- Number of explicitly named arguments bound to the synchronous C context. -/
  callbackPrefix : Nat := 0
  /-- A source signature whose implementation is selected by concrete type arguments. -/
  isMethod : Bool := false
  /-- An interface fixes one associated-type tuple per nominal receiver. -/
  interfaceMember : Option IR.InterfaceMember := none
  policyDefault : Bool := false
  childWindows : List ChildWindow := []
  imports : List Vive.Std.Library := []
  capabilities : IR.CapabilityFrame := {}
  cold : Bool := false
  /-- Before admission, projected priority names follow the declared
      positions. Field placement binds them to their actual slots. -/
  priorityFields? : Option (Nat × Array String) := none
  deriving Repr, Inhabited

def Proc.layoutSite (p : Proc) : LayoutSite := ⟨p.origin,p.issuedIn⟩

def Proc.boundNames (p : Proc) := p.bounds.map Prod.snd

def Proc.grants (p : Proc) (site : LayoutSite) :=
  p.isPrivate && p.layoutSite.grants p.peer? site

def Proc.foreignSymbol (p : Proc) : Option String :=
  match p.nativeLeaf with
  | some (.external name) | some (.indirect name) => some name
  | _ => none

def Proc.isRegion (p : Proc) : Bool := p.nativeLeaf matches some (.region ..)

def Proc.needsHost (p : Proc) : Bool := p.nativeLeaf matches some (.external _) | some (.indirect _) | some (.ambient _) | some (.region ..)

def Proc.callbackLoans (d : Proc) := d.callbackPrefix != 0

def Proc.callbackWidth (d : Proc) := max 1 d.callbackPrefix

def Proc.acceptsReceiver (d : Proc) (ty : Ty) :=
  (ty matches .var _ | .named .. | .ref _) || (d.callbackLoans && ty.isLoanDescriptor)

def Proc.threadSafeForeign (p : Proc) : Bool := p.foreignMode matches .threadSafe | .noescape true _ | .defaultFP true | .savedFP true | .transport

def Proc.slots (p : Proc) := p.args ++ p.locals

/-- A frame with no local slots can share the original formal list. -/
private def Proc.joinSlots (p : Proc) :=
  match p.locals with | [] => p.args | rest => p.args ++ rest

@[csimp] private theorem Proc.joinSlots_eq : Proc.slots = Proc.joinSlots := by
  funext p
  unfold slots joinSlots
  cases p.locals <;> simp

/-- Width of the frame without allocating a combined slot list. -/
@[inline] def Proc.slotCount (p : Proc) := p.args.length + p.locals.length

theorem Proc.slots_length (p : Proc) : p.slots.length = p.slotCount := List.length_append

/-- Share the slot array across a pass without building it for a worker
    that has no applicable instructions. Inlining reconstructs the array
    at each lookup in the native compiler. -/
@[noinline] def Proc.indexedSlots (p : Proc) : Thunk (Array Slot) :=
  Thunk.mk fun _ => p.slots.toArray

/-- Rebase logical obligations when generated wrappers replace argument prefixes.
    Only an erased exclusive-view root may disappear: its fixed non-scalar
    constructor cannot become a scalar under substitution. Other missing binders
    and invalid old positions stay invalid instead of silently losing a request. -/
def Proc.requiredReadOnlyFor (p : Proc) (args : List Slot) : List Nat :=
  p.requiredReadOnly.filterMap fun i => match p.args[i]? with
    | none => some args.length
    | some old => match args.findIdx? (·.name == old.name) with
      | some j => some j
      | none => match old.ty with
        | .named "mutslice" [_] => none
        | _ => some args.length

def Proc.liveOnExit (d : Proc) (ok : Bool) (s : Slot) : Bool :=
  (if ok then d.yes else d.no).contains s.name

/-- An initially vacant formal returned on success alone. -/
def Proc.isFreshSuccessResult (d : Proc) (s : Slot) : Bool :=
  !s.live && d.liveOnExit true s && !d.liveOnExit false s

/-- An exclusive source frame is called through one of its checked entry
    shapes. Only split lowering can resolve these private worker aliases. -/
structure SliceInterface where
  source : Proc
  entries : List (String × String)
  deriving Inhabited

structure Program where
  records : List Record := []
  procs : List Proc := []
  bindings : List MethodBinding := []
  deriving Repr, Inhabited

end Vive.Core
