-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lookup
import Vive.Source.Instruction
import Vive.Core.IR.Slot
import Vive.Core.IR.MethodBindings
import Vive.Core.IR.NativeLeaf
import Vive.Core.IR.CCall
import Vive.Core.IR.Grants
import Vive.Core.IR.Interface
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
  totalFork : Bool := false
  tailCall : Bool := false
  /-- Preserve the input home of a key snapshot during worker rechecking. -/
  keySnapshot : Bool := false
  /-- Original file of an ordinary authored header. -/
  issuedIn : Option String := none
  deriving Repr, Inhabited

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
  capture : Option MapCapture := none
  reverseInput : Bool := false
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
  keyParams : List String := []
  orderParams : List String := []
  tabulate : Option TableSpec := none
  byteMap : Option MapSpec := none
  /-- Live words whose source bindings hold private copies. -/
  valueInputs : List String := []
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
  /-- The synchronous target of a noescape provider. Its first slot receives the context. -/
  callback : Option (String × List Ty) := none
  /-- Number of explicitly named arguments bound to the synchronous C context. -/
  callbackPrefix : Nat := 0
  /-- Its sole type parameter ranges over the two IEEE precisions. -/
  floatFamily : Bool := false
  /-- A source signature whose implementation is selected by concrete type arguments. -/
  isMethod : Bool := false
  /-- An interface fixes one associated-type tuple per nominal receiver. -/
  interfaceMember : Option IR.InterfaceMember := none
  policyDefault : Bool := false
  childWindows : List ChildWindow := []
  imports : List Vive.Std.Library := []
  capabilities : IR.CapabilityFrame := {}
  cold : Bool := false
  deriving Repr, Inhabited

def Proc.layoutSite (p : Proc) : LayoutSite := ⟨p.origin,p.issuedIn⟩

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

def floatFamilyDomain : List IEEE.Precision := [.binary32, .binary64]

/-- Source identifiers cannot contain the separator in a concrete private implementation name. -/
def Proc.floatInstanceName (d : Proc) (precision : IEEE.Precision) : String :=
  d.name ++ "@" ++ precision.spelling

def Proc.liveOnExit (d : Proc) (ok : Bool) (s : Slot) : Bool :=
  (if ok then d.yes else d.no).contains s.name

/-- Index the authored mask once when visiting every argument of an exit. -/
def Proc.exitNames (d : Proc) (ok : Bool) : Std.HashSet String :=
  .ofList (if ok then d.yes else d.no)

@[simp] theorem Proc.exitNames_contains (d : Proc) (ok : Bool) (slot : Slot) :
    (d.exitNames ok).contains slot.name = d.liveOnExit ok slot := by
  simp [exitNames, liveOnExit, Std.HashSet.contains_ofList]

/-- An initially vacant formal returned on success alone. -/
def Proc.isFreshSuccessResult (d : Proc) (s : Slot) : Bool :=
  !s.live && d.liveOnExit true s && !d.liveOnExit false s

/-- A host can bind only the exposed, unbranded slots of a public procedure. -/
def Proc.checkHostEntry (d : Proc) (exposed : List Slot) : Result Unit := do
  if d.isPrivate then throw s!"'{d.name}': a private procedure cannot be a host entry"
  if exposed.any (·.brand.isSome) then
    throw s!"'{d.name}': host arguments and results must be raw slots; wrap the frame in a public procedure"

/-- The checked exits select results from vacant formal slots in declaration order. -/
def Proc.hostEntryResults (d : Proc) (borrowOwner := false) (objects := false) (byteSlices := false) : Result (List (Slot × Nat)) := do
  d.checkHostEntry d.args
  if d.args.any (fun a => !a.live && a.ty.isHostBorrow) then throw "borrowed host values cannot escape as results"
  unless d.params.isEmpty && d.args.all (fun a => a.ty.intDomain?.isSome || a.ty == .boolean ||
      (objects && (a.ty.isWindow || (a.ty matches .array .. | .named .. | .fp _ | .ref _ | .slice _) ||
        (a.live && (a.ty matches .slots _ | .buf _)))) ||
      ((a.ty.isMemoryView || a.ty.isHostBorrow || (borrowOwner && a.ty == .owner) || (byteSlices && a.ty == .slice .bytes)) && a.live)) do
    throw "host entry requires concrete scalar results and scalar or borrowed inputs"
  return vacantParams d.args.zipIdx

/-- The C status ABI publishes results on success. -/
def Proc.hostSuccessResults (d : Proc) (objects := false) : Result (List (Slot × Nat)) := do
  let outputs ← d.hostEntryResults (objects := objects)
  for (output, _) in outputs do
    unless d.liveOnExit true output do throw s!"value entry result '{output.name}' must be live on success"
  return outputs

def Proc.hostEntryResult (d : Proc) : Result Nat := do
  let [(_, i)] ← d.hostSuccessResults | throw "value entry needs exactly one vacant word result"
  return i

def Proc.wordEntryResult (d : Proc) : Result Nat := do
  let result ← d.hostEntryResult
  unless d.args.all (·.ty == .word) do
    throw "value entry needs a non-generic procedure with only word arguments"
  return result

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
