-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Analysis.Reachable

namespace Vive.Core

/-- A structural permission either finishes here, follows a store's element,
    or collects obligations from the fields of a nominal specialization. -/
inductive ParamStep where
  | done (params : List String := [])
  | element (ty : Ty)
  | fields (members : List Field)

def ParamStep.children (step : Ty → Option ParamStep) (t : Ty) : Except String (List Ty) :=
  match step t with
  | none => .error ""
  | some (.done _) => .ok []
  | some (.element e) => .ok [e]
  | some (.fields fs) => .ok (fs.map Field.ty)

def ParamStep.parameters (step : Ty → Option ParamStep) (t : Ty) : List String :=
  match step t with | some (.done ps) => ps | _ => []

/-- Visit each reachable nominal specialization once, in field order.
    A recursive edge contributes no additional leaf or requirement. -/
@[macro_inline] def Ty.collectParams (step : Ty → Option ParamStep) (t : Ty) : Option (List String) :=
  match step t with
  | none => none
  | some (.done ps) => some ps
  | _ => (Analysis.Reachable.reachableFromRoots [t] (ParamStep.children step)).toOption.map
      fun nodes => (nodes.flatMap (ParamStep.parameters step)).eraseDups

/-- Transferring a value gives one worker custody. Sharing gives several
    workers read access to the same reachable representation. -/
inductive ThreadAccess where
  | transfer | share
  deriving BEq

def ThreadAccess.step (access : ThreadAccess) (rs : List Record) : Ty → Option ParamStep
  | .boolean | .word | .octet | .integer _ | .fp _ => some (.done [])
  | .destinations t | .destination t => if access == .transfer then some (.element t) else none
  | .owner => if access == .transfer then some (.done []) else none
  | .var name => some (.done [name])
  | .array _ t | .cell t | .buf t | .slots t => some (.element t)
  | .named name args => do
    let r ← rs.find? (·.name == name)
    let explicit := match access with
      | .transfer => r.mobile
      | .share => r.derives.contains .share
    guard <| (explicit || (!r.isPrivate && !r.isResource)) &&
      !r.isHostOwned && !r.isHostView && r.vtable.isEmpty &&
      r.anchor.isNone && r.pairedFields.isNone && (access == .transfer || r.allocator.isNone)
    return .fields (r.fieldsAt args)
  | _ => none

@[macro_inline] def Ty.useParams (records : List Record) (use : ValueUse) (t : Ty) : Option (List String) :=
  if use == .share then t.collectParams (ThreadAccess.share.step records) else
  t.collectParams fun
    | .boolean | .word | .octet | .integer _ | .fp _ | .host _ => some (.done [])
    | .var n => some (.done [n])
    | .array _ e => some (.element e)
    | .named name args => do
      let r ← records.find? (·.name == name)
      guard (r.derives.contains use && !r.isResource && !r.isHostOwned &&
        r.anchor.isNone && r.pairedFields.isNone)
      return .fields (r.fieldsAt args)
    | _ => none

/-- Disposing a polymorphic value requires disposal of the parameters it
    contains. A declared resource has no implicit disposer. -/
def Ty.dropStep (rs : List Record) : Ty → Option ParamStep
    | .host _ | .boolean | .word | .octet | .integer _ | .fp _ | .owner | .span | .bytes | .mutbytes | .view .. | .ref _ | .slice _ => some (.done [])
    | .var n => some (.done [n])
    | .destination _ | .destinations _ => none
    | .array _ e | .cell e | .buf e | .slots e | .compact e => some (.element e)
    | .named name args => do
      let r ← rs.find? (·.name == name)
      if r.isResource then none else if r.isHostOwned then do
        discard r.hostBinding
        return .done []
      else return .fields (r.fieldsAt args)

def Ty.dropParams (rs : List Record) (ty : Ty) := ty.collectParams (Ty.dropStep rs)

def Ty.hostOwnedBinding (rs : List Record) : Ty → Option HostOwnedBinding
  | .named name [] => (rs.find? (·.name == name)).bind (·.hostBinding)
  | _ => none

/-- Store descriptors do not embed their element payload in the descriptor. -/
def Ty.embedsHostOwned (rs : List Record) (t : Ty) : Bool :=
  (t.collectParams fun
    | .array _ e => some (.element e)
    | .named name args =>
      match rs.find? (·.name == name) with
      | some r => if r.isHostOwned then none else some (.fields (r.fieldsAt args))
      | none => some (.done [])
    | _ => some (.done [])).isNone

def Slot.canForget (s : Slot) : Bool :=
  s.derivedForget.isSome || (s.ty.useParams [] .forget).isSome

def Slot.resolveUses (records : List Record) (s : Slot) : Slot :=
  {s with derivedForget := if s.ty matches .named .. | .array .. then s.ty.useParams records .forget else none}

end Vive.Core
