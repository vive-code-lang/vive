-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.IR.RecordIndex

/-! A host may carry a closed product while its stores keep their payload
    layouts private. Duplicable values and owners have different lifetimes. -/
namespace Vive.Core.Foreign

def headerStep (records : List Record) (stores : Bool) (snapshot := false)
    (index := RecordIndex.direct records) : Ty → Option ParamStep
  | .buf _ | .slots _ => if stores then some (.done []) else none
  | .array _ elem => some (.element elem)
  | .named name args => do
    let r ← index.val name
    guard ((!snapshot || (r.derives.contains .duplicate && r.derives.contains .forget)) &&
      !r.isResource && !r.isHostOwned && !r.isHostView && !r.isScoped &&
      r.vtable.isEmpty && r.allocator.isNone)
    return .fields (r.fieldsAt args)
  | t => if t.isScalar then some (.done []) else none

/-- A header can handle a product, array or variant locally if each
    member has a local layout. Store descriptors need a linked disposer. -/
def headerValue (records : List Record) (t : Ty) (stores := false) : Bool :=
  (t.collectParams (headerStep records stores)).isSome

/-- Decoding a returned variant uses case matching. Constructing an input
    also needs permission to introduce its cases. -/
def snapshotRecords (records : List Record) (input : Bool) :=
  records.filter fun r => r.canOpenFrom none || (!input && r.openCases)

def admitsSnapshot (records : List Record) (t : Ty) (index := RecordIndex.direct records) : Bool :=
  (t.collectParams (headerStep records false true index)).isSome

/-- Return the roots that need owners, in declaration order. Only a
    successful snapshot walk contributes to the shared set. -/
def ownerRoots (rs : List Record) (roots : List Ty) : List Ty :=
  (roots.foldr visit ({}, [])).2
where
  visit (t : Ty) (prior : Std.HashSet Ty × List Ty) :=
    let next := ParamStep.children (headerStep rs false (snapshot := true))
    match Analysis.Reachable.extendFromRoots [t] next prior.1 with
    | .ok more => (more, prior.2)
    | .error _ => (prior.1, t :: prior.2)

def admitsOwner (records : List Record) (t : Ty) (index := RecordIndex.direct records) : Bool :=
  (t.collectParams (headerStep records true false index)).isSome &&
    t.collectParams (ThreadAccess.transfer.stepWith index.val) == some [] &&
    t.collectParams (Ty.dropStepWith index.val) == some []

/-- Host ownership rules in diagnostic order. -/
def ownerRules (rs : List Record) :=
  [("has no inline host layout", headerStep rs true),
   ("is not mobile", ThreadAccess.transfer.step rs), ("has no disposer", Ty.dropStep rs)]

/-- On refusal, name the component whose declaration needs attention. -/
def ownerRefusal (records : List Record) (t : Ty) : String := Id.run do
  for (reason, step) in ownerRules records do
    let children := fun ty => (ParamStep.children step ty).mapError fun _ =>
      s!"cannot expose '{t.spelling}' because '{ty.spelling}' {reason}"
    if let .error why := Analysis.Reachable.reachableFromRoots [t] children then return why
  return s!"'{t.spelling}' needs a closed, move-only owner"

/-- Shared subtrees need one walk per permission. On failure, diagnose
    the first unsupported root in declaration order. -/
def checkOwners (rs : List Record) (roots : List Ty) : Result Unit :=
  let closed := fun step =>
    (Analysis.Reachable.collectFromRoots roots step ParamStep.expand ParamStep.names).toOption == some []
  if !roots.tail.isEmpty && (ownerRules rs).all (closed ·.2) then .ok ()
  else roots.forM fun t => unless admitsOwner rs t do throw (ownerRefusal rs t)

end Vive.Core.Foreign
