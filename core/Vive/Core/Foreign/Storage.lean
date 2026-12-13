-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural

/-! A host may carry a closed product while its stores keep their payload
    layouts private. Duplicable values and owners have different lifetimes. -/
namespace Vive.Core.Foreign

def headerStep (records : List Record) (stores : Bool) (snapshot := false) : Ty → Option ParamStep
  | .buf _ | .slots _ => if stores then some (.done []) else none
  | .array _ elem => some (.element elem)
  | .named name args => do
    let r ← findDecl? records Record.name name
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

def admitsSnapshot (records : List Record) (t : Ty) : Bool :=
  (t.collectParams (headerStep records false (snapshot := true))).isSome

def admitsOwner (records : List Record) (t : Ty) : Bool :=
  headerValue records t true && t.collectParams (ThreadAccess.transfer.step records) == some [] &&
    t.dropParams records == some []

/-- On refusal, name the component whose declaration needs attention.
    Successful admission does not build diagnostic paths. -/
def ownerRefusal (records : List Record) (t : Ty) : String := Id.run do
  for (reason, step) in [("has no inline host layout", headerStep records true),
      ("is not mobile", ThreadAccess.transfer.step records), ("has no disposer", Ty.dropStep records)] do
    let children := fun ty => (ParamStep.children step ty).mapError fun _ =>
      s!"cannot expose '{t.spelling}' because '{ty.spelling}' {reason}"
    if let .error why := Analysis.Reachable.reachableFromRoots [t] children then return why
  return s!"'{t.spelling}' needs a closed, move-only owner"

end Vive.Core.Foreign
