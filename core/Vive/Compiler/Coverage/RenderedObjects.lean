-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Products
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.Rendered.Objects
import Vive.Core.Native.ObjectC.Group.Placing

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def summary (l : Native.Lowering) (external_ profiles : Bool) : Value :=
  let base := "Vive.Core.Native.ObjectC."
  let names := ["Covers.linked","Covers.step","Linked.run","Linked.exec","Linked.projected","Linked.projectedBytes","ABI.Profile.typed",
    "ABI.Physical.geometry","ABI.Physical.selected","Covers.site","Captured.worker","Captured.eval","Captured.exec","Matches.status","Matches.storage",
    "Matches.rejection","absolute","equivalent","copied","valid","Certificate.lent","Certificate.receive","Certificate.stored",
    "Certificate.projected","Certificate.refusedProjection","Lens.reader","Lens.write","Lens.nested","Lens.reused",
    "Lens.sibling","Lens.commute"]
  let unit := if profiles then ["Vive.C.Preprocessor.Projection.selected","Vive.Compiler.Rendered.Objects.Configured.step"]
    else if external_ then ["ViveProofs.Renderer.Objects.source","ViveProofs.Renderer.Objects.exported","Vive.Compiler.Rendered.Objects.readArtifact","Vive.Compiler.Rendered.Objects.Issued.exec"]
    else [base ++ "verify",base ++ "Issued.exec"]
  let body := proved ("ViveProofs.Renderer.Objects.asserted" :: "Vive.C.Objects.Declarations.form_source" :: unit ++ names.map (base ++ ·))
    [if profiles then "Every reachable Core object operation has a certified statement at its PC label in both C optimization profiles"
     else "Every reachable object operation in the prepared ordinary workers has a certified C statement at its PC label in the emitted unit",
     "The C reader recovers its execution context from the actual typedefs, active C layout assertions and worker variables. Each projected object member selects its declared ordinal and byte offset. Operand paths follow the declared field types and retain const qualification",
     "Evaluating that labeled statement gives the reference status, continuation, destination value and complete allocation table. Refusal publishes nothing",
     "Projection checks the enclosing value. A byte child spans the selected unrestricted member without padding. Reading a typed child selects the named field, and a representable write replaces it in the enclosing value. Sibling reads are preserved and disjoint stores commute",
     "Stores preserve destination padding. Empty windows retain the parent pointer. Array fill publishes the same repeated value"]
    ["At the selected block, initialized operands in the physical homes correspond to their Core slots and each view covers the declared extent in a live allocation",
     "For a whole slice formed from storage, the descriptor operand supplies the address and count of initialized array or buffer elements or unread cursor elements. Its address is null if that range is empty",
     "LP64 little-endian native ABI with standard scalar sizes and alignment, active generated declarations, separate valid storage for memcpy and stable source values during fill",
     "Window opening uses representable addresses and a region base aligned to the element type. The absolute test characterizes other origins",
     "The claim concerns one reached object statement. Storage loan issuance and retirement are outside this profile. Control flow to that block, C headers and macros, ABI realization, C compilation and machine execution are assumed"]
  let stage := if external_ then "export" else "lowering"
  let report := withField body "stage" (encode stage)
  let entries := [("blocks",encode (Native.ObjectC.count l)),("workers",encode (l.workerFrames.countP (Native.ObjectC.uses ·.proc)))]
  counted report (if profiles then ("profiles",encode (2 : Nat)) :: entries else entries)

private def inspectStatements (l : Native.Lowering) (root : String) (u : C.TranslationUnit) (external_ : Bool) : Value :=
  let profiles := C.Preprocessor.Projection.sensitive u
  let checked := if profiles then (Rendered.Objects.inspectProfiles l root u).map fun _ => ()
                 else (Native.ObjectC.validate l u).map fun _ => ()
  match checked with
  | .ok _ => summary l external_ profiles
  | .error e => unsupported l.graph e.procedure e.pc e.reason

open Native.ObjectC.Group (typedWindow)

private def readWindows (l : Native.Lowering) (u : C.TranslationUnit) : Certification.Result Nat := do
  let locate := Native.ObjectC.Group.readLayout l.graph (C.Objects.Machine.Index.prepare u)
  let mut count := 0
  for frame in l.workerFrames do
    let q := frame.proc
    unless q.code.any (typedWindow q) do continue
    let n := q.decl.name
    let f ← (locate (n,l.toModule.symbol n)).mapError fun why => ⟨n,none,why⟩
    for (ins,pc) in ← f.proc.reachable.mapError fun why => ⟨n,none,why⟩ do
      if typedWindow f.proc ins then
        let some _ := Native.ObjectC.Group.readWindowCall f l.toModule.symbol pc
          | throw ⟨n,some pc,"different C window or preflight at a typed call"⟩
        count := count + 1
  return count

private def inspectWindows (l : Native.Lowering) (root : String) (u : C.TranslationUnit) (external_ : Bool) : Option Value :=
  let sensitive := C.Preprocessor.Projection.sensitive u
  let checked : Certification.Result Nat := do
    if !sensitive then return ← readWindows l u
    let read := fun hot => do
      let some unit := C.Preprocessor.Projection.specialize hot u | throw ⟨root,none,"unsupported C optimization profile"⟩
      readWindows l unit
    let _ ← read true
    read false
  match checked with
  | .error e => some (unsupported l.graph e.procedure e.pc e.reason)
  | .ok 0 => none
  | .ok blocks =>
    let report := proved ["ViveProofs.Renderer.Objects.Group.preflight","ViveProofs.Renderer.Objects.Group.projection"]
      ["At each checked typed window call, the C guard refuses exactly when Reference window preparation refuses",
       "Each accepted C window expression denotes the same live view at the same argument position, with the original parent address for an empty view"]
      ["At the call label, readable descriptors and integer operands match Reference. Parents are live, indices and counts are initialized, and window positions are distinct",
       "The claim ends at argument preparation. Other operands, ABI delivery, provider effects, C compilation and execution are outside this proof"]
    let entries := [("blocks",encode blocks)]
    some <| counted (withField report "stage" (encode (if external_ then "export" else "lowering")))
      (if sensitive then ("profiles",encode (2 : Nat)) :: entries else entries)

/-- Inspect the actual public export when available. A private
    lowering can supply the same statement-level evidence. -/
def renderedObjects? (graph : Checked) (root : String) (units : Products)
    (workers : Result WorkerProduct) : Option Value := do
  let objects := Native.ObjectC.applicable graph
  guard (objects || graph.procs.any fun q => q.code.any (typedWindow q))
  let inspect := fun l unit ext =>
    if objects then some (inspectStatements l root unit ext) else inspectWindows l root unit ext
  if let .ok product := units.external.get then
    match units.publicLowering.get with
    | .error why => return unsupported graph root none why
    | .ok lowering => return ← inspect lowering product.unit true
  match workers with
  | .error why => return unsupported graph root none why
  | .ok ⟨l,product⟩ =>
    match product.get with
    | .error why => return unsupported graph root none why
    | .ok u => return ← inspect l u.unit false

end Vive.Compiler.Coverage
