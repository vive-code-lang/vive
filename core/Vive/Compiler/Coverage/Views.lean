-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Products
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Typing
import Vive.Compiler.Coverage.ViewNumeric
import Vive.Compiler.Coverage.ViewCopies
import Vive.Compiler.Rendered.Views.Edits
import Vive.Compiler.Rendered.Views.Snapshots
import Vive.Compiler.Rendered.Views.Profile

/-! The declaration report checks one external byte-view export.
    Successful preflight remains visible when the worker proof
    stops at a subsequent instruction. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def preflight (edited : Bool) :=
  if edited then ["ViveProofs.Renderer.Views.ABI.Edits.preflight","ViveProofs.Renderer.Views.ABI.Edits.rejected"]
  else ["ViveProofs.Renderer.Views.Emission.linked","ViveProofs.Renderer.Views.ABI.rejected"]
private def ranges := [
  "Admission checks every nonempty view and result address. Read-only views may overlap. Writable regions are disjoint from other regions",
  "A failed preflight returns refusal before entering the worker, preserving every caller byte"]
private def runtime :=
  "The runtime header satisfies Vive.C.Views.Runtime.Active and Vive.C.Views.Runtime.Checked for the target configuration and caller byte order"
private def header := [
  "The default external export and a runtime header accepted by the range-helper reader",
  "64-bit flat byte addresses and size_t. The C toolchain implements the modeled operations, header macros and function attributes"]

private def selection : List Bool → List String
  | [true] => ["__OPTIMIZE__ is defined and __OPTIMIZE_SIZE__ is absent in the active macro environment"]
  | [false] => ["__OPTIMIZE__ is absent or __OPTIMIZE_SIZE__ is defined in the active macro environment"]
  | _ => []

private structure Helpers where
  vectors : Bool := false
  repeats : Bool := false
  masks : Bool := false
  needles : Bool := false
  relocations : Bool := false
  spans : Bool := false
  rows : Bool := false
  moves : Bool := false

private def helpers (workers : List (Core.Native.ViewC.Group.Member p texts)) (also : Helpers := {}) :=
  workers.foldl (fun us f => f.worker.blocks.foldl (fun acc (_,b) => match b with
    | .relocate _ => {acc with relocations := true}
    | .spanCopy _ => {acc with spans := true}
    | .window w _ _ => {acc with rows := acc.rows || w.bounds?.any (·.series?.isSome)}
    | .memmove _ => {acc with moves := true}
    | .prefixScan _ => {acc with vectors := true}
    | .seeking plan => match plan.query with
      | .needle => {acc with needles := true}
      | .repeated => {acc with repeats := true}
      | .masked .. => {acc with masks := true}
      | _ => acc
    | _ => acc) us) also

private def Helpers.contract (selected : Helpers) : List String × List String :=
  let ordered := if selected.relocations then ["ViveProofs.Renderer.Views.Group.relocationLinked"] else []
  let spans := if selected.spans then ["ViveProofs.Renderer.Views.Group.spanCopyLinked"] else []
  let moves := if selected.moves then ["ViveProofs.Renderer.Views.Group.memmoveLinked"] else []
  let rows := if selected.rows then ["ViveProofs.Renderer.Views.Loans.Rows.linked"] else []
  let footprint := if selected.rows then
    ["Linking vv_rt_byte_windows_fit requires a header accepted by ViveProofs.Renderer.Views.Loans.Rows.helper and Vive.C.Scalar.Header.Product.inspect for the active __SIZEOF_INT128__ setting"] else []
  let addresses := if selected.relocations || selected.spans || selected.moves then
    ["Distinct live allocation bytes have distinct representable, nonnull addresses"] else []
  let copy := if selected.relocations then
    ["Linking the span tests and vv_copy_ordered uses a header accepted by ViveProofs.Renderer.Views.Relocate.Runtime.read?"]
    else if selected.spans then ["Linking vv_copy_ordered uses a header accepted by Vive.C.Copying.Ordered.Checked"] else []
  let move := if selected.moves then ["C memmove copies the original source bytes, including when the spans overlap"] else []
  let needle := if selected.needles then ["ViveProofs.Renderer.Views.Seeking.first_match"] else []
  let libc := if selected.needles then
    ["C memchr returns a pointer to the first matching byte in the requested span, or null if there is none"] else []
  let word := if selected.repeats then ["ViveProofs.Renderer.Views.Seeking.repeatedWord"] else []
  let masked := if selected.masks then ["ViveProofs.Renderer.Views.Seeking.Masked.found"] else []
  let groups := if selected.masks then
    ["For masked byte groups, memcpy copies the fitted bytes into uint64_t objects in either byte order"] else []
  let search := if selected.repeats then
    ["The runtime vv_byte_mismatch helper reads only the fitted span, preserves its bytes and reports the first index whose byte differs from the full search word or that every byte matches"] else []
  let vector := if selected.vectors then
    ["The speed profile enables unsigned byte vectors and __builtin_shufflevector with VV_LANES_PORTABLE absent. Vector comparisons yield all ones for true and zero for false"] else []
  (word ++ masked ++ needle ++ ordered ++ spans ++ moves ++ rows,
   vector ++ groups ++ search ++ libc ++ addresses ++ copy ++ move ++ footprint)

private def workerCounts (c : Rendered.Views.Body graph root sym unit) :=
  [("workers",encode c.image.all.length),("blocks",encode (c.image.all.map (·.worker.blocks.length)).sum)]

private def workerEvidence (c : Rendered.Views.Body graph root sym unit)
    (profiles := false) (extra : Helpers := {}) (also : List String := []) (copies := false) :=
  let (rules,requirements) := (helpers c.image.all extra).contract
  let configured := if profiles then ["Vive.C.Preprocessor.Projection.selected","Vive.C.Preprocessor.Projection.body"] else []
  let report := proved
    (["Vive.Compiler.Rendered.Views.readBody","ViveProofs.Renderer.Views.Body.source_to_c",
      "ViveProofs.Renderer.Views.Body.c_to_source","ViveProofs.Renderer.Views.Body.defined"] ++ configured ++ rules)
    ["Completed worker calls agree with the selected Reference graph in both directions on status, live slots and the final byte heap. Byte writes stay within the mutable input regions",
     "Every finite worker run is defined in the model. Public pointer checks and result publication require separate evidence"]
    (["The entry operands have the declared types, occupancy and live backing. They satisfy the worker's checked separation requirements",
      "The C model and Reference start from the same live values and byte regions. Calls use separate automatic storage and sufficient stack space",
      "LP64 C ABI, valid pointer and restrict contracts, modeled arithmetic and runtime helpers. C compilation and machine execution remain trusted"] ++
      ViewNumeric.assumptions c.image.all also ++ ViewCopies.requires (copies || ViewCopies.used c.image.all) ++ requirements)
  let mode := if profiles then "target profiles" else if c.path.isDirect then "direct" else "optimized"
  counted (withField report "comparison" (encode mode)) (workerCounts c)

/-- Check a byte worker even when the public ABI is outside the supported
    layouts. If selection matters, both emitted speed profiles must pass. -/
def viewWorker? (graph : Checked) (l : Native.Lowering) (name : String) (types : Typing.CheckResult graph name)
    (product : Thunk (Result (Rendered.Emitted l))) : Option Value := do
  let q ← graph.findProc? name
  guard ((Native.ViewC.shape q).isSome || Rendered.Views.Snapshots.offered q)
  let u ← product.get.toOption
  let candidate := Rendered.Candidate.from (Thunk.pure (.ok l))
  let read := fun unit => (Rendered.Views.readBody graph name (l.toModule.symbol name) unit candidate types).toOption
  unless C.Preprocessor.Projection.sensitive u.unit do return workerEvidence (← read u.unit)
  let hot ← read (← C.Preprocessor.Projection.specialize true u.unit)
  let cold ← read (← C.Preprocessor.Projection.specialize false u.unit)
  return workerEvidence cold true (helpers hot.image.all) (ViewNumeric.primitives hot.image.all) (ViewCopies.used hot.image.all)

private inductive Boundary where
  | words (wrapper : C.Views.Public.Wrapper) (edits taken : Nat)
  | snapshot (adapter : C.Views.Snapshots.Adapter)

private def Boundary.target : Boundary → String
  | .words w .. => w.target
  | .snapshot a => a.target

private structure PublicCall (graph : Checked) (root : String) where
  unit : C.TranslationUnit
  boundary : Boundary
  body : Rendered.Views.Body graph root boundary.target unit

private def readPublic (graph : Checked) (name : String) (r : Rendered.Request)
    (types : Typing.CheckResult graph name) (target : Rendered.Candidate)
    (edited : Bool) (output : Result C.Export) : Except (String × Bool) (PublicCall graph name) :=
  if edited then do
    let e ← (Rendered.Views.editHeader r.symbol output).mapError (·,false)
    let c ← (Rendered.Views.readEdits graph name e target types).mapError (·,true)
    return ⟨c.product.unit,.words c.header.call c.header.words.length c.header.taken.length,c.body⟩
  else do
    let e ← (Rendered.Views.emission r graph name output).mapError (·,false)
    let c ← (Rendered.Views.inspect e target types).mapError (·,true)
    return ⟨c.product.unit,.words c.header.wrapper 0 0,c.toBody⟩

private def readSnapshot (graph : Checked) (name : String) (r : Rendered.Request)
    (types : Typing.CheckResult graph name) (target : Rendered.Candidate)
    (output : Result C.Export) : Except (String × Bool) (PublicCall graph name) :=
  match output with
  | .error why => .error (why,false)
  | .ok u => do
    let e ← (Rendered.Views.Snapshots.header graph name r.symbol u).mapError (·,false)
    let c ← (Rendered.Views.Snapshots.inspect e target types).mapError (·,true)
    return ⟨u.unit,.snapshot c.adapter,c.body⟩

private def snapshotSize := "The modeled result size is sizeof the issued C snapshot"
private def snapshotRanges := ranges ++ ["Preflight also enforces the declared scalar intervals"]

private def snapshotTests :=
  ["ViveProofs.Renderer.Views.Snapshots.admits","ViveProofs.Renderer.Views.Snapshots.rejected",
   "ViveProofs.Renderer.Views.Runtime.linked"]

private def editRules :=
  ["host","preflight","rejected","source_iff","returns","Effect.read","Effect.captured","Effect.transferred","Effect.kept","Effect.refused","defined"].map
    ("ViveProofs.Renderer.Views.ABI.Edits." ++ ·)

structure ViewReports where
  views : Value
  linked : Unit → Option Value := fun _ => none

/-- The linked entry uses the active runtime macros. With a conditional
    translation unit both selected workers must have passed. -/
private def linkedEntry (edited configured : Bool) (assumptions : List String) : Value :=
  let api := "ViveProofs.Renderer.Views.ABI." ++ if edited then "Edits." else ""
  let methods := if configured && !edited then
      ["configured_eq", "configured_rejected", "configured_defined", "configured_source_iff"]
    else ["linked_eq", "rejected", "defined", "linked_source_iff"]
  proved (methods.map (api ++ ·)) [
    "Rejected input or result ranges preserve the caller's heap",
    "Each finite call with the supplied arguments has defined behavior in the model",
    "For admitted arguments, the linked entry and original Reference procedure have the same completed outcomes for status, result publication and final bytes"]
    (runtime :: assumptions)

private def describe (c : PublicCall graph name)
    (profiles : List Bool := []) (also : List String := []) (copies := false) (extra : Helpers := {}) : ViewReports :=
  let copies := copies || ViewCopies.used c.body.image.all
  let (rules,requirements) := (helpers c.body.image.all extra).contract
  let mode := if profiles.length > 1 then "target profiles" else if c.body.path.isDirect then "direct" else "optimized"
  let selected := if profiles.isEmpty then [] else
    ["Vive.C.Preprocessor.Projection.body","Vive.Compiler.Rendered.Views.Profile.linked","Vive.Compiler.Rendered.Views.Profile.origin"]
  match c.boundary with
  | .snapshot a =>
    let boundary := ["supplied","linked","defined","source_to_c","c_to_source","source_iff"].map
      ("ViveProofs.Renderer.Views.Snapshots." ++ ·)
    let report := proved (snapshotTests ++ boundary ++ selected ++
        ViewCopies.names copies ++ rules)
      (snapshotRanges ++ [
        "Every finite call is defined in the model. Completed calls agree with Reference on status, the active result fields and final byte storage",
        "Success stores the payload and a ready byte of one. Refusal leaves the result object unchanged, including after earlier edits to mutable inputs"] ++
        ViewCopies.guarantees copies)
      (header ++ [runtime,"Inputs of the declared types and live backing for each nonempty view",
        snapshotSize,"An admitted result occupies aligned writable storage of the issued C type",
        "Separate automatic storage and sufficient call stack. The model observes the ready byte and active fields. C compilation and linkage are trusted"] ++
        ViewNumeric.assumptions c.body.image.all also ++ selection profiles ++ ViewCopies.requires copies ++ requirements)
    let entry := counted (withField report "comparison" (encode mode))
      ([("inputs",encode a.inputs.length),("regions",encode (Rendered.Views.Snapshots.spans a).length),
        ("snapshots",encode 1)] ++ workerCounts c.body)
    ⟨entry,fun _ => some entry⟩
  | .words w edits taken =>
    let edit := edits != 0 || taken != 0
    let bounded := !w.bounds.isEmpty
    let bounds := if bounded then ["ViveProofs.Renderer.Views.ABI.intervals","ViveProofs.Renderer.Views.ABI.outside"] else []
    let intervals := if bounded then ["Preflight checks the declared integer intervals before any worker edits"] else []
    let control := if w.strict then ["ViveProofs.Renderer.Views.ABI.controlled_source_iff"] else []
    let configured := if profiles.isEmpty then [] else if edit then selected
      else
      ["Vive.C.Preprocessor.Projection.body","ViveProofs.Renderer.Views.ABI.configured_eq","ViveProofs.Renderer.Views.ABI.configured_source_iff"]
    let boundary := if edit then editRules else preflight false ++ ["ViveProofs.Renderer.Views.ABI.source_iff","ViveProofs.Renderer.Views.ABI.refusal",
      "ViveProofs.Renderer.Views.ABI.Response.load","ViveProofs.Renderer.Views.ABI.defined"]
    let cursor := if taken != 0 then ["Success publishes the returned inputs in the declared result order"] else if edit then ["Preflight checks edit pointer alignment. On either status the caller observes the final value of each edited word"] else []
    let backing := if edits != 0 then ["Edited inputs are writable uint64_t objects with eight-byte alignment. Reference starts with their values in native byte order. The comparison observes only the initial and final states of a sequential call"] else []
    let assumptions := header ++ backing ++ ViewNumeric.assumptions c.body.image.all also ++ [
        "Live backing for nonempty input views, correctly typed arguments and aligned writable uint64_t result objects",
        "Synchronous calls with separate automatic storage and sufficient stack space. Target byte order for result publication"] ++ selection profiles ++ ViewCopies.requires copies ++ requirements
    let report := proved (boundary ++ bounds ++ configured ++ control ++ ViewCopies.names copies ++ rules)
      (ranges ++ intervals ++ cursor ++ ViewNumeric.admission w.strict ++ [
        "Every finite call agrees with the selected Reference graph in both directions, including nested calls and checked windows",
        "The worker confines its edits to mutable input regions. Success publishes each result word in order. Refusal retains preceding edits and preserves the caller's result words",
        "On return every input view observes the worker's final bytes through its original allocation and offset"] ++ ViewCopies.guarantees copies)
      assumptions
    let views := counted (withField report "comparison" (encode mode))
      ([("inputs",encode w.inputs.length),("resultWords",encode (w.outputs.length + taken)),("regions",encode (w.regions.length + edits + taken))] ++
        (if taken != 0 then [("returnedInputs",encode taken)] else if edit then [("editedWords",encode edits)] else []) ++ workerCounts c.body)
    ⟨views,fun _ => some (linkedEntry edit (!profiles.isEmpty) assumptions)⟩

def viewReports (graph : Checked) (q : CheckedProc) (types : Typing.CheckResult graph q.decl.name)
    (units : Products) : Option ViewReports := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone)
  let scalar := (Native.ViewC.shape q).isSome
  guard (scalar || Rendered.Views.Snapshots.offered q)
  let edited := d.args.any (·.hostEdit) || Native.ViewC.carriedWords d
  let target := Rendered.Candidate.from units.lowering
  let read := if scalar then readPublic graph d.name units.request types target edited
    else readSnapshot graph d.name units.request types target
  let fail := unsupported graph d.name none
  let raw := units.external.get
  match read raw with
  | .ok c => return describe c
  | .error (why,guarded) =>
    let claim := if !guarded then fail why else
      let established := if scalar then proved (preflight edited) ranges header
        else proved snapshotTests snapshotRanges (snapshotSize :: header)
      withField (fail why) "established" established
    let gap : ViewReports := {views := claim}
    let .ok unit := raw | return gap
    unless (guarded || edited || !scalar) && C.Preprocessor.Projection.sensitive unit.unit do return gap
    let variant := fun fast => read (Rendered.Views.Profile.output (some fast) raw)
    let cold := variant false
    let hot := variant true
    let report := match cold,hot with
      | .ok c,.ok both =>
        let workers := both.body.image.all
        describe c [false,true] (ViewNumeric.primitives workers) (ViewCopies.used workers) (helpers workers)
      | _,_ => gap
    let profile := fun fast result => match result with
      | .ok c => (describe c [fast]).views
      | .error (reason,_) => fail reason
    let profiles := Value.object [("sizeOrUnoptimized",profile false cold),("speed",profile true hot)]
    return {report with views := withField report.views "profiles" profiles}

end Vive.Compiler.Coverage
