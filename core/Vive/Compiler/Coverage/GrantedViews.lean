-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.ViewCopies
import Vive.Compiler.Coverage.Granted
import Vive.Compiler.Coverage.ViewNumeric
import Vive.Compiler.Rendered.Views.Providers
import Vive.Compiler.Rendered.Views.Arithmetic

/-! Check an explicitly authorized view export against its original
    source graph. The default request retains its own verdict. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def describe {v : C.Views.Foreign.Protocol} (a : Rendered.Views.Providers.Artifact r src tgt root action v) (modes : List Bool) (also : List String := []) (copies := false) (regionsOff := false) : Value :=
  let copies := copies || ViewCopies.used a.chain.image.all
  let proof := "ViveProofs.Renderer.Views.Providers."
  let names := if v = .ambient then ["history_iff","visits","history_defined","linked_history","linked_history_rejected","permitted_history"]
    else ["source_iff","returns","public_defined","linked_iff","linked_rejected","permitted"]
  let names := if regionsOff then ["history_iff","visits","history_defined","region_history"] else if modes.isEmpty then names else "active" :: names
  let variants := match modes with
    | [] => []
    | [fast] => [if fast then "The checked definition is the speed profile" else "The checked definition is the size or unoptimized profile"]
    | _ => ["Both optimization profiles have the same public contract"]
  let w := a.header.wrapper
  let names := if w.strict then (if regionsOff then "region_control" else "permitted_control") :: names else names
  let external := "Synchronous hosts initialize the promised word stages, confine byte edits to their writable slices on either exit, treat empty slices equivalently regardless of pointer value, and retain no pointers after return"
  let service := match v with
    | .words => ["Synchronous host functions initialize the promised word stages. Provider effects are represented by their threaded state, disjoint from the modeled byte heap, with no pointer escape"]
    | .borrowed => [external]
    | .ambient => [external,"The parsed ambient handlers use the declared numerical host operations and thread state. Calls may admit multiple replies"]
  let selection := if regionsOff then ["The runtime header selects the checked worker with the arithmetic-region guard false"] else []
  let result := conditional (names.map (proof ++ ·) ++ ViewCopies.names copies)
    (["The source and public C function agree on each completed reply, including the final provider state, the status and every published result word",
      "The parsed provider adapters capture the specified arguments and publish the declared stages for the selected exit",
      "All worker byte edits are confined to mutable input views. Refusal preserves those edits and the caller's result objects",
      "Invalid range combinations refuse before invoking the worker or a provider. All finite admitted call budgets avoid undefined modeled operations"] ++ variants ++ ViewNumeric.admission w.strict ++ ViewCopies.guarantees copies)
    (selection ++ service ++ ViewNumeric.assumptions a.chain.image.all also ++ [
     "Live backing for nonempty views, aligned writable result objects and sufficient call stack",
     "The selected runtime header and copy macros link to the modeled 64-bit ranges, byte order and pointer operations",
     "The C compiler implements the modeled preprocessing, arithmetic, storage and calling conventions"] ++ ViewCopies.requires copies)
  let group := a.chain.image.all
  counted result [("workers",encode group.length),("blocks",encode (group.map (·.worker.blocks.length)).sum),
    ("providers",encode a.product.providers.length),("regions",encode w.regions.length),
    ("inputs",encode w.inputs.length),("resultWords",encode w.outputs.length)]

private def inspect (g : Checked) (root : String) (units : Products) (product : C.Export) : Value := Id.run do
  let gap := unsupported g root none
  match units.lowering.get with
  | .error e => return gap e
  | .ok l =>
    let bytes := g.procs.any (fun p => p.decl.nativeLeaf.isSome && p.decl.args.any (·.ty.isByteView))
    let ambient := g.procs.any (fun q => match q.decl.nativeLeaf with | some (.ambient _) => true | _ => false)
    let protocol : C.Views.Foreign.Protocol := if ambient then .ambient else if bytes then .borrowed else .words
    let read := fun mode => Rendered.Views.Providers.read publicRequest g l.graph root
      (Rendered.Views.Profile.output mode (.ok product)) (Optimization.choices l) protocol
    match read none with
    | .ok a => return describe a []
    | .error e =>
      if ambient && product.unit.definitions.any C.Preprocessor.Arithmetic.relevant then
        let inactive := fun fast => match Rendered.Views.Providers.read publicRequest g l.graph root
            (Rendered.Views.Arithmetic.emit false (some fast) (.ok product)) (Optimization.choices l) protocol with
          | .ok a => describe a [fast] (regionsOff := true)
          | .error why => gap why
        return withField (gap e) "regionDisabled" (.object [("sizeOrUnoptimized",inactive false),("speed",inactive true)])
      unless C.Preprocessor.Projection.sensitive product.unit do return gap e
      let cold := read (some false)
      let hot := read (some true)
      unless cold.isOk || hot.isOk do return gap e
      let a := match cold with | .ok x => describe x [false] | .error why => gap why
      let b := match hot with | .ok x => describe x [true] | .error why => gap why
      let all := match cold, hot with
        | .ok x, .ok both => describe x [false,true] (ViewNumeric.primitives both.chain.image.all) (ViewCopies.used both.chain.image.all)
        | _,_ => gap e
      return withField all "profiles" (.object [("sizeOrUnoptimized",a),("speed",b)])

def grantedViews (input graph : Checked) (q : CheckedProc) (units : Products) : Option Value := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone && (Native.ViewC.shape q).isSome)
  grantReport input graph q (inspect graph d.name units)

end Vive.Compiler.Coverage
