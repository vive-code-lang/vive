-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.ViewCopies
import Vive.Compiler.Coverage.Views
import Vive.Compiler.Coverage.ViewNumeric
import Vive.Compiler.Rendered.Views.Region

/-! Check an explicitly authorized view export against its original
    source graph. The request without grants keeps its own verdict. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private inductive RegionMode where
  | absent
  | disabled
  | enabled
  | either
  deriving DecidableEq

private def describe {v : C.Views.Foreign.Protocol} (a : Rendered.Views.Providers.Artifact r src tgt root action v) (modes : List Bool) (also : List String := []) (copies := false) (region := RegionMode.absent) : Value :=
  let regionsOff := region = .disabled || region = .either
  let accelerated := region = .enabled || region = .either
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
  let selection := match region with
    | .disabled => ["The runtime header selects the checked worker with the arithmetic-region guard false"]
    | .enabled => ["The runtime header enables arithmetic regions with both endian conversions"]
    | _ => []
  let paths := if region = .enabled then [] else names.map (proof ++ ·)
  let names := if accelerated then paths ++
    (["authorized","defined","range_refusal"] ++ (if w.strict then ["authorized_control"] else [])).map
      ("ViveProofs.Renderer.Views.Region." ++ ·) else paths
  let folds := if accelerated then
    ["Each invoked arithmetic region uses its shape check to choose a validated data loop or the ordinary worker before committing any result"] else []
  let alias_ := if accelerated then
    ["The native packed alias implements aligned(1) and may_alias loads and stores. Its per-expression arithmetic follows the declared driver policy, including permitted contraction and host effects"] else []
  let result := conditional (names ++ ViewCopies.names copies)
    (["The source and public C function agree on each completed reply, including the final provider state, the status and every published result word",
      "The parsed provider adapters capture the specified arguments and publish the declared stages for the selected exit",
      "All worker byte edits are confined to mutable input views. Refusal preserves those edits and the caller's result objects",
      "Invalid range combinations refuse before invoking the worker or a provider. All finite admitted call budgets avoid undefined modeled operations"] ++ variants ++ folds ++ ViewNumeric.admission w.strict ++ ViewCopies.guarantees copies)
    (selection ++ alias_ ++ service ++ ViewNumeric.assumptions a.chain.image.all also ++ [
     "Live backing for nonempty views, aligned writable result objects and sufficient call stack",
     "The selected runtime header and copy macros link to the modeled 64-bit ranges, byte order and pointer operations",
     "The C compiler implements the modeled preprocessing, arithmetic, storage and calling conventions"] ++ ViewCopies.requires copies)
  let group := a.chain.image.all
  counted result [("workers",encode group.length),("blocks",encode (group.map (·.worker.blocks.length)).sum),
    ("providers",encode a.product.providers.length),("regions",encode w.regions.length),
    ("inputs",encode w.inputs.length),("resultWords",encode w.outputs.length)]

open Rendered.Views in
private theorem arithmeticUnit (h : Arithmetic.emit on (some fast) (.ok raw) = .ok x) :
    x = {raw with unit := x.unit} := by
  obtain ⟨y,hy,h⟩ := Result.bind_ok h
  cases Except.ok.inj hy
  cases take : Arithmetic.pick on raw <;> simp [take] at h
  obtain ⟨mid,hm,hp⟩ := Profile.origin h
  cases Except.ok.inj hm
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp take
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp hp
  rfl

open Rendered.Views in
/-- Keep both projections. Reuse the ordinary worker only for the identical
    disabled export, including the metadata preserved by both selections. -/
private def ordinary (choices : List Optimization.Worker)
    (on : Result (Region.Artifact req src tgt root (Arithmetic.emit true (some fast) (.ok raw))))
    (built : Arithmetic.emit false (some fast) (.ok raw) = disabled) :
    Result (Providers.Artifact req src tgt root disabled .ambient) :=
  let check := fun act => Providers.read req src tgt root act choices .ambient
  match on, disabled with
  | .ok a, .ok d =>
    let u := a.ordinary.product.unit
    if same : d.unit.declarations = u.declarations ∧ d.unit.definitions = u.definitions then
      have issued : d = Region.strip a.product := by
        have units : d.unit = u := congr (congrArg C.TranslationUnit.mk same.1) same.2
        rw [arithmeticUnit built,arithmeticUnit a.generated,units]
        unfold u
        rw [←a.stripped]
        rfl
      .ok (issued.symm ▸ a.ordinary)
    else check (.ok d)
  | _,act => check act

open Rendered.Views in
private def regionReport (req : Rendered.Request) (g : Checked) (l : Native.Lowering) (root : String) (product : C.Export) (why : String) : Value :=
  let gap := unsupported g root none
  let choices := Optimization.choices l
  let read := fun fast =>
    let on := Region.read req g l.graph root (Arithmetic.emit true (some fast) (.ok product)) choices
    let off := ordinary choices on rfl
    let without := match off with
      | .ok a => describe a [fast] (region := .disabled)
      | .error e => gap e
    let report := match on with
      | .ok a => describe a.ordinary [fast] (region := .enabled)
      | .error e => gap e
    (if off.isOk then on.toOption else none,without,report)
  let (cold,withoutCold,withCold) := read false
  let (hot,withoutHot,withHot) := read true
  let all := match cold,hot with
    | some a,some b => describe a.ordinary [false,true] (ViewNumeric.primitives b.ordinary.chain.image.all)
        (ViewCopies.used b.ordinary.chain.image.all) .either
    | _,_ => gap why
  let pair := fun size speed => Value.object [("sizeOrUnoptimized",size),("speed",speed)]
  withField (withField all "regionDisabled" (pair withoutCold withoutHot)) "regionEnabled" (pair withCold withHot)

def inspectGrantedViews (g : Checked) (root : String) (units : Products) (product : C.Export) : Value := Id.run do
  let gap := unsupported g root none
  match units.lowering.get with
  | .error e => return gap e
  | .ok l =>
    let bytes := g.procs.any (fun p => p.decl.nativeLeaf.isSome && p.decl.args.any (·.ty.isByteView))
    let ambient := g.procs.any (fun q => match q.decl.nativeLeaf with | some (.ambient _) => true | _ => false)
    let protocol : C.Views.Foreign.Protocol := if ambient then .ambient else if bytes then .borrowed else .words
    let read := fun mode => Rendered.Views.Providers.read units.request g l.graph root
      (Rendered.Views.Profile.output mode (.ok product)) (Optimization.choices l) protocol
    match read none with
    | .ok a => return describe a []
    | .error e =>
      if ambient && product.unit.definitions.any C.Preprocessor.Arithmetic.relevant then
        return regionReport units.request g l root product e
      unless C.Preprocessor.Projection.sensitive product.unit do return gap e
      let cold := read (some false)
      let hot := read (some true)
      let a := match cold with | .ok x => describe x [false] | .error why => gap why
      let b := match hot with | .ok x => describe x [true] | .error why => gap why
      let all := match cold, hot with
        | .ok x, .ok both => describe x [false,true] (ViewNumeric.primitives both.chain.image.all) (ViewCopies.used both.chain.image.all)
        | _,_ => gap e
      return withField all "profiles" (.object [("sizeOrUnoptimized",a),("speed",b)])

end Vive.Compiler.Coverage

