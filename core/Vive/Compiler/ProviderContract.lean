-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProviderFacts
import Vive.Core.Declarations.Json
import Vive.Core.IR.ExitMasks
import Vive.Core.Foreign
import Vive.Core.StorageProvider

/-! The native authority available to a caller. Public selections keep
    their issuer. Private worker and parameter names stay local. -/
namespace Vive.Compiler.ProviderContract
open Core Lean

private def position (d : Proc) (name : String) := d.args.findIdx (·.name == name)

/-- Apply the selected type arguments before projecting the C frame,
    including any arguments forwarded to a callback. -/
def applied (d : Proc) (args : List Ty) (params : List String := []) : Proc :=
  if d.params.isEmpty || args.isEmpty then d else
    let bindings := d.params.zip args
    let ty := fun (t : Ty) => t.subst bindings
    {d with params, args := d.args.map fun s => {s with ty := ty s.ty}
            callback := d.callback.map fun (name,ts) => (name,ts.map ty)}

private def types (spell : String → String) (d : Proc) : Ty → Json :=
  let params := d.params.zipIdx.map fun (n,i) => (n, Ty.var (toString i))
  fun t => Declarations.asJson toJson (Declarations.typeJsonAs spell (t.subst params))

private def object : Ty → Ty
  | .array _ e | .ref e | .slice e | .view _ e => object e
  | t => t

/-- Fields of a C product cross the native ABI in order. Local indices
    distinguish nested layouts without publishing private names or
    expanding a repeated product at every occurrence. -/
private def layout? (records : Thunk (Std.HashMap String Record)) (ty : Ty → Json)
    (d : Proc) (s : Slot) : Option Json := do
  let root := object s.ty
  let .named name _ := root | none
  let r ← records.get[name]?
  unless r.isCProduct do
    let fields ← Foreign.recordOutput? [r] d s
    return Json.mkObj [("words",toJson fields.length)]
  let reached ← (Ty.storedTypes records.get [root]).toOption
  let products := reached.filterMap fun t => do
    let .named key args := t | none
    let record ← records.get[key]?
    return (t,record.alignment.getD 1,record.fieldsAt args)
  let indices := Std.HashMap.ofList (products.zipIdx.map fun (row,i) => (row.1,i))
  let field := fun (f : Field) =>
    let value := ty f.ty
    (indices[object f.ty]?).elim value fun i => value.setObjVal! "product" (toJson i)
  return toJson <| products.map fun (_,alignment,fields) =>
    Json.mkObj [("alignment",toJson alignment),("fields",toJson (fields.map field))]

/-- A native interface names its formals by position, including both
    physical exits, logical takes and the roles of returned loans. -/
private def slots (records : Thunk (Std.HashMap String Record)) (spell : String → String) (d : Proc) (opaqueSlots : Nat) : Json :=
  let ty := types spell d
  d.withExitMasks d.args.length fun yes no => toJson <| d.args.mapIdx fun i s =>
    let loan := s.origins.map fun roots =>
      let role := match roots with | .exact .. => "from" | .alternatives .. => "any" | .product .. => "paired"
      Json.mkObj [(role,toJson (roots.roots.map (position d)))]
    let mode := if !s.live then "out" else if s.methodMode == .edit then "edit"
      else if d.takenInputs?.any (·.contains s.name) then "take" else "in"
    let layout := if i < opaqueSlots then none else layout? records ty d s
    Json.mkObj ([("type",ty s.ty),("mode",toJson mode),("ok",toJson (yes s.name)),
      ("err",toJson (no s.name))] ++ Json.opt "loan" loan ++ Json.opt "layout" layout)

private def cCall (d : Proc) (c : Foreign.CCall) : Json :=
  match c.result with
  | .endAt view => (toJson c).setObjVal! "result" (Json.mkObj [("endAt",toJson (position d view))])
  | _ => toJson c

private def receiver? (records : String → Option Record) (d : Proc) : Option Record := do
  let .named name _ := d.args.head!.ty.referent | none
  records name

/-- Report the external selector. For a region loan only the fields
    readable by a caller have public names. -/
private def leaf (records : String → Option Record) (spell : String → String)
    (d : Proc) : NativeLeaf → Json
  | .region (.lend addr extent) =>
    let r := (receiver? records d).filter fun row => !(spell row.name).isEmpty
    let visible := fun key => if r.any (·.canReadFieldFrom none key) then some key else none
    Json.mkObj [("region",Json.mkObj <| Json.opt "address" (visible addr) ++ Json.opt "extent" (visible extent))]
  | .indirect member =>
    let index := (receiver? records d).bind fun r => r.vtable.findIdx? (·.1 == member)
    let slot := Json.mkObj (("member",toJson member) :: Json.opt "position" index)
    Json.mkObj [("indirect",slot)]
  | .external symbol =>
    if d.cCall?.any (·.function?.isSome) then Json.mkObj [("address",toJson (position d symbol))]
    else toJson (NativeLeaf.external symbol)
  | .assembly variants =>
    let operands := (Foreign.assemblyNames d.args).zipIdx
    let targets := variants.map fun v =>
      let modes := Std.HashMap.ofList v.inputModes
      let inputs := operands.filterMap fun (name,i) => (modes[name]?).map (i,·)
      Json.mkObj [("arch",toJson v.arch),("features",toJson v.features),
        ("clobbers",toJson v.clobbers),("inputs",toJson inputs)]
    Json.mkObj [("assembly",toJson targets)]
  | op => toJson op

/-- Directly exposed workers keep their named ABI. Region loans respect
    the same field permissions as the transitive authority report. -/
def public? (records : List Record) (p : Proc) : Option Json := do
  let row ← providerFacts? p
  let some op@(.region (.lend ..)) := p.nativeLeaf | return row
  return row.setObjVal! "leaf" (leaf (findDecl? records Record.name) id p op)

private def definition? (origin : String → String) (d : Proc) : Option String :=
  if d.isPrivate then none else some (d.linkageOrigin.getD (origin d.origin) ++ "::" ++ d.sourceName)

/-- Use the trusted file of the provider, even on a re-export. A linked
    object delegates to the supplier's checked row. -/
def host? (records : Thunk (Std.HashMap String Record)) (lookup : String → Option Proc)
    (origin spell : String → String) (d : Proc) : Option Json := do
  let op ← d.nativeLeaf
  if op matches .linked _ then none
  let width := if d.callback.isSome then d.callbackWidth else 0
  let callback := d.callback.map fun (target,args) =>
    let worker := (lookup target).toList.flatMap fun (cb : Proc) =>
      let frame := applied cb args d.params
      ("slots",slots records spell frame width) :: Json.opt "definition" (definition? origin cb)
    Json.mkObj (("types",toJson (args.map (types spell d))) :: worker)
  return Json.mkObj <| [
    ("issuer",toJson (origin d.origin)),("leaf",leaf (fun key => records.get[key]?) spell d op),
    ("slots",slots records spell d width),("mode",toJson d.foreignMode),("call",toJson (d.cCall?.map (cCall d))),
    ("callbackPrefix",toJson d.callbackPrefix),("effect",toJson d.providerEffect)] ++
    Json.opt "definition" (definition? origin d) ++
    Json.opt "callback" callback ++ Json.opt "firstOwnerEdit" d.firstOwnerEdit?

/-- A pool grants both hooks. A C disposer takes one word per field.
    Vive disposers contribute their own reached providers as callees. -/
def storage? (origin spell : String → String) (r : Record) (s : StorageProvider) : Option Json := do
  let fields ← match s with
    | .pool a => pure [("allocate",toJson a.allocate),("release",toJson a.release)]
    | .dispose name => do
      guard (StorageProvider.worker? name).isNone
      pure [("dispose",toJson (StorageProvider.target name)),("words",toJson r.fields.length),
        ("clobbersFP",toJson (StorageProvider.clobbersFP name))]
  let label := spell r.name
  return Json.mkObj <| ("issuer",toJson (origin r.origin)) ::
    (if label.isEmpty then fields else ("record",toJson label) :: fields)

end Vive.Compiler.ProviderContract
