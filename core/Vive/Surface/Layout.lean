-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model

namespace Vive.Surface.Layout

/-- A relative slice of the word carrier. A sum field starts after the tag. -/
structure Field where
  name : String
  type : Ty
  offset : Nat
  width : Nat
  deriving Inhabited, Repr

def Field.select (f : Field) (words : Array α) := words.extract f.offset (f.offset + f.width)

structure Arm where
  tag : String
  ordinal : Nat
  fields : Array Field
  width : Nat
  deriving Inhabited, Repr

private def fieldsAt (env : TypeEnv) (start : Nat) (fields : Array (String × Ty)) : Array Field := Id.run do
  let mut offset := start
  let mut result := #[]
  for (name, ty) in fields do
    let width := env.width ty
    result := result.push ⟨name,ty,offset,width⟩
    offset := offset + width
  return result

def recordFields (env : TypeEnv) (ty : Ty) := fieldsAt env 0 (env.fields ty)

def arms (env : TypeEnv) (ty : Ty) : Array Arm :=
  (env.alternatives ty).mapIdx fun i (tag, payload) =>
    let fields := fieldsAt env 1 (payload.mapIdx fun n t => (toString n,t))
    ⟨tag,i,fields,fields.foldl (fun n f => n + f.width) 0⟩

/-- Copyable records cross package or authored calls as groups of Core words.
    A nominal owner has its own provider ABI, even when declared as a product. -/
def recordBearing (env : TypeEnv) (ty : Ty) : Bool :=
  (Ownership.coreType? env ty).isNone && env.hasRecord ty

/-- One physical place holds a nominal resource, view or host descriptor. Every
    lane of a copyable product or sum lives in a word place. -/
def carrier (env : TypeEnv) (ty : Ty) : String := Id.run do
  if let some physical := Ownership.coreType? env ty then return physical
  return match ty with
    | .view .bytes => "bytes" | .view .mutableBytes => "mutbytes" | .view .words => "span"
    | .host name => name | .text => "str"
    | .hostSlice .text => "slice.str" | .hostSlice (.host name) => "slice." ++ name
    | .hostSlice t => "slice." ++ t.spelling
    | _ => "word"

/-- A view of an ordinary finalized owner crosses the call as a shared
    reference. A dependent position names that very slot. -/
def inputCarrier (env : TypeEnv) (ty : Ty) (mode : ParamMode) (origin : Option String) : String × Bool :=
  let physical := carrier env ty
  if let some parent := origin then (physical ++ "@" ++ parent, false)
  else if mode == .view && env.resources[ty.spelling]?.any Option.isSome then
    ("ref<" ++ physical ++ ">", true)
  else (physical, false)

def carrierCount (env : TypeEnv) (ty : Ty) : Nat :=
  if (Ownership.coreType? env ty).isSome then 1 else env.width ty

def carriers (env : TypeEnv) (ty : Ty) := Array.replicate (carrierCount env ty) (carrier env ty)

private abbrev Sources := Std.HashMap String (String × Token)
private structure Declarations where
  sites : Sources := {}
  exported : Std.HashSet String := {}
  deriving Inhabited

private def declarationInfo (sources : Array (String × ParsedModule)) : Declarations := Id.run do
  let mut info : Declarations := {}
  for (file,m) in sources do
    for d in m.declarations do
      let name := d.name.text
      info := {info with sites := info.sites.insert name (file,d.name)}
      if d.isPublic then info := {info with exported := info.exported.insert name}
  return info

private def diagnostic (info : Declarations) (name code why : String) : Except String α :=
  let (file,t) := info.sites.getD name ("<source>", ((Site.atPosition 1 1).token name))
  failAt file t.toSite code why

/-- Imported names have already passed the linker's visibility check in their
    declaring module. Only declarations in this source set carry local visibility. -/
private def visible (info : Declarations) (ty : Ty) :=
  ty == .named "Bool" || !info.sites.contains ty.spelling || info.exported.contains ty.spelling

private def members (env : TypeEnv) (ty : Ty) : Array Ty :=
  if env.isRecord ty then (env.fields ty).map (·.2)
  else (env.alternatives ty).flatMap (·.2)

private def leaves : Ty → Array Ty
  | .result a b => leaves a ++ leaves b
  | t => #[t]

structure Rejection where
  name : String
  code : String
  message : String

/-- The layout graph starts from the declared value types. Its cache is
    constructed in dependency order. -/
def valueTypes (env : TypeEnv) : TypeEnv := {
  domains := env.domains
  records := env.records
  sums := env.sums
  resources := env.resources
}

/-- A product stores every field. An alternative needs only the selected
    payload, padded to the largest arm. Linear aggregates use a single Core
    place. Check cycles before expanding any by-value type. -/
def layoutValues (input : TypeEnv) : Except Rejection LayoutTable := do
  let types := valueTypes input
  let mut pending : Std.HashMap String Nat := {}
  let mut parents : Std.HashMap String (List String) := {}
  let mut ready := #[]
  for n in types.records.keys ++ types.sums.keys do
    let mut edges := 0
    for ty in (members types (.named n)).flatMap leaves do
      if types.isRecord ty || types.isOutcome ty then
        parents := parents.alter ty.spelling (fun ps => some (n :: ps.getD []))
        edges := edges + 1
      else if !types.isScalar ty && !types.isResource ty then
        if ty matches .view .. then throw ⟨n,"S_TYPE","a borrowed view cannot be stored by value"⟩
        if ty matches .host .. then throw ⟨n,"S_UNSUPPORTED","a host descriptor cannot be stored by value"⟩
        throw ⟨n,"S_TYPE",s!"unknown type {ty}"⟩
    pending := pending.insert n edges
    if edges == 0 then ready := ready.push n
  let mut env := types
  let mut next := 0
  while next < ready.size do
    let n := ready[next]!
    let t := Ty.named n
    let record := env.isRecord t
    let fields := members env t
    let positions := if record then #[fields] else (env.alternatives t).map (·.2)
    let owners := positions.foldl (fun prev arm =>
      max prev (arm.foldl (fun acc field => acc + env.ownerCount field) 0)) 0
    let width := if record && owners > 0 then 1 else env.width t
    let hasRecord := record || fields.any env.hasRecord
    env := {env with layouts := env.layouts.insert n {width,owners,hasRecord}}
    for parent in parents.getD n [] do
      let remaining := pending[parent]! - 1
      pending := pending.insert parent remaining
      if remaining == 0 then ready := ready.push parent
    next := next + 1
  for (n,_) in pending do
    unless env.layouts.contains n do throw ⟨n,"S_TYPE","cyclic by-value fields have no finite layout"⟩
  return env.layouts

private def validateOutcome (env : TypeEnv) (info : Declarations)
    (source : String) (exposed : Bool) (ty : Ty) : Except String Unit := do
  let cases := env.alternatives ty
  let publicLayout := exposed && (env.hasRecord ty || env.ownerCount ty > 0)
  if publicLayout then
    if let .named n := ty then
      unless visible info (.named n) do diagnostic info source "S_VISIBILITY" "public signatures require a public outcome contract"
  for (_,fields) in cases do
    for f in fields.flatMap leaves do
      if publicLayout && !visible info f then
        diagnostic info source "S_VISIBILITY" "public outcome payloads require public type contracts"
      unless env.isScalar f || env.isRecord f || env.isOutcome f || env.isResource f do
        if f matches .view .. then diagnostic info source "S_TYPE" "a borrowed view cannot be stored in an alternative"
        if f matches .host .. then
          diagnostic info source "S_UNSUPPORTED" "a host descriptor cannot be stored by value"
        diagnostic info source "S_TYPE" s!"unknown type {f}"

/-- Validate all declared by-value layouts, including unused types. Linked declarations
    supply canonical names and retain their own visibility and module identities. -/
def validate (sources : Array (String × ParsedModule)) (env : TypeEnv) : Except String TypeEnv := do
  let info := declarationInfo sources
  let layouts ← match layoutValues env with
    | .ok table => pure table
    | .error issue => diagnostic info issue.name issue.code issue.message
  let env := {env with layouts}
  for (n,fields) in env.records do
    if info.exported.contains n then
      for f in fields.flatMap (leaves ·.2) do
        unless visible info f do
          diagnostic info n "S_VISIBILITY" "public record fields must expose public type contracts"
  for (n,_) in env.sums do
    validateOutcome env info n (info.exported.contains n) (.named n)
  for (_,m) in sources do
    for decl in m.declarations do
      let .function fn := decl.value | continue
      let kinds := fn.params.toList.filterMap (·.type) ++ fn.result.toList
      for ref in kinds do
        let ty := env.resolve ref
        if decl.isPublic && env.isRecord ty && !visible info ty then
          diagnostic info decl.name.text "S_VISIBILITY" "public signatures cannot expose private records"
        if env.isOutcome ty then validateOutcome env info decl.name.text decl.isPublic ty
  return env

end Vive.Surface.Layout
