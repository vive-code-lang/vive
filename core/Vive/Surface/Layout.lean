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
  (Ownership.coreType? env ty).isNone &&
    (env.isRecord ty || (env.alternatives ty).any (fun a => a.2.any env.isRecord))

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

def carrierCount (env : TypeEnv) (ty : Ty) : Nat :=
  if (Ownership.coreType? env ty).isSome then 1 else env.width ty

def carriers (env : TypeEnv) (ty : Ty) := Array.replicate (carrierCount env ty) (carrier env ty)

private abbrev Sources := Std.HashMap String (String × Token)
private structure Declarations where
  sites : Sources := {}
  exported : Std.HashSet String := {}
  modules : Std.HashMap String String := {}
  deriving Inhabited

private def declarationInfo (sources : Array (String × ParsedModule)) : Declarations := Id.run do
  let mut info : Declarations := {}
  for (file,m) in sources do
    for d in m.declarations do
      let name := d.name.text
      info := {info with sites := info.sites.insert name (file,d.name), modules := info.modules.insert name m.name.text}
      if d.isPublic then info := {info with exported := info.exported.insert name}
  return info

private def diagnostic (info : Declarations) (name code why : String) : Except String α :=
  let (file,t) := info.sites.getD name ("<source>", ((Site.atPosition 1 1).token name))
  failAt file t.toSite code why

/-- Imported names have already passed the linker's visibility check in their
    declaring module. Only declarations in this source set carry local visibility. -/
private def visible (info : Declarations) (ty : Ty) :=
  ty == .named "Bool" || !info.sites.contains ty.spelling || info.exported.contains ty.spelling

/-- Compute checked widths bottom-up, before a use site can expand a record. A diamond
    of repeated record types is bounded by the transport, even if it is never used. -/
private def recordWidths (env : TypeEnv) (info : Declarations) : Except String (Std.HashMap String Nat) := do
  let mut pending : Std.HashMap String Nat := {}
  let mut parents : Std.HashMap String (List String) := {}
  let mut widths : Std.HashMap String Nat := {}
  let mut ready := #[]
  let mut total := 0
  let owns := fun t => (env.fields t).any (fun f => env.isResource f.2)
  for (n,fields) in env.records do
    total := total + fields.size + 1
    if total > 8192 then diagnostic info n "S_LIMIT" "record dependency graph exceeds the source node budget"
    if owns (.named n) then
      -- Its nominal Core place and metadata layout are checked by ownership admission.
      widths := widths.insert n 1
      continue
    let mut edges := 0
    for (_,ty) in fields do
      if (env.isRecord ty) then
        if owns ty then diagnostic info n "S_UNSUPPORTED" "owned products cannot be nested in records"
        if info.sites.contains n && info.modules[n]? != info.modules[ty.spelling]? then
          diagnostic info n "S_TYPE" "nested records must belong to the same module"
        parents := parents.alter ty.spelling (fun ps => some (n :: ps.getD []))
        edges := edges + 1
      else if !env.isScalar ty then
        if ty matches .view .. then diagnostic info n "S_TYPE" "a borrowed view cannot be stored in a record"
        if env.isOutcome ty || env.isResource ty || (ty matches .host ..) then
          diagnostic info n "S_UNSUPPORTED" "record leaves require scalar numeric domains or Bool"
        diagnostic info n "S_TYPE" s!"unknown type {ty}"
    pending := pending.insert n edges
    if edges == 0 then ready := ready.push n
  let mut next := 0
  while next < ready.size do
    let n := ready[next]!
    let w := (env.fields (.named n)).foldl (fun w f => w + widths.getD f.2.spelling 1) 0
    if w > 256 then diagnostic info n "S_LIMIT" "record layout exceeds the generated slot budget"
    widths := widths.insert n w
    for parent in parents.getD n [] do
      let remaining := pending[parent]! - 1
      pending := pending.insert parent remaining
      if remaining == 0 then ready := ready.push parent
    next := next + 1
  for (n,_) in env.records do
    unless widths.contains n do diagnostic info n "S_TYPE" "cyclic by-value record fields have no finite layout"
  return widths

private def validateOutcome (env : TypeEnv) (info : Declarations) (widths : Std.HashMap String Nat)
    (source : String) (exposed : Bool) (ty : Ty) : Except String Unit := do
  let cases := env.alternatives ty
  let withRecord := cases.any fun c => c.2.any env.isRecord
  let linear := cases.any fun c => c.2.any fun f =>
    env.isResource f || ((env.fields f).any fun field => env.isResource field.2)
  if linear then return
  if withRecord && exposed then
    if let .named n := ty then
      unless visible info (.named n) do diagnostic info source "S_VISIBILITY" "public signatures require a public outcome contract"
  for (_,fields) in cases do
    let mut width := 1
    for f in fields do
      if withRecord && exposed && !visible info f then
        diagnostic info source "S_VISIBILITY" "public outcome payloads require public type contracts"
      unless env.isScalar f || env.isRecord f do
        if f matches .view .. then diagnostic info source "S_TYPE" "a borrowed view cannot be stored in an alternative"
        if env.isOutcome f || (f matches .host ..) then
          diagnostic info source "S_UNSUPPORTED" "outcome payloads require copyable scalar or record arms"
        diagnostic info source "S_TYPE" s!"unknown type {f}"
      width := width + widths.getD f.spelling 1
    if width > 256 then diagnostic info source "S_LIMIT" "outcome layout exceeds the generated slot budget"

/-- Validate all declared by-value layouts, including unused types. Linked declarations
    supply canonical names and retain their own visibility and module identities. -/
def validate (sources : Array (String × ParsedModule)) (env : TypeEnv) : Except String (Std.HashMap String Nat) := do
  let info := declarationInfo sources
  let widths ← recordWidths env info
  for (n,fields) in env.records do
    if info.exported.contains n then
      if fields.any (fun f => env.isResource f.2) then diagnostic info n "S_VISIBILITY" "owned products require private visibility"
      for (_,f) in fields do
        unless visible info f do
          diagnostic info n "S_VISIBILITY" "public record fields must expose public type contracts"
  for (n,_) in env.sums do
    validateOutcome env info widths n (info.exported.contains n) (.named n)
  for (_,m) in sources do
    for decl in m.declarations do
      let .function fn := decl.value | continue
      let kinds := fn.params.toList.filterMap (·.type) ++ fn.result.toList
      for ref in kinds do
        let ty := env.resolve ref
        if decl.isPublic && env.isRecord ty && !visible info ty then
          diagnostic info decl.name.text "S_VISIBILITY" "public signatures cannot expose private records"
        if env.isOutcome ty then validateOutcome env info widths decl.name.text decl.isPublic ty
  return widths

end Vive.Surface.Layout
