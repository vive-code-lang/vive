-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Surface.Driver.ValueEntry
import Vive.Surface.Layout
import Vive.Compiler.HostCall

namespace Vive.Surface.Driver
open Lean

def frameInputText : Json → String
  | .str text => text
  -- JsonNumber can compress 0e-100 to 0.e-90, which is not a decimal literal.
  | .num ⟨0,_⟩ => "0"
  | v => v.compress

/-- Preserve the physical exit and byte edits when projecting a Surface frame. -/
def frameObservation (result : Json) : Json :=
  result.setObjVal! "value" ((field? result "result").getD .null)

/-- Value exports transport scalars as words. Borrowed arguments keep their
    source names for diagnostics and use the ordinary Core view reader. -/
inductive InputLane where
  | word (bits : UInt64)
  | view (name text : String)

def InputLane.prepare (s : Core.Slot) : InputLane → Except String Compiler.HostCall.Argument
  | .word bits => .ok ⟨s.name, .word Core.IntDomain.word.rep bits⟩
  | .view name text => Compiler.HostCall.Argument.prepare {s with name} text

/-- Flatten one source value in the same order as its callable layout.
    Inactive outcome lanes are zero even if the inactive domain excludes zero. -/
private partial def appendInput (types : TypeEnv) (fn : ValueEntry) (name : String)
    (ty : Ty) (value : Json) (inputs : Array InputLane) : Except String (Array InputLane) := do
  let site := fn.name.toSite
  let reject := fun why => inputError fn.path site (name ++ " " ++ why)
  if ty matches .view _ then
    let .str text := value | reject "expects a view input"
    return inputs.push (.view name text)
  if types.isRecord ty then
    let fields := types.fields ty
    let .obj object := value |
      reject ("expects an object with fields " ++ String.intercalate ", " (fields.toList.map Prod.fst))
    let mut result := inputs
    for (key,fieldType) in fields do
      let some v := field? value key | reject s!"needs field '{key}'"
      result ← appendInput types fn (name ++ "." ++ key) fieldType v result
    unless object.size == fields.size do reject "contains an unknown field"
    return result
  if types.isOutcome ty then
    let .obj object := value | reject "expects an object with tag and payload"
    let some tag := string? value "tag" | reject "expects an outcome tag"
    let some arm := Layout.arm? types ty tag |
      reject (s!"has no alternative '{tag}'. Expected one of " ++ String.intercalate ", " ((types.alternatives ty).toList.map Prod.fst))
    let some (.arr payload) := field? value "payload" | reject "expects a payload array"
    unless object.size == 2 do reject "contains an unknown field"
    unless payload.size == arm.fields.size do reject s!"expects {tag} with a payload of length {arm.fields.size}"
    let mut result := inputs.push (.word arm.ordinal.toUInt64)
    for field in arm.fields, v in payload do
      result ← appendInput types fn s!"{name}.{tag}[{field.name}]" field.type v result
    return result ++ Array.replicate (types.width ty - (arm.width + 1)) (.word 0)
  let word ← bindWord types fn.path site name ty value
  return inputs.push (.word word)

def ValueEntry.bind (fn : ValueEntry) (types : TypeEnv) (args : Array Json) : Except String (List InputLane) := do
  unless args.size == fn.params.size do
    inputError fn.path fn.name.toSite (inputArityError fn.name.text (fn.params.toList.map Prod.fst) args.size)
  let mut inputs := #[]
  for (name,ty) in fn.params, v in args do
    inputs ← appendInput types fn name ty v inputs
  return inputs.toList

/-- Read the active value from a checked export's word lanes. A sibling
    follows the whole layout, including any unused outcome payload lanes. -/
partial def observeValue (types : TypeEnv) (ty : Ty) (words : Array Int)
    (offset : Nat := 0) : Except String Json := do
  let read := fun (f : Layout.Field) => observeValue types f.type words (offset + f.offset)
  if types.isRecord ty then
    let fields ← (Layout.recordFields types ty).mapM fun f => do return (f.name, ← read f)
    return json fields.toList
  if types.isOutcome ty then
    let tag := words[offset]!.toNat
    let some item := (types.alternatives ty)[tag]? | throw s!"invalid {ty.spelling} tag from Core"
    let arm := Layout.caseLayout types tag item
    return json [("tag",toJson arm.tag),("payload",.arr (← arm.fields.mapM read))]
  observeWord types ty words[offset]!.toNat

def ValueEntry.observe (fn : ValueEntry) (types : TypeEnv) (out : Compiler.HostCall.Observation) :
    Except String Json := do
  let result ← if out.ok then do
    let value ← observeValue types fn.result out.words
    pure (json [("status","ok"),("value",value)])
  else pure (json [("status","trap")])
  if out.regions.isEmpty then return result
  return result.setObjVal! "mutableBytes" (toJson out.regions)

def ValueEntry.run (fn : ValueEntry) (types : TypeEnv) (p : Core.Checked) (symbol : String)
    (inputs : List InputLane) : Except String Json := do
  let abi ← inputResult fn.path fn.name.toSite (Compiler.HostCall.prepareWith p symbol inputs InputLane.prepare)
  fn.observe types (← abi.observeReference p symbol)

end Vive.Surface.Driver
