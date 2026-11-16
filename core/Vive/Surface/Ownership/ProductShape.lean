-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Carriers
import Vive.Surface.Provider.Prepare

namespace Vive.Surface.Ownership.Product

structure Metadata where
  name : String
  ty : Ty
  leaves : Array String
  bounds : Option NumericDomain
  deriving Inhabited

structure Shape where
  fields : Array (String × Ty)
  metadata : Array Metadata
  physical : Array String
  terminal : String
  call : Provider.CallPlan
  deriving Inhabited

private partial def leafTypes (env : TypeEnv) (isLocal : String → Bool) (t : Ty) : Except String (Array String) := do
  unless t == .named "Bool" || isLocal t.spelling do throw "owned metadata requires a local declared contract"
  if env.isScalar t then return #[t.spelling]
  let children := env.fields t
  if children.isEmpty then throw "owned metadata requires nonempty copyable records or scalar fields"
  return (← children.mapM (fun (_,ty) => leafTypes env isLocal ty)).flatten

/-- S-RECORD-012 uses the checked physical call, including its independent exit
    projections. A Source Result with singleton types need not have singleton Core
    exits: a provider may also write a physical output holding that value. -/
def shape (env : TypeEnv) (plans : Provider.Plans) (isLocal : String → Bool)
    (fields : Array (String × Ty)) : Except String Shape := do
  let some (_,owner) := fields[0]? | throw "owned product requires an owner"
  unless isLocal owner.spelling && env.hosts.isEmpty do throw "expected a standalone ordinary owner"
  let some (some terminal) := env.resources[owner.spelling]? | throw "expected an ordinary resource with a finalizer"
  let some call := plans[terminal]? | throw "expected a checked provider finalizer"
  let #[f] := call.formals | throw "product finalizer requires a single buffer port"
  unless f.ty == .buf .word && f.entry && !f.ok && !f.err && !Provider.hasLoan f &&
      call.inputs == #[0] && call.ok.singleton.isSome && call.err.singleton.isSome do
    throw "product finalizer must consume its word buffer on both singleton exits"
  let metadata ← (fields.extract 1 fields.size).mapM fun (name,ty) => do
    let leaves ← leafTypes env isLocal ty
    let bounds := if ty == .named "Bool" then some ⟨0,1⟩ else env.domain ty
    return ({name,ty,leaves,bounds} : Metadata)
  let physical := fields.flatMap fun (_,t) => carriers env t
  unless physical.size ≤ 5 do throw "owned metadata requires at most four flattened words"
  return ⟨fields,metadata,physical,terminal,call⟩

/-- Check all declared owning records, including unreachable declarations.
    Module resolution has already made each field's Source type unambiguous. -/
def admit (env : TypeEnv) (plans : Provider.Plans) (units : Array (String × ParsedModule)) : Except String Unit := do
  for (path,m) in units do
    let localNames := Std.HashSet.ofList (m.declarations.toList.map (·.name.text))
    for d in m.declarations do
      let .record _ := d.value | continue
      let fields := env.fields (.named d.name.text)
      unless fields.any (fun f => env.isResource f.2) do continue
      if d.isPublic then failAt path d.name.toSite "S_VISIBILITY" "owned products require private visibility"
      match shape env plans localNames.contains fields with
      | .ok _ => pure ()
      | .error msg => failAt path d.name.toSite "S_UNSUPPORTED" msg

end Vive.Surface.Ownership.Product
