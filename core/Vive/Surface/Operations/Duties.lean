-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Errors
import Vive.Surface.Operations.Provider
import Vive.Surface.Types

namespace Vive.Surface.Operations

structure DutyInputs where
  root : String
  duty : String
  deriving Inhabited

/-- An outputless terminal consumes one opaque duty and retains its exact input view.
    Nominal associations are shared by checking calls and laying out authored bodies. -/
structure Duties where
  carriers : Std.HashMap String Core.Ty := {}
  plans : Std.HashMap String Provider.CallPlan := {}
  roots : Std.HashMap String String := {}
  units : Std.HashMap String DutyInputs := {}
  deriving Inhabited

private def rawType (env : TypeEnv) : Ty → Option String
  | .named n => if env.resources[n]? == some none then some n else none
  | _ => none

private def constant (env : TypeEnv) (t : Ty) : Except String Nat := do
  let some d := env.domain t | throw "an outputless terminal needs singleton Result payloads"
  unless d.lower == d.upper do throw "an outputless terminal needs singleton Result payloads"
  return (d.lower % (2^64)).toNat

private def associate (duties : Duties) (kind : String) (ty : Core.Ty) : Except String Duties := do
  if let some old := duties.carriers[kind]? then
    unless old == ty do throw s!"{kind} has conflicting checked Core representations"
  return {duties with carriers := duties.carriers.insert kind ty}

private def bindTerminal (env : TypeEnv) (catalog : Provider.Catalog) (d : Decl)
    (fn : FunctionDecl) (sig : FunctionType) (duties : Duties) : Except String Duties := do
  let .result ok err := sig.result | throw "a pending terminal needs a private named Result prototype"
  unless !d.isPublic && (fn.body matches .signature) do throw "a pending terminal needs a private named Result prototype"
  let s ← project catalog ((d.name.text.splitOn ".").getLastD d.name.text)
  let p ← catalog.findProcedure s.target
  let some root := p.formals.find? (·.name == s.root) | throw "missing retained root"
  let [duty] := p.formals.filter (·.loanFrom.isSome) | throw "a terminal needs one dependent duty"
  unless p.formals.length == 2 && duty.entry && !duty.ok && !duty.err && sig.params.size == 2 do
    throw "a terminal needs one retained view and one duty consumed on both exits"
  let coreFormals := p.formals.toArray
  let mut slots := #[]
  let mut rootType := ""
  let mut dutyType := ""
  for ((name,t),mode) in sig.params.zip sig.modes do
    let some i := coreFormals.findIdx? (·.name == name) | throw s!"unknown Core terminal parameter '{name}'"
    let some kind := rawType env t | throw "declare private view and duty contracts"
    if name == root.name && mode == .view then rootType := kind
    else if name == duty.name && mode == .take then dutyType := kind
    else throw "declare an explicit view of the root and take the dependent duty"
    slots := slots.push i
  unless !rootType.isEmpty && !dutyType.isEmpty && rootType != dutyType do throw "root and duty require distinct private contracts"
  if let some old := duties.roots[dutyType]? then
    unless old == rootType do throw "a duty cannot change its declared view contract"
  let duties ← associate (← associate duties rootType root.ty) dutyType duty.ty
  let plan : Provider.CallPlan := {
    callee := p.name
    formals := coreFormals
    inputs := slots
    ok := {singleton := some (← constant env ok)}
    err := {singleton := some (← constant env err)} }
  return {duties with plans := duties.plans.insert d.name.text plan, roots := duties.roots.insert dutyType rootType}

def dutyInputs (env : TypeEnv) (sig : FunctionType) : Option DutyInputs := do
  guard (sig.params.size == 2)
  let #[root] := (sig.params.zip sig.modes).filter (fun ((_,t),m) => m == .view && (rawType env t).isSome) | none
  let #[duty] := (sig.params.zip sig.modes).filter (fun ((_,t),m) => m == .take && (rawType env t).isSome) | none
  return ⟨root.1.1,duty.1.1⟩

def prepareDuties (catalog : Option Provider.Catalog) (sources : Array (String × ParsedModule))
    (env : TypeEnv) : Except String Duties := do
  unless env.resources.toList.any (fun (n,f) => f.isNone && !env.residents.contains n) do return {}
  let (path,m) := sources[0]!
  let some catalog := catalog | Provider.required path m.name.toSite "a pending duty requires a checked Core terminal"
  let mut duties : Duties := {}
  for (path,m) in sources do
    for d in m.declarations do
      -- A registered resident already has a successfully checked acquisition
      -- or operation plan; ordinary raw-role refusals do not apply to it.
      if env.residents.contains d.name.text then continue
      if d.isPublic && (d.value matches .resource none) then
        failAt path d.name.toSite "S_OPERATION" "view and duty declarations must be private"
      let .function f := d.value | continue
      unless f.body matches .signature | .provider .. do continue
      let some sig := env.signatures[d.name.text]? | continue
      unless sig.params.any (fun (_,t) => (rawType env t).isSome) do continue
      match bindTerminal env catalog d f sig duties with
      | .error why => failAt path d.name.toSite "S_OPERATION" why
      | .ok next => duties := next
  for (path,m) in sources do
    for d in m.declarations do
      if env.residents.contains d.name.text then continue
      if env.resources[d.name.text]? == some none && !duties.carriers.contains d.name.text then
        failAt path d.name.toSite "S_OPERATION" s!"{d.name.text}: every duty or view needs an exact checked terminal binding"
      let .function f := d.value | continue
      unless f.body matches .statements .. do continue
      let some sig := env.signatures[d.name.text]? | continue
      unless sig.params.any (fun (_,t) => (rawType env t).isSome) do continue
      let some input := dutyInputs env sig | failAt path d.name.toSite "S_OPERATION" "a private typed unit requires one explicit view and its take duty"
      let params := Std.HashMap.ofList sig.params.toList
      unless !d.isPublic && (duties.roots[(params.get! input.duty).spelling]? == some (params.get! input.root).spelling) do
        failAt path d.name.toSite "S_OPERATION" "the duty requires its original private view"
      duties := {duties with units := duties.units.insert d.name.text input}
  return duties

end Vive.Surface.Operations
