-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Lake.Config.Glob

/-! Inventory logical declarations in the built libraries and recheck
    their dependencies, including the ones imported from the toolchain.
    Module initializers are unnecessary for reading kernel declarations. -/
namespace ViveAudit

open Lean

/-- Match the Vive.* source glob built by Core. -/
def coreModules (root : System.FilePath) : IO (Array Import) := do
  let scan : StateT (Array Import) IO Unit :=
    (Lake.Glob.andSubmodules `Vive).forEachModuleIn root fun name =>
      modify (·.push {module := name})
  return (← scan.run #[]).2.qsort (fun a b => Name.lt a.module b.module)

/-- Reserve the pinned prelude names in the inspected environment.
    Import declarations as data, without loading project extensions. -/
def load (modules : Array Import) : IO Environment :=
  importModules (#[{module := `Init}] ++ modules) {}

structure Inventory where
  modules : Array String := #[]
  declarations : Nat := 0
  theorems : Array String := #[]
  deriving ToJson

structure Report where
  core : Inventory
  spec : Inventory
  axioms : Array String
  replayed : Nat

private def Inventory.record (i : Inventory) (decl : ConstantInfo) (named : Bool) : Inventory :=
  { i with declarations := i.declarations + 1
           theorems := if decl.isTheorem && named then i.theorems.push decl.name.toString else i.theorems }

/-- Kernel replay consumes a complete mutual inductive block, even when
    the original term mentions only one of its types. Nested recursor
    rules may call auxiliary recursors outside the original signature. -/
private def references (c : ConstantInfo) : NameSet := Id.run do
  let mut names := c.getUsedConstantsAsSet
  match c with
  | .inductInfo i => for n in i.all do names := names.insert n
  | .recInfo recursor =>
    for rule in recursor.rules do names := names ++ rule.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return names

private structure Dependencies where
  visited : Std.HashSet Name := {}
  axioms : Array Name := #[]

private def Dependencies.add (state : Dependencies) (env : Kernel.Environment) (root name : Name) :
    IO (Dependencies × ConstantInfo) := do
  let some info := env.find? name | throw <| IO.userError s!"{root} uses missing declaration {name}"
  let mut axioms := state.axioms
  if info matches .axiomInfo _ then
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throw <| IO.userError s!"{root} depends on unexpected axiom {name}"
    axioms := axioms.push name
  return ({visited := state.visited.insert name, axioms},info)

/-- Each selected declaration is already a root. Only dependencies outside
    that set need a transitive walk. Each pair retains a source root for diagnostics. -/
private def externalReferences (roots : Std.HashSet Name) (batch : Array ConstantInfo) : Array (Name × Name) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out := #[]
  for info in batch do
    for ref in references info do
      unless roots.contains ref || seen.contains ref do
        seen := seen.insert ref
        out := out.push (info.name,ref)
  return out

private def collect (env : Kernel.Environment) (state : Dependencies) (root name : Name) : IO Dependencies := do
  let mut pending := [name]
  let mut next := state
  repeat
    let name :: rest := pending | break
    pending := rest
    if next.visited.contains name then continue
    let (updated,info) ← next.add env root name
    next := updated
    for ref in references info do pending := ref :: pending
  return next

deriving instance BEq for InductiveVal, QuotKind, QuotVal, ConstantInfo

/-- The kernel regenerates the constructors and recursors of each inductive.
    Inspect its own environment so the comparison includes auxiliary recursors
    of nested types. Lean 4.19's elaborator lookup omits some of these. -/
private def recheck (env : Environment) (constants : Array ConstantInfo) : IO Unit := do
  let mut newConstants := {}
  let mut remaining : NameSet := {}
  for ci in constants do
    newConstants := newConstants.insert ci.name ci
    remaining := remaining.insert ci.name
  let job := Environment.Replay.replayConstants remaining
  let (_,done) ← (job.run {newConstants}).run {env,remaining}
  let kernel := done.env.toKernelEnv
  for ci in constants do
    unless kernel.find? ci.name == some ci do
      throw <| IO.userError s!"kernel reconstructed a different declaration for {ci.name}"

private structure Group where
  name : Name
  constants : Array ConstantInfo

/-- Form layers of independent modules in import order. A generated lemma
    may occur twice, so users of its second copy also depend on the layer
    of the first copy (the one selected by Lean's module loader). -/
private def layers (env : Environment) (needed : Std.HashSet Name) : Array (Array Group) := Id.run do
  let mut batches := #[]
  let mut before : Std.HashMap Name Nat := {}
  let mut selected : Std.HashMap Name Nat := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    let mut layer := data.imports.foldl (fun n imp => max n (before.getD imp.module 0)) 0
    let mut constants := #[]
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial || !needed.contains ci.name then continue
      if let some depth := selected[ci.name]? then layer := max depth layer
      else constants := constants.push ci
    if constants.isEmpty then
      before := before.insert name layer
    else
      for ci in constants do selected := selected.insert ci.name (layer+1)
      before := before.insert name (layer+1)
      if layer == batches.size then batches := batches.push #[]
      batches := batches.modify layer (·.push {name,constants})
  return batches

private def Group.data (g : Group) : ModuleData :=
  { constants := g.constants, constNames := g.constants.map ConstantInfo.name
    extraConstNames := #[], entries := #[], imports := #[] }

/-- Layer zero starts in an empty kernel. Each later job sees exactly
    the declarations of earlier layers. Every job must reproduce its
    input declarations under kernel checking before the audit succeeds.
    The prefix loader uses the quotient rules once Quot is present. -/
private def replay (env : Environment) (needed : Std.HashSet Name) : IO Nat := do
  let mut previous : ImportState := {}
  let mut imports : Array Import := #[]
  let mut jobs := #[]
  let mut count := 0
  for batch in layers env needed do
    let seed ← finalizeImport previous imports {} 0 false false
    for group in batch do
      jobs := jobs.push (← IO.asTask (recheck seed group.constants))
      previous := {previous with
        moduleNames := previous.moduleNames.push group.name
        moduleData := previous.moduleData.push group.data}
      if group.constants.any (·.name == `Quot) then imports := #[{module := group.name}]
      count := count + group.constants.size
  for job in jobs do IO.ofExcept job.get
  return count

inductive Scope where
  | core
  | spec
  | both
  deriving BEq

/-- Scan every logical declaration owned by the selected modules, including
    private helpers, and the public Vive names in other Core imports. Keep
    the axiom scan for generated partial implementations as well. Their
    opaque logical counterparts are the declarations sent to the kernel. -/
def inspectModules (env : Environment) (scope : Scope) : IO Report := do
  let withCore := scope != .spec
  let withSpec := scope != .core
  let mut core : Inventory := {}
  let mut spec : Inventory := {}
  let kernel := env.toKernelEnv
  let mut state : Dependencies := {}
  let mut batches := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    let isCore := withCore && (`Vive).isPrefixOf m
    let isSpec := withSpec && (`ViveProofs).isPrefixOf m
    if isCore then core := {core with modules := core.modules.push (m.toString (escape := false))}
    if isSpec then spec := {spec with modules := spec.modules.push (m.toString (escape := false))}
    let mut batch := #[]
    for decl in data.constants do
      let publicCore := withCore && !isSpec && (`Vive).isPrefixOf decl.name
      unless isCore || isSpec || publicCore do continue
      let fromSource := isSpec && (declRangeExt.find? env decl.name).isSome
      if decl.isUnsafe then
        if fromSource then throw <| IO.userError s!"unsafe specification declaration {decl.name}"
        continue
      if isCore || publicCore then
        let first := (env.getModuleIdxFor? decl.name).any (env.header.moduleNames[·]! == m)
        if first then core := core.record decl publicCore
      if isSpec then spec := spec.record decl fromSource
      unless state.visited.contains decl.name do
        let (updated,info) ← state.add kernel decl.name decl.name
        state := updated
        batch := batch.push info
    unless batch.isEmpty do batches := batches.push batch
  let roots := state.visited
  let jobs := batches.map fun batch => Task.spawn fun _ => externalReferences roots batch
  for job in jobs do
    for (root,name) in job.get do state ← collect kernel state root name
  let replayed ← replay env state.visited
  return {core,spec,replayed,axioms := state.axioms.map (·.toString)}

/-- Complete projects must also expose named theorems in each requested library. -/
def inspect (env : Environment) (scope : Scope) : IO Report := do
  let r ← inspectModules env scope
  if scope != .spec && r.core.theorems.isEmpty then throw <| IO.userError "no Vive theorems imported"
  if scope != .core && r.spec.theorems.isEmpty then throw <| IO.userError "no specification theorems imported"
  return r

end ViveAudit
