-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Analysis.Membership
import Vive.Core.CallEnvironment
import Vive.Core.CallEffects.Permissions
import Vive.Core.Optimize.Inputs
import Vive.Core.TypeLabel
import Vive.Core.ScalarInputs
import Vive.Core.Foreign.Grants
import Vive.Identifier
import Vive.Source.Targets
import Vive.Compiler.Package.Dependencies
import Vive.Core.StorageInputs.Permissions

namespace Vive.Compiler.Package
open Core
open Core.Naming (workerPrefix typeLabel)

/-- A plain nominal descriptor contributes its declaring origin. Frame
    every other descriptor with its field count so nested declarations
    retain their own host, allocator and disposer identities. -/
def identityGroup (fields : List String) : List String :=
  let plain := match fields with | [name] => !name.startsWith "!" | _ => false
  if plain then fields else ("!" ++ toString fields.length) :: fields

def nominalIdentities (records : List Record) : Ty → List String
  | .named n ts =>
    let record := records.find? (·.name == n)
    let provider := (record.bind (·.hostBinding)).toList.flatMap fun h =>
      [h.typeIdentity,h.dropSymbol,toString h.size,toString h.alignment]
    let pool := (record.bind (·.allocator)).toList.flatMap fun a => [a.allocate, a.release]
    let dispose := (record.bind (·.disposer)).toList
    identityGroup ((record.map (·.origin)).toList ++ provider ++ pool ++ dispose) ++ ts.flatMap (fun ty => nominalIdentities records ty)
  | .array _ t | .view _ t | .destinations t | .destination t | .cell t | .buf t | .slots t | .slice t | .compact t | .ref t => nominalIdentities records t
  | _ => []
termination_by t => sizeOf t

def typeComponents (records : List Record) (t : Ty) := typeLabel t :: nominalIdentities records t

def workerSymbol (records : List Record) (p : CheckedProc) (i : ProcInstance) (providers : List String := []) :=
  let types := i.types.flatMap (typeComponents records)
  workerPrefix ++ Identifier.sequence (p.decl.linkageOrigin.getD p.decl.origin :: i.name :: (types ++ providers))

/-- Direct method bindings and selected callees of a typed worker. -/
def providerSite (p : Checked) (methods : MethodReader) (procedures : Std.HashMap String CheckedProc)
    (symbols : Std.HashMap ProcInstance String) (source : ProcInstance × String) :
    Result (Dependencies.Row (List String)) := do
  let (i,name) := source
  let calls ← procedures[i.name]!.calleesAt i.types
  let (callees,own) ← calls.foldlM (init := ([],[])) fun (callees,own) call => do
    let chosen ← methods.selectMethod call
    let own := if call == chosen then own else workerSymbol p.records procedures[chosen.name]! chosen :: own
    return (symbols[chosen]! :: callees,own)
  return ⟨name,callees,Analysis.unique own⟩

/-- Bindings selected by an instance participate in its linkage identity,
    including selections forwarded by another generic. The common case
    without overridable procedures never walks this graph. -/
def selectedProviders (p : Checked) (named : List (ProcInstance × String)) :
    Result (Std.HashMap String (List String)) := do
  if p.methods.isEmpty then return {}
  let procedures := p.proceduresByName
  let symbols := Std.HashMap.ofList named
  Dependencies.names.analyzeM named (providerSite p (p.methodReader named.length) procedures symbols)

/-- On ordinary bodies, retained scalars already have a closed forwarding
    certificate. Linked workers must also grant those reads. -/
def scalarPermissions (p : Checked) (q : CheckedProc) (retained : List Nat := [])
    (reader : ScalarInputs.Reader p := {}) : List Nat :=
  let certified := if p.methods.isEmpty && q.decl.nativeLeaf.isNone then retained else []
  Analysis.withMembers q.decl.args.length certified fun kept =>
  reader.withInputs q fun allowed =>
    Analysis.Indexed.filterMap q.decl.args fun i s =>
      if s.live && s.ty.isScalar && ((kept i && reader.context.val.grants.get) || allowed i) then some i else none

def calls (q : CheckedProc) := (q.callSites.toOption.getD []).map Prod.fst

def callTypes? (q : CheckedProc) : Option (List (List Ty)) := do
  let sites ← q.callSites.toOption
  guard (sites.any fun s => !s.2.isEmpty)
  return sites.map Prod.snd

/-- A closed dispatch may already have replaced the target in the checked
    instruction. Its lowered row carries the original resolved operands. -/
def selectedMethod? (q : CheckedProc) (methods : MethodTable) (pc : Nat) (target : String) :
    Option (String × List Ty) := do
  let line ← q.decl.body[pc]?
  let args ← line.resolvedCall
  let key ← (Source.Targets.ofInstruction line.content).head?
  guard (key != target && (methods.lookup key).isSome)
  return (key,args)

/-- Associate each authority role with its index among reachable calls. -/
def methodSites? (q : CheckedProc) (methods : MethodTable) : Option (List (Nat × String × List Ty)) := do
  guard (!methods.isEmpty && q.decl.nativeLeaf.isNone)
  let slots ← (q.filterMapReachable fun ins pc => do
    let .step (.call target ..) .. := ins | none
    return selectedMethod? q methods pc target).toOption
  let sites := slots.zipIdx.filterMap fun (role?,j) => role?.map (j,·)
  if sites.isEmpty then none else some sites

export Core.CallEnvironment (instructionFlag providerFlags localFlags)

/-- A calling convention includes requirements of all nested calls. -/
def environment (p : Checked) : Std.HashMap String Nat :=
  let drops := DropEffects.index p.records
  let flags := Dependencies.flags.analyze p.procs fun q => ⟨q.decl.name,calls q,CallEnvironment.workerFlags drops q⟩
  if !p.procs.any (·.decl.foreignMode.establishesDefault) then flags else
    let strict := Dependencies.flags.analyze p.procs fun q =>
      ⟨q.decl.name,CallEnvironment.entryCallees q,localFlags q &&& 2⟩
    p.procs.foldl (fun answer q =>
      let n := q.decl.name
      let b := answer.getD n 0
      if b.testBit 1 && !(strict.getD n 0).testBit 1 then answer.insert n (b ^^^ 2) else answer) flags

abbrev StorageLookup := Option (List Ty → Result (List (Record × StorageProvider)))

def storageTypes? (d : Proc) : Option (List Ty) := do
  guard !d.params.isEmpty
  let types := (d.slots.map (·.ty)).filter (Ty.anyTerm (· matches .var _))
  guard !types.isEmpty
  let args := d.args.map (·.ty)
  return types.eraseDups.filter (!args.contains ·)

def grantSite (policies : StorageLookup) (q : CheckedProc) : Result (Dependencies.Row (List String)) := do
  let storage ← policies.elim (pure []) fun selected => selected (q.decl.slots.map (·.ty))
  let targets := storage.filterMap (·.2.callee?)
  return ⟨q.decl.name,calls q ++ targets,Analysis.unique (q.providerGrants ++ StorageProvider.hostOrigins storage)⟩

abbrev StorageUses := Std.HashMap String (List String × List (String × Bool))

/-- Preserve cleanup callees and native hooks, including those used only by
    local slots in a worker whose body will be omitted from the archive. -/
def storageUses (p graph : Checked) : Result StorageUses := do
  let some select := StorageProvider.required? p.records | return {}
  let mut uses : StorageUses := {}
  let ordered := fun (hooks : List (String × Bool)) =>
    hooks.mergeSort (fun a b => if a.1 == b.1 then a.2 || !b.2 else a.1 ≤ b.1)
  for q in graph.procs do
    let storage ← select (q.decl.slots.map (·.ty))
    if storage.isEmpty then continue
    let targets := (storage.filterMap (·.2.callee?)).eraseDups
    let hooks := storage.filterMap fun (r,s) =>
      if s.callee?.isSome then none else some (StorageProvider.key r.name s)
    uses := uses.insert q.decl.name (targets,ordered hooks)
  -- Closed instances can allocate slots absent from the authored frame.
  -- Carry their hooks back to the caller that selected the application.
  let written := p.proceduresByName
  let closed := fun n => !written.contains n
  unless uses.keys.any closed do return uses
  let selected := Dependencies.names.analyze graph.procs fun q =>
    let n := q.decl.name
    ⟨n,(calls q).filter closed,if closed n && uses.contains n then [n] else []⟩
  for (n,children) in selected do
    if closed n then continue
    let sites := (n :: children).filterMap (uses[·]?)
    uses := uses.insert n ((sites.flatMap Prod.fst).eraseDups,ordered (sites.flatMap Prod.snd).eraseDups)
  return uses

def StorageUses.routes (uses : StorageUses) (routes : List (String × String × List String)) :=
  if uses.isEmpty then routes else
    routes.map fun (n,body,children) => (n,body,children ++ (uses.getD body ([],[])).1)

/-- An ABI exposes a set of provider grants. Its serialized order
    is independent of root traversal and dependency order. -/
def orderedGrants (names : List String) := names.mergeSort.eraseReps

def canonicalGrants (w : LinkedWorker) := {w with grants := orderedGrants w.grants}

/-- Host trust follows each reachable foreign/assembly provider into opaque packages. -/
def originGrants (p : Checked) : Result (Std.HashMap String (List String)) :=
  let policies := StorageProvider.required? p.records
  Dependencies.names.analyzeM p.procs (grantSite policies)

/-- Facts shared by every worker in a checked graph. Placement can keep an
    otherwise observable bank private to a closed host. -/
structure WorkerABIs (graph : Checked) where
  byName : Std.HashMap String CheckedProc
  inputs : InputPlan
  flags : Std.HashMap String Nat
  grants : Std.HashMap String (List String)
  policies : CallPolicies
  banked : String → Bool
  bankWrites : Std.HashMap String (List Nat)
  reader : StorageInputs.Reader graph := {}

/-- Admission publishes the source worker's symbol and resource effects.
    Placement names a concrete worker at an object boundary. -/
def WorkerABIs.entry (a : WorkerABIs graph) (name symbol : String)
    (resourceFlow : Option Effects.Flow := none) : LinkedWorker :=
  let bits := a.flags.getD name 0
  let retained := a.inputs.getD name []
  let worker := a.byName[name]!
  { symbol, retained, resourceFlow
    readOnly := scalarPermissions graph worker retained a.reader.forwarding
    ownerReads := StorageInputs.permissions a.reader worker
    withoutDestinations := StorageInputs.requirements worker a.reader.loans
    conditionalReads? := a.reader.reviews.get[name]?
    mayFault := a.policies.faults.blocked.contains name
    banks := a.banked name, byteBankWrites := a.bankWrites.getD name []
    fp := bits.testBit 1, clobbersFP := bits.testBit 4, parallel := bits.testBit 2
    workerSafe := !a.policies.workers.blocked.contains name
    isolated := !a.policies.isolation.blocked.contains name
    grants := orderedGrants (a.grants.getD name []) }

end Vive.Compiler.Package
