-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.NameIndex
import Vive.Identifier.Fresh
import Vive.Core.SSA.Build
import Vive.Core.Instantiation.MethodIndex
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth.Variables

/-! The source checker normally propagates a generic body's resource, worker
    and scalar-input requirements to its callers. With an exact binding, an
    invocation forwarded through another generic can have different duties.
    Give each reachable instantiation its own name in the admission graph.
    The original abstract bodies still check every open call in a library. -/
namespace Vive.Core.AdmissionInstances

private abbrev Names := List (ProcInstance × String)
abbrev Aliases := Analysis.Associations ProcInstance String

def freshName (used : Std.HashSet String) (name : String) : String :=
  Identifier.fresh used.inner '\'' name

theorem freshName_unused (used : Std.HashSet String) (name : String) :
    freshName used name ∉ used :=
  Identifier.fresh_unused used.inner '\'' name

def nameInstances (p : Checked) (instances : List ProcInstance) : Names := Id.run do
  let mut used := p.procs.foldl (init := ({} : Std.HashSet String)) fun names proc => names.insert proc.decl.name
  let mut named := []
  for inst in instances do
    unless inst.types.isEmpty do
      let name := freshName used inst.spelling
      used := used.insert name
      named := (inst, name) :: named
  return named.reverse

/-- Preserve each unknown argument once, in order of first use.
    A loan through a substituted slot still depends on these parameters. -/
def freeParams (types : List Ty) : List String :=
  if types.all TypeGrowth.isGround then [] else
    (types.flatMap fun t => (TypeGrowth.variables t).map Prod.fst).eraseDups

def freeTypes (types : List Ty) := (freeParams types).map Ty.var

@[simp] theorem freeTypes_ground {types : List Ty} (concrete : types.all TypeGrowth.isGround) :
    freeTypes types = [] := by simp [freeTypes,freeParams,concrete]

/-- A known receiver can fix the default or a receiver
    family even while later type arguments remain open. -/
def fixedChoice (lookup : String → Option ProcedureBindings) (call : ProcInstance) (byReceiver := true) : Bool :=
  call.types.all TypeGrowth.isGround ||
    ((!byReceiver || !(call.types.head?.any (· matches .var _))) &&
      !(lookup call.name).any (·.mayOverride call.types))

/-- Permuting lexical variables leaves the same parameterized instance.
    Pass the original operands to its alias in order of first use. -/
def canonical (inst : ProcInstance) : ProcInstance :=
  let vars := freeParams inst.types
  let sorted := (List.range vars.length).map toString
  if vars.isEmpty then inst else
    {inst with types := TypeBindings.substTuple inst.types (vars.zip (sorted.map Ty.var))}

/-- Preserve each explicitly issued worker. If an open invocation only
    changes variable names, reuse the first alias for that pattern. -/
def Aliases.index (xs : Names) : Aliases :=
  let issued := Analysis.Associations.ofList xs
  let patterns := deferredIndex fun _ =>
    Analysis.Associations.ofList (xs.map fun (inst,n) => (canonical inst,n))
  ⟨fun inst => (issued.lookup inst).orElse fun _ =>
    if inst.types.all TypeGrowth.isGround then none else patterns.get.lookup (canonical inst)⟩

theorem Aliases.index_exact {xs : Names} (hit : xs.lookup i = some n) : (index xs).lookup i = some n := by
  simp [index,Analysis.Associations.ofList,hit,Option.orElse]

/-- Fixed arguments are already substituted in the alias. -/
def Aliases.rename (named : Aliases) (inst : ProcInstance) : ProcInstance :=
  (named.lookup inst).elim inst fun name => ⟨name,freeTypes inst.types⟩

def callTarget (methods : MethodTable) (named : Aliases) (inst : ProcInstance) (symbolic : Bool)
    (choice := methods.choice) : ProcInstance :=
  let receiver := if symbolic then ProcedureBindings.fixedReceiver? else ProcedureBindings.receiverTarget?
  match choice inst receiver with
  | .exact target => ⟨target,[]⟩
  | .forward target => named.rename target
  | .original =>
    -- A direct call can hit an override even when a receiver enters
    -- this exact default body through an alias.
    let worker := named.rename inst
    if symbolic && worker.name != inst.name && !fixedChoice methods.direct.lookup inst false
    then inst else worker
  | .missing => named.rename inst

def calls (methods : MethodTable) (named : Aliases) (bindings : List (String × Ty))
    (ins : Instr) (symbolic := false) (choice := methods.choice) : Instr := match ins with
  | .step (.call callee types args windows) yes no =>
    let target := callTarget methods named (.ofCall callee types bindings) symbolic choice
    .step (.call target.name target.types args windows) yes no
  | ins => ins

structure Dispatch where
  methods : MethodTable
  names : Aliases
  signatures : SSA.Signatures
  index : MethodIndex methods

/-- All bodies in the safety graph see the same checked declarations, including
    callbacks from other packages. Each instance has its concrete formal types.
    Keep the alias index outside the loop that renames visited instances. -/
@[noinline] def dispatchFor (p : Checked) (named : Names) : Dispatch := Id.run do
  let source := p.proceduresByName
  let mut sigs := SSA.signatures (p.procs.map (·.decl))
  for (inst, symbol) in named do
    if let some q := source[inst.name]? then
      let bindings := q.decl.params.zip inst.types
      sigs := sigs.insert symbol (SSA.signature q.decl (·.subst bindings))
  return ⟨p.methods, .index named, sigs, p.methods.index named.length⟩

@[inline] def Dispatch.target (d : Dispatch) (symbolic : Bool) (inst : ProcInstance) :=
  callTarget d.methods d.names inst symbolic d.index.read.choice

def Dispatch.keeps (d : Dispatch) (previous : SSA.Signatures) (bindings : List (String × Ty))
    (symbolic sameTarget : Bool) : Instr → Bool
  | .step (.call name types ..) .. =>
    let requested := ProcInstance.mk name types
    let selected := d.target symbolic (.ofCall name types bindings)
    (!sameTarget || decide (requested = selected)) && decide (previous[name]? = d.signatures[selected.name]?)
  | .step (.bank .cleanup) .. => bindings.isEmpty
  | _ => true

def Dispatch.redirect (d : Dispatch) (bindings : List (String × Ty)) (symbolic : Bool) (s : SSA.Site) : SSA.Site :=
  match s.instruction with
  | .step (.call name ts args windows) yes no =>
    let t := d.target symbolic (.ofCall name ts bindings)
    {s with instruction := .step (.call t.name t.types args windows) yes no}
  | _ => s

/-- Substituting types preserves equal slot types at each allocated read.
    Rebuild when a selected call changes effects or a concrete bank cleanup
    can clear additional words or owners. -/
def bindCalls (dispatch : Dispatch) (bindings : List (String × Ty)) (p : CheckedProc) : CheckedProc :=
  let g := p.graph
  let symbolic := !p.decl.params.isEmpty
  let graph := if p.code.all (dispatch.keeps g.calls bindings symbolic (sameTarget := true)) then
    g.withCalls dispatch.signatures
  else if p.code.all (dispatch.keeps g.calls bindings symbolic (sameTarget := false)) then
    SSA.Graph.ofSites (g.sites.map (dispatch.redirect bindings symbolic)) g.heads g.parameters g.values dispatch.signatures g.fixedInputs
  else
    let code := p.code.map fun ins =>
      calls dispatch.methods dispatch.names bindings ins symbolic dispatch.index.read.choice
    SSA.build p.decl code dispatch.signatures
  let callback := p.decl.callback.map fun (name,types) =>
    let actual := ProcInstance.ofCall name types bindings
    let target := dispatch.target symbolic actual
    (target.name,target.types)
  {p with graph, selectedCallback? := callback}

/-- The exact slots, unwind masks and instructions checked for a named generic instance. -/
def instantiate (dispatch : Dispatch) (proc : CheckedProc)
    (inst : ProcInstance) (symbol : String) : CheckedProc :=
  let d := proc.decl
  let bindings := d.params.zip inst.types
  let concrete := fun (slot : Slot) => {slot with ty := slot.ty.subst bindings}
  let params := freeParams inst.types
  let decl := {d with
    name := symbol, params
    body := if params.isEmpty then d.body else d.body.map fun row =>
      match row.content, row.resolvedCall with
      | .text (op :: _), some [ty] =>
        if (Source.LayoutQuery.fromOp? op).isSome then
          {row with resolvedCall := some [ty.subst bindings]}
        else row
      | _, _ => row
    bounds := d.bounds.filterMap fun (bound,n) =>
      match bindings.lookup n with
      | some (.var v) => some (bound,v)
      | _ => none
    -- Competing exact bindings are handled at the request. Only a
    -- variable receiver can introduce a new implementation later.
    policyDefault := d.policyDefault && inst.types.head?.any (· matches .var _)
    args := d.args.map concrete, locals := d.locals.map concrete}
  let implicitForgets := proc.implicitForgets.map fun (pc, ty) => (pc, ty.subst bindings)
  let issued := bindCalls dispatch bindings {proc with decl, implicitForgets}
  {issued with decl.callback := issued.selectedCallback?}

/-- Keep each generic body paired with its original declaration. -/
abbrev bodyIndex (p : Checked) (sources : List Proc) :=
  Analysis.NameIndex.first (·.1.decl.name) (p.procs.zip sources)

def view (dispatch : Dispatch) (bodies : Analysis.NameIndex (Option (CheckedProc × Proc)))
    (row : ProcInstance × String) : Result (CheckedProc × Proc) := do
  let (inst,symbol) := row
  let some (proc,source) := bodies.get inst.name
    | throw s!"unknown procedure '{inst.name}'"
  return (instantiate dispatch proc inst symbol,source)

/-- A fixed receiver can redirect an open call in a library that
    needs no aliases. A binding alone need not rebuild any bodies. -/
private def hasReceiverCalls (p : Checked) : Bool :=
  p.methods.any (fun (_,b) => !b.receivers.isEmpty || !b.families.isEmpty) &&
    let choices := (p.methods.index p.procs.length).read
    p.procs.any fun q => q.code.any fun ins => match ins with
      | .step (.call n ts ..) .. => !ts.isEmpty &&
          (choices.choice ⟨n,ts⟩ ProcedureBindings.fixedReceiver? matches .forward _)
      | _ => false

/-- Only the three interprocedural safety checks consume these views. Slots,
    source locations, control flow and unwind masks come from the checked body.
    Execution and native lowering continue to use the original program. -/
def prepare (p : Checked) (instances : List ProcInstance) (sources : List Proc) :
    Result (Checked × List ProcInstance × List Proc) := do
  let named := nameInstances p instances
  if named.isEmpty && !hasReceiverCalls p then return (p, instances, sources)
  let dispatch := dispatchFor p named
  let bodies := bodyIndex p sources
  let additional ← named.mapM (view dispatch bodies)
  let original := p.procs.map (bindCalls dispatch [])
  let (procs, origins) := additional.unzip
  let concrete := instances.map dispatch.names.rename
  return ({p with procs := original ++ procs}, concrete, sources ++ origins)

end Vive.Core.AdmissionInstances
