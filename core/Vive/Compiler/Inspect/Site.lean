-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.AdmissionInstances
import Vive.Core.CallEffects.Permissions
import Vive.Core.Check.Capabilities
import Vive.Core.Check.Flow
import Vive.Core.Declarations.Encoding
import Vive.Core.Declarations.Linked
import Vive.Core.HostEntry.Carrier
import Vive.Core.IR.ExitMasks
import Vive.Core.Instantiation
import Vive.Core.Requirements.Sites
import Vive.Core.ScalarInputs
import Vive.Std.GrantSyntax

/-! Replay slot and grant transfers in a checked procedure. Editor completion
    uses the live state directly. Inspection also renders calls and obligations. -/
namespace Vive.Compiler.Inspect

open Core
open JsonOutput (Value encode object)
open Vive.Std.GrantSyntax (grantWords)

structure Effects (p : Checked) extends CallPolicies where
  byteBankWrites : Std.HashMap String (List Nat)
  withoutErr : Std.HashSet String
  targets : Std.HashMap String CheckedProc
  scalars : ScalarInputs.Reader p
  arenas : Thunk (Option StorageInputs.Arenas)

def Effects.ofChecked (p : Checked) : Result (Effects p) := do
  let instances ← p.methodInstances
  let policies ← p.callPolicies instances
  let targets := p.proceduresByName
  let writes ← BankEffects.byteBankWrites p targets (fun _ => true)
  let reader : ScalarInputs.Reader p := {context := ⟨.indexed p (Thunk.pure targets),rfl⟩}
  return ⟨policies, writes, p.withoutErr, targets, reader, deferredIndex fun _ => p.arenaReads?⟩

/-- The entry editor and site trials report the same permissions. An open
    type can acquire a thread-affine provider when instantiated. -/
def Effects.permissions (e : Effects p) (q : CheckedProc) (types : List Ty) :
    List (String × Option Bool) :=
  let permission := fun (r : CallRestrictions) =>
    if r.external types then some false else match r.callEffect q.decl.name types with
    | .safe => if types.all TypeGrowth.isGround then some true else none
    | .excluded => some false
    | .conditional => none
  let fault := match e.faults.callEffect q.decl.name types with
    | .safe => some false | .excluded => some true | .conditional => none
  [("mayFault", fault), ("workerSafe", permission e.workers), ("isolated", permission e.isolation)]

def grantReport (q : CheckedProc) : Value :=
  let c := q.decl.capabilities
  object [("entry",encode (grantWords c.entry)), ("ok",encode (grantWords c.yes)),
          ("err",encode (grantWords c.no))]

def Effects.report (e : Effects p) (q : CheckedProc) (types : List Ty) : Value :=
  object <| ((e.permissions q types).map fun (n,v) => (n,encode v)) ++
    [("deadlockFree",encode q.decl.deadlockFree),
    ("providerEffect",encode (q.decl.providerEffect.map (·.effect))),
    ("byteBankWrites",encode (e.byteBankWrites.getD q.decl.name [])),
    ("withoutRefusal", encode (e.withoutErr.contains q.decl.name)),
    ("grants", grantReport q)]

private def origin (roots : LoanOrigin String (Option LoanField)) : Value :=
  let kind := match roots with | .exact .. => "exact" | .alternatives .. => "any" | .product .. => "pair"
  let field := match roots with | .exact _ (some (.member i)) => some i | _ => none
  object [("kind", encode kind), ("parents", encode roots.roots), ("field", encode field)]

private def declaredOrigin (slot : Slot) (name : String → String := id) : Option Value :=
  slot.origins.map fun roots => origin (Id.run (roots.mapM (pure ∘ name) (fun _ => none)))

/-- Anonymous output storage has a physical key and no authored name. -/
def slotDisplay (name : String) : String :=
  if name == SourceSlots.anonymousResult then "" else name

private def frame (records : List Record) (d : Proc) (states : Check.Live) : List Value := Id.run do
  let slots := d.slots.toArray
  let name := fun i : Nat => slots[i]!.name
  let argCount := d.args.length
  let mut held := Array.replicate slots.size ([] : List String)
  for i in [:states.size] do
    for parent in states[i]!.parents do held := held.modify parent (name i :: ·)
  let label := slotDisplay ∘ d.hostLabel
  return d.withExitMasks argCount fun ok err => states.toList.mapIdx fun i s =>
    let slot := slots[i]!
    let state := match s with
      | .vacant => "vacant" | .maybeScalar => "maybe" | .partitioned .. => "partitioned" | _ => "live"
    let access := if slot.ty.isExclusiveView then "exclusive" else if slot.ty.isBorrowed then "shared"
      else if slot.ty.owns then "owned" else "scalar"
    let dependency := match s with
      | .loan roots => origin (roots.map name)
      | .child root first => object [("kind", encode "child"), ("parents", encode [name root]), ("first", encode (name first))]
      | .partitioned roots _ => object [("kind", encode "partitioned"), ("parents", encode (roots.map name))]
      | _ => .null
    let requiresLive := fun (mask : String → Bool) =>
      if i < argCount then encode (mask slot.name)
      else if slot.canForget || slot.byteSource.isSome then .null else encode false
    let permission := fun (k : Requirements.Property) => (k.name,encode (k.parameters records slot.ty))
    let place := slot.placeHome.map fun (parent,field) =>
      object [("parent",encode (name parent)),("field",encode field)]
    let formal := (slot.binding.map FormalBinding.name).getD slot.name
    object [("name", encode slot.name), ("sourceName", encode (label formal)),
      ("type", encode slot.ty.spelling), ("state", encode state), ("access", encode access),
      ("origin", dependency), ("declaredOrigin", encode (declaredOrigin slot)),
      ("place", encode place), ("heldBy", encode held[i]!.reverse),
      ("typePermissions", object ([.duplicate, .forget, .dispose, .mobile, .sharedElement].map permission)),
      ("requiredLive", object [("ok", requiresLive ok),("err", requiresLive err)])]

/-- Follow input positions even when the caller supplies editable places
    and the checked graph needs no preservation certificate. -/
private def selectedInputs (e : Effects p) (target : CheckedProc) (types : List Ty)
    (use : {g : Checked} → ScalarInputs.Reader g → CheckedProc → α) : Option α := do
  guard (!types.isEmpty || (target.code.any (· matches .step (.call ..) ..) &&
    p.procs.any (!·.decl.params.isEmpty)))
  let site := ProcInstance.mk target.decl.name types
  let typed := e.scalars.fixedForReads site
  let chosen ← if typed then (p.selectMethod site).toOption else
    some (AdmissionInstances.callTarget p.methods (.ofList []) site true)
  let q ← if target.decl.name == chosen.name then some target else e.targets[chosen.name]?
  -- A leaf keeps its instruction footprints. Local loan types determine
  -- whether the worker can write through borrowed storage.
  if typed && !q.code.any (· matches .step (.call ..) ..) then
    let bindings := q.decl.params.zip chosen.types
    let subst := fun (s : Slot) => {s with ty := s.ty.subst bindings}
    let leaf := {q with decl := {q.decl with args := q.decl.args.map subst, locals := q.decl.locals.map subst}}
    let inputs : ScalarInputs.Reader {p with procs := [leaf], methods := []} := {}
    return use inputs leaf
  let instances := fun roots : List ProcInstance =>
    p.indexedInstances e.targets (p.methodReader roots.length) roots
  -- With fixed callees, even an open worker can head a concrete call
  -- graph. An empty substitution keeps its own declaration symbolic.
  let fixed := typed || ((e.scalars.context.val.specializations chosen.name).isEmpty &&
    q.callSites.toOption.any (List.all · (fun (_,ts) => ts.all TypeGrowth.isGround)))
  let root := if typed then chosen else {chosen with types := []}
  let direct := if fixed then (instances [root]).toOption.getD [] else []
  -- Input checks inspect every instruction. Limit dispatch to reachable
  -- instances only when they cover whole bodies. Reserve all source names.
  let procs ← direct.mapM fun i => e.targets[i.name]?
  let closed := !procs.isEmpty && procs.all fun q => q.allReachable.toOption.getD false
  let (graph,name) ← if closed then do
    let aliases := AdmissionInstances.nameInstances p direct
    let dispatch := AdmissionInstances.dispatchFor {p with procs} aliases
    let workers := (direct.zip procs).map fun (inst,q) =>
      if inst.types.isEmpty then AdmissionInstances.bindCalls dispatch [] q
        else AdmissionInstances.instantiate dispatch q inst (dispatch.names.rename inst).name
    some ({p with procs := workers}, (dispatch.names.rename chosen).name)
  else do
    let bindings := target.decl.params.zip types
    let eligible := ScalarInputs.instanceInput (.ofChecked p) (!p.methods.isEmpty)
    let reads := target.decl.args.zipIdx.filterMap fun (arg,i) =>
      if arg.live && eligible (arg.ty.subst bindings) then some (site,i) else none
    let roots := p.methodRoots ++ if typed then [chosen] else []
    let extra := e.scalars.readVisits.roots reads
    -- An unused selection can be missing for one input while another
    -- has a complete preservation path.
    let all ← (instances (roots ++ extra)).toOption <|>
      (instances (roots ++ extra.filter fun i => (instances [i]).isOk)).toOption
    let (graph,aliases,_) ← (AdmissionInstances.prepare p all (p.procs.map (·.decl))).toOption
    some (graph,(((all.zip aliases).lookup chosen).getD chosen).name)
  let selected : ScalarInputs.Reader graph := {}
  let worker ← selected.context.val.find? name
  return use selected worker

def Effects.preservesStorage (e : Effects p) (target : CheckedProc) (types : List Ty)
    (places : List (Ty × Nat)) : Bool := Id.run do
  let check := fun {g : Checked} (r : ScalarInputs.Reader g) (q : CheckedProc) =>
    let storage := r.context.val
    let writes := StorageInputs.candidates storage q
    places.all fun (ty,k) => !ty.owns || (StorageInputs.review storage q k writes).isNone
  -- A loan of T may grant access to destinations only after substitution.
  -- Check the worker's own read promises as well as the borrowed actuals.
  let arena := fun (ty : Ty) => ty.owns && e.arenas.get.any (·.contains ty)
  if types.any arena || places.any (arena ·.1) then
    let result := selectedInputs e target types fun {g} r q =>
      check r q && (ScalarInputs.checkRequiredReadOnly g).isOk
    if let some ok := result then return ok
  if places.isEmpty || check e.scalars target then return true
  if p.methods.isEmpty then return false
  -- Only dispatch to another body can avoid a write in this one.
  let redirects := (e.scalars.context.val.methods.get.read.lookup target.decl.name).isSome ||
    target.code.any (· matches .step (.call ..) ..)
  return redirects && (selectedInputs e target types fun r q => check r q).getD false

/-- A receiver binding is fixed when no exact override can take precedence. -/
def Effects.implementation? (e : Effects p) (q : CheckedProc) (types : List Ty) : Option ProcInstance := do
  guard q.decl.isMethod
  let choices ← e.scalars.context.val.methods.get.read.lookup q.decl.name
  guard (types.all TypeGrowth.isGround || !choices.mayOverride types)
  ((choices.choose types ProcedureBindings.receiverTarget?).resolve ⟨q.decl.name,types⟩).toOption

/-- Prepare one scalar permission query for a call trial and its report. -/
structure ScalarReads where
  allowed : Nat → Bool

def Effects.selectedReads (e : Effects p) (target : CheckedProc) (types : List Ty) :=
  deferredIndex fun _ =>
    let selected := selectedInputs e target types fun r q => r.withInputs q ScalarReads.mk
    selected.getD (e.scalars.withInputs target ScalarReads.mk)

def callInfo (e : Effects p) (target : CheckedProc) (types : List Ty)
    (actuals : List String) (impl := e.implementation? target types)
    (selected := e.selectedReads target types) : List (String × Value) :=
  let d := target.decl
  let pairs := d.args.zip actuals
  let bindings := d.params.zip types
  let label := slotDisplay ∘ d.hostLabel
  let actualName := fun n => ((pairs.find? (·.1.name == n)).map Prod.snd).getD n
  let mapping := d.withExitMasks pairs.length fun ok err =>
    pairs.mapIdx fun i (formal,actual) =>
      let from_ := declaredOrigin formal actualName
      let ty := if formal.ty matches .var _ then formal.ty.subst bindings else formal.ty
      let scalar := if formal.live && ty.isScalar then some (selected.get.allowed i) else none
      object [("formal",encode (label formal.name)),("actual",encode actual),("origin",encode from_),
        ("scalarReadOnly",encode scalar),
        ("entry",encode formal.live),("ok",encode (ok formal.name)),
        ("err",encode (err formal.name))]
  let implementation := if !d.isMethod then [] else
    [("implementation",impl.elim .null fun inst =>
      object [("procedure",encode inst.name),("types",encode (inst.types.map Ty.spelling))])]
  implementation ++
    [("procedure",encode d.name),("sourceName",encode d.sourceName),("types",encode (types.map Ty.spelling)),
     ("bindings",encode mapping),("effects",e.report target types)]

def callAt (p : Checked) (e : Effects p) (q : CheckedProc) (pc : Nat) : Option Value := do
  let .step (.call name types args windows) yes no := q.code[pc]! | none
  let target ← e.targets[name]?
  let slots := (ValueInputs.bodyScope q.decl).slots.toArray
  let fields := callInfo e target types (args.map fun i => slots[i]!.name)
  return object <| fields ++ [
    ("requiresIsolation",encode q.decl.body[pc]!.isolatedCall),
    ("permits",encode (q.decl.body[pc]!.effectLimit.map (·.map Core.Effects.Permit.spelling))),
    ("ok",encode yes),("err",encode no),("preflight",if windows.isEmpty then .null else encode no)]

structure Site where
  pc : Nat
  body : Proc
  live : Option Check.Live
  held : Option IR.Grants
  owners : List Nat

/-- Replay the procedure once for all selected sites, including unfinished branches. -/
def sites (p : Checked) (q : CheckedProc) (e : Effects p) (pcs : List Nat) :
    Result (List Site) := do
  let body := ValueInputs.bodyScope q.decl
  let states ← Check.flowStates p.declarations body q.code e.withoutErr
  let protocol ← Capabilities.states p e.faults.blocked q
  return pcs.map fun pc =>
    let held : Option IR.Grants := protocol[pc]?.map fun c => ⟨c.1.2,c.2.1,c.2.2⟩
    ⟨pc,body,states[pc]!,held,q.unwindAt pc⟩

/-- Execution state shared by point inspection and full typed-hole reports. -/
def Site.stateFields (site : Site) (records : List Record) : List (String × Value) :=
  [("reachable",encode site.live.isSome),("slots",encode (site.live.map (frame records site.body))),
   ("owners",encode (site.owners.map fun i => site.body.slots[i]!.name)),
   ("heldGrants",encode (site.held.map grantWords))]

def siteReports (p : Checked) (q : CheckedProc) (e : Effects p) (pcs : List Nat) :
    Result (List Value) := do
  let snapshots ← sites p q e pcs
  return snapshots.map fun site =>
    let pc := site.pc
    let s := Requirements.select e.targets e.faults q.code[pc]! pc
    let passed := s.bind fun use => use.transferred <|> use.conditional.map Prod.snd
    let unwind := passed.map fun xs => (site.owners.filter (!xs.contains ·)).map fun i => site.body.slots[i]!.name
    let obligations := s.toList.flatMap (Requirements.Site.uses q p)
    let line := q.decl.body[pc]!
    object <| [("pc",encode pc),("location",encode line.location),("instruction",encode line.words)] ++
      site.stateFields p.records ++ [("unwindOnFault",encode unwind),
      ("obligations",encode (obligations.map (Declarations.requirement true))),
      ("call",encode (callAt p e q pc))]

end Vive.Compiler.Inspect
