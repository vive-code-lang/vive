-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

structure Effects extends CallPolicies where
  byteBankWrites : Std.HashMap String (List Nat)
  withoutErr : Std.HashSet String

def Effects.ofChecked (p : Checked) : Result Effects := do
  let instances ← p.methodInstances
  return ⟨← p.callPolicies instances, ← BankEffects.byteBankWrites p p.proceduresByName (fun _ => true), p.withoutErr⟩

/-- The entry editor and site trials report the same permissions. An open
    type can acquire a thread-affine provider when instantiated. -/
def Effects.permissions (e : Effects) (q : CheckedProc) (types : List Ty) :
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

def Effects.report (e : Effects) (q : CheckedProc) (types : List Ty) : Value :=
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

def callInfo (p : Checked) (e : Effects) (target : CheckedProc) (types : List Ty)
    (actuals : List String) : List (String × Value) :=
  let d := target.decl
  let pairs := d.args.zip actuals
  let label := slotDisplay ∘ d.hostLabel
  let actualName := fun n => ((pairs.find? (·.1.name == n)).map Prod.snd).getD n
  let reader : ScalarInputs.Reader p := {}
  let mapping := d.withExitMasks pairs.length fun ok err =>
    reader.withInputs target fun readOnly => pairs.mapIdx fun i (formal,actual) =>
      let from_ := declaredOrigin formal actualName
      let scalar := if formal.live && formal.ty.isScalar then some (readOnly i) else none
      object [("formal",encode (label formal.name)),("actual",encode actual),("origin",encode from_),
        ("scalarReadOnly",encode scalar),
        ("entry",encode formal.live),("ok",encode (ok formal.name)),
        ("err",encode (err formal.name))]
  [("procedure",encode d.name),("sourceName",encode d.sourceName),("types",encode (types.map Ty.spelling)),
   ("bindings",encode mapping),("effects",e.report target types)]

def callAt (p : Checked) (e : Effects) (q : CheckedProc) (pc : Nat) : Option Value := do
  let .step (.call name types args windows) yes no := q.code[pc]! | none
  let target ← p.findProc? name
  let slots := (ValueInputs.bodyScope q.decl).slots.toArray
  return object <| callInfo p e target types (args.map fun i => slots[i]!.name) ++ [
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
def sites (p : Checked) (q : CheckedProc) (e : Effects) (pcs : List Nat) :
    Result (List Site) := do
  let body := ValueInputs.bodyScope q.decl
  let states ← Check.flowStates p.declarations body q.code e.withoutErr
  let protocol ← Capabilities.states p e.faults.names q
  return pcs.map fun pc =>
    let held : Option IR.Grants := protocol[pc]?.map fun c => ⟨c.1.2,c.2.1,c.2.2⟩
    ⟨pc,body,states[pc]!,held,q.unwindAt pc⟩

/-- Execution state shared by point inspection and full typed-hole reports. -/
def Site.stateFields (site : Site) (records : List Record) : List (String × Value) :=
  [("reachable",encode site.live.isSome),("slots",encode (site.live.map (frame records site.body))),
   ("owners",encode (site.owners.map fun i => site.body.slots[i]!.name)),
   ("heldGrants",encode (site.held.map grantWords))]

def siteReports (p : Checked) (q : CheckedProc) (e : Effects) (pcs : List Nat) :
    Result (List Value) := do
  let snapshots ← sites p q e pcs
  let targets := p.proceduresByName
  return snapshots.map fun site =>
    let pc := site.pc
    let s := Requirements.select targets e.faults q.code[pc]! pc
    let passed := s.bind fun use => use.transferred <|> use.conditional.map Prod.snd
    let unwind := passed.map fun xs => (site.owners.filter (!xs.contains ·)).map fun i => site.body.slots[i]!.name
    let obligations := s.toList.flatMap (Requirements.Site.uses q p)
    let line := q.decl.body[pc]!
    object <| [("pc",encode pc),("location",encode line.location),("instruction",encode line.words)] ++
      site.stateFields p.records ++ [("unwindOnFault",encode unwind),
      ("obligations",encode (obligations.map (Declarations.requirement true))),
      ("call",encode (callAt p e q pc))]

end Vive.Compiler.Inspect
