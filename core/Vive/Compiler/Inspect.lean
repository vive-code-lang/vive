-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.DebugInfo
import Vive.Core.Declarations.Projection

/-! Point queries use the same slot and grant transfers as admission. Candidate
    lines are checked in separate copies of the captured import closure. -/
namespace Vive.Compiler.Inspect

open Core
open JsonOutput (Value encode object)

def usage := "vive inspect FILE PROCEDURE (PC | line:N) [--try LINE]..."

def trials? : List String → Option (List String)
  | [] => some []
  | "--try" :: line :: more => (trials? more).map (line :: ·)
  | _ => none

def declarations (p : Checked) : Program :=
  { records := p.records, procs := p.procs.map (·.decl) }

private def grants (g : IR.Grants) : List String :=
  (if g.ends.tx then ["@tx"] else []) ++ (if g.ends.rx then ["@rx"] else []) ++
  g.publication.toList.map (fun p => "@pub:" ++ match p with
    | .root => "root" | .writer => "writer" | .reader => "reader"
    | .granted => "granted" | .observed => "observed") ++
  g.transaction.toList.map (fun t => "@txn:" ++ match t with
    | .empty => "empty" | .settled => "settled"
    | .live .fresh => "fresh" | .live .uncertain => "uncertain"
    | .live .committed => "committed" | .live .abandoned => "abandoned")

structure Effects where
  faults : CallRestrictions
  workers : CallRestrictions
  isolation : CallRestrictions
  byteBankWrites : Std.HashMap String (List Nat)
  withoutErr : Std.HashSet String

def Effects.ofChecked (p : Checked) : Result Effects := do
  let instances ← p.methodInstances
  return ⟨← p.callRestrictions instances .noFault, ← p.callRestrictions instances .concurrent,
          ← p.callRestrictions instances .isolated, ← BankEffects.byteBankWrites p p.proceduresByName (fun _ => true), p.withoutErr⟩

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

def Effects.report (e : Effects) (q : CheckedProc) (types : List Ty) : Value :=
  let c := q.decl.capabilities
  object <| ((e.permissions q types).map fun (n,v) => (n,encode v)) ++
    [("deadlockFree",encode q.decl.deadlockFree),
    ("providerEffect",encode (q.decl.providerEffect.map (·.effect))),
    ("byteBankWrites",encode (e.byteBankWrites.getD q.decl.name [])),
    ("withoutRefusal", encode (e.withoutErr.contains q.decl.name)),
    ("grants", object [("entry", encode (grants c.entry)), ("ok", encode (grants c.yes)),
                       ("err", encode (grants c.no))])]

private def origin (roots : LoanOrigin String (Option Nat)) : Value :=
  let kind := match roots with | .exact .. => "exact" | .alternatives .. => "any" | .product .. => "pair"
  let field := match roots with | .exact _ f => f | _ => none
  object [("kind", encode kind), ("parents", encode roots.roots), ("field", encode field)]

private def declaredOrigin (slot : Slot) (name : String → String := id) : Option Value :=
  slot.origins.map fun roots => origin (Id.run (roots.mapM (pure ∘ name) (fun _ => none)))

private def frame (p : Program) (d : Proc) (states : Check.Live) : List Value := Id.run do
  let slots := d.slots.toArray
  let name := fun i : Nat => slots[i]!.name
  let mut held := Array.replicate slots.size ([] : List String)
  for (s,i) in states.toList.zipIdx do
    for parent in s.parents do held := held.modify parent (name i :: ·)
  return states.toList.zipIdx.map fun (s,i) =>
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
    let requiresLive := fun ok =>
      if i < d.args.length then encode (d.liveOnExit ok slot)
      else if slot.canForget || slot.byteSource.isSome then .null else encode false
    let permission := fun (k : Requirements.Property) => (k.name,encode (k.parameters p.records slot.ty))
    let place := slot.placeHome.map fun (parent,field) =>
      object [("parent",encode (name parent)),("field",encode field)]
    object [("name", encode slot.name), ("sourceName", encode ((d.sourceSlots.lookup slot.name).getD slot.name)),
      ("type", encode slot.ty.spelling), ("state", encode state), ("access", encode access),
      ("origin", dependency), ("declaredOrigin", encode (declaredOrigin slot)),
      ("place", encode place), ("heldBy", encode held[i]!.reverse),
      ("typePermissions", object ([.duplicate, .forget, .dispose, .mobile, .sharedElement].map permission)),
      ("requiredLive", object [("ok", requiresLive true),("err", requiresLive false)])]

def callInfo (p : Checked) (e : Effects) (target : CheckedProc) (types : List Ty)
    (actuals : List String) : List (String × Value) :=
  let d := target.decl
  let bindings := (d.args.map (·.name)).zip actuals
  let mapping := (d.args.zip actuals).zipIdx.map fun ((formal,actual),i) =>
    let from_ := declaredOrigin formal (fun n => (bindings.lookup n).getD n)
    let readOnly := if formal.live && formal.ty.isScalar then
      some (ScalarInputs.acceptsReadOnly p target i) else none
    object [("formal",encode formal.name),("actual",encode actual),("origin",encode from_),
      ("scalarReadOnly",encode readOnly),
      ("entry",encode formal.live),("ok",encode (d.liveOnExit true formal)),
      ("err",encode (d.liveOnExit false formal))]
  [("procedure",encode d.name),("types",encode (types.map Ty.spelling)),
   ("bindings",encode mapping),("effects",e.report target types)]

private def callAt (p : Checked) (e : Effects) (q : CheckedProc) (pc : Nat) : Option Value := do
  let .step (.call name types args windows) yes no := q.code[pc]! | none
  let target ← p.findProc? name
  let slots := (ValueInputs.bodyScope q.decl).slots.toArray
  return object <| callInfo p e target types (args.map fun i => slots[i]!.name) ++ [
    ("requiresIsolation",encode q.decl.body[pc]!.isolatedCall),
    ("permits",encode (q.decl.body[pc]!.effectLimit.map (·.map Core.Effects.Permit.spelling))),
    ("ok",encode yes),("err",encode no),("preflight",if windows.isEmpty then .null else encode no)]

private def select (q : CheckedProc) (selector : String) : Result (List Nat) := do
  if let some pc := selector.toNat? then
    if pc < q.code.size then return [pc]
    throw s!"no PC {pc} in '{q.decl.name}'"
  if let ["line",n] := selector.splitOn ":" then
    if let some number := n.toNat? then
      let loc := s!"{q.decl.origin}:{number}"
      let pcs := (List.range q.code.size).filter (q.decl.body[·]!.location == loc)
      unless pcs.isEmpty do return pcs
      throw s!"no instruction in '{q.decl.name}' at {loc}"
  throw "expected a zero-based PC or line:N"

structure Site where
  live : Option Check.Live
  held : Option IR.Grants
  report : Value

/-- Replay the procedure once for all selected sites, including unfinished branches. -/
def sites (p : Checked) (q : CheckedProc) (e : Effects) (pcs : List Nat) :
    Result (List Site) := do
  let source := declarations p
  let body := ValueInputs.bodyScope q.decl
  let states ← Check.flowStates source body q.code e.withoutErr
  let protocol ← Capabilities.states p e.faults.names q
  let targets := p.proceduresByName
  let name := fun i : Nat => body.slots[i]!.name
  return pcs.map fun pc =>
    let held : Option IR.Grants := protocol[pc]?.map fun c => ⟨c.1.2,c.2.1,c.2.2⟩
    let s := Requirements.select targets e.faults q.code[pc]! pc
    let owners := q.unwindAt pc
    let passed := s.bind fun site => site.transferred <|> site.conditional.map Prod.snd
    let unwind := passed.map fun xs => (owners.filter (!xs.contains ·)).map name
    let obligations := s.toList.flatMap (Requirements.Site.uses q p)
    let line := q.decl.body[pc]!
    ⟨states[pc]!,held,object [("pc",encode pc),("location",encode line.location),("instruction",encode line.words),
      ("reachable",encode states[pc]!.isSome),("slots",encode (states[pc]!.map (frame source body))),
      ("owners",encode (owners.map name)),("heldGrants",encode (held.map grants)),("unwindOnFault",encode unwind),
      ("obligations",encode (obligations.map (Declarations.requirement true))),
      ("call",encode (callAt p e q pc))]⟩

def replaceLine (sources : Source.Texts) (loc replacement : String) : Result (String × String) := do
  if replacement.contains '\n' then throw "expected one replacement line"
  let some (path,n) := sourceLine? loc | throw s!"no authored line at {loc}"
  let some text := sources.lookup path | throw s!"no captured source for {loc}"
  let lines := (text.splitOn "\n").toArray
  let some original := lines[n-1]? | throw s!"no authored line at {loc}"
  let indent := original.takeWhile Char.isWhitespace
  let changed := String.intercalate "\n" (lines.set! (n-1) (indent ++ replacement.trimLeft)).toList
  return (path,changed)

structure Point where
  procedure : String
  location : String
  fields : List (String × Value)

def Point.trial (point : Point) (replacement : String) (admission : Result Checked) : Value :=
  let result : Result (List Value) := do
    let graph ← admission
    let q ← graph.procedure point.procedure
    let effects ← Effects.ofChecked graph
    q.filterMapReachable fun _ pc =>
      if q.decl.body[pc]!.location == point.location then callAt graph effects q pc else none
  match result with
  | .ok calls => object [("line",encode replacement),("admitted",encode true),("calls",encode calls)]
  | .error reason => object [("line",encode replacement),("admitted",encode false),("reason",encode reason)]

def Point.report (point : Point) (trials : List Value) :=
  object (("trials",encode trials) :: point.fields)

def point (sources : Source.Texts) (p : Checked) (name selector : String) : Result Point := do
  let q ← p.procedure name
  let pcs ← select q selector
  let e ← Effects.ofChecked p
  let sites := (← sites p q e pcs).map (·.report)
  let loc := q.decl.body[pcs.head!]!.location
  let line := (sourceLine? loc).bind fun (file,n) =>
    (sources.lookup file).bind fun src => (src.splitOn "\n")[n-1]?
  return ⟨name,loc,[("procedure",encode name),("sourceName",encode q.decl.sourceName),
    ("location",encode loc),("source",encode line),("effects",e.report q (q.decl.params.map Ty.var)),
    ("sites",encode sites)]⟩

def atSite (files : Source.Files) (p : Checked) (name selector : String)
    (trials : List String) : Result Value := do
  let sources := files.sourceTexts
  let site ← point sources p name selector
  let admit := fun line => do
    let (path,changed) ← replaceLine sources site.location line
    let texts := files.texts.map fun (f,t) => (f, if f == path then changed else t)
    let input : Source.Files := {texts, dependencies := files.dependencies, lexicalTexts := files.lexicalTexts.insert path changed}
    fromFiles (← input.restore files.surfaceCaptures.toList.toArray)
  return site.report (trials.map fun line => site.trial line (admit line))

end Vive.Compiler.Inspect
