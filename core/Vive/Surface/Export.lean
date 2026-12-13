-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.InputArity
import Vive.Core.IR.Declarations
import Vive.Std.GrantSyntax
import Vive.Source.Signature.Render
import Vive.Source.Targets
import Vive.Surface.Export.Document
import Vive.Surface.Export.Retained
import Vive.Surface.Export.Symbols
import Vive.Surface.Export.Estimate
import Lean.Data.Json.FromToJson

namespace Vive.Surface.Export
open Source

/-- The immutable call index is shared by every selected public entry in a bundle. -/
structure Index where
  declarations : Std.HashMap String Declaration := {}
  physical : CallPlan.Calls := {}
  deriving Inhabited

/-- All inputs are already elaborated. Only checked module calls are eligible for
    expansion; external providers and separately dispatched workers keep their frames. -/
structure Input where
  entry : String
  procedures : Array Declaration
  symbols : Std.HashMap String String := {}
  index : Option Index := none
  preamble : Array Declaration := #[]
  /-- All public provider symbols participate in explicit export-name checks. -/
  reserved : Std.HashSet String := {}
  /-- Public procedures of providers actually imported into the emitted unit. -/
  imported : Std.HashSet String := {}
  authored : Option (Std.HashSet String) := none
  calls : CallPlan.Calls := {}
  entryChecks : Std.HashMap String Std.Range := {}
  sourceFiles : Bool := true
  path : String := "<source>"
  deriving Inhabited

structure Product where
  entry : String
  declarations : Array Declaration
  write : Document → Document
  selection : Option Lean.Json := none

def Product.text (p : Product) : String := (p.write {}).text

def nameOf (d : Declaration) := d.procedure.get!.name
def callsOf (d : Declaration) := d.body.foldl (init := #[]) fun a l => a ++ (Source.Targets.names l.words).toArray

/-- Executing a closed product needs only the declarations. Text and source
    positions share one traversal when a reader or an importer requests them. -/
def render (entry : String) (declarations : Array Declaration) (selection : Option Lean.Json := none)
    (sourceFiles := true) : Product :=
  ⟨entry,declarations,(·.declarations declarations sourceFiles),selection⟩

structure Graph where
  decls : Std.HashMap String Declaration
  physical : CallPlan.Reachability
  source : CallPlan.Reachability
  root : Declaration
  deriving Inhabited

def indexProcedures (procedures : Array Declaration) : Index :=
  procedures.foldl (init := {}) fun i d =>
    let n := nameOf d
    ⟨i.declarations.insert n d, i.physical.insert n (callsOf d)⟩

def Input.prepare (i : Input) : Input := {i with index := some (indexProcedures i.procedures)}

def Input.frameIndex (input : Input) :=
  match input.index with
  | some ready => ready
  | none => indexProcedures input.procedures

def buildGraph (input : Input) : Except String Graph := do
  let index := input.frameIndex
  let some root := index.declarations[input.entry]? | throw s!"{input.path}:1:1: S_ENTRY: unknown entry '{input.entry}'"
  let physical := CallPlan.analyze index.physical input.entry
  let source := if input.calls.isEmpty then physical else CallPlan.analyze input.calls input.entry
  return ⟨index.declarations,physical,source,root⟩

def symbolMap (input : Input) (entry : String) (order : List String) :=
  (Symbols.number (Symbols.verbatim input.authored entry) input.imported input.entry entry order).names

/-- Estimate the frame and code duplicated by a full expansion. Reusing
    temporary words and skipping callee entry checks can reduce the actual
    cost. A large original procedure is always eligible for shared emission. -/
def fitsInline (g : Graph) := (estimates g.decls (nameOf g.root) g.physical.order).isSome

inductive Reason where
  | requested | recursive | expansionLimit | inlineLimit | withinBudget
  deriving DecidableEq

def Reason.spelling : Reason → String
  | .requested => "requested"
  | .recursive => "recursive"
  | .expansionLimit => "expansion-limit"
  | .inlineLimit => "inline-limit"
  | .withinBudget => "within-budget"

def Reason.selected : Reason → CallPlan.Mode
  | .withinBudget => .inline
  | _ => .shared

def Reason.foldLeaves (r : Reason) (mode : CallPlan.Mode) :=
  mode == .auto && (r matches .expansionLimit | .inlineLimit)

/-- Cost the expanded frame only after both call trees fit their limit. -/
def choose (g : Graph) (entry : String) (mode : CallPlan.Mode) : Reason :=
  if mode == .shared then .requested
  else if g.physical.recursive || g.source.recursive then .recursive
  else if g.source.counts.getD entry 1 > CallPlan.expansions || g.physical.counts.getD entry 1 > CallPlan.expansions then .expansionLimit
  else if !fitsInline g then .inlineLimit
  else .withinBudget

def Reason.report (r : Reason) (mode : CallPlan.Mode) (source : CallPlan.Reachability) (entry : String) :=
  if mode == .auto || r.selected != mode then some <| Lean.Json.mkObj [
    ("selected",Lean.toJson r.selected.spelling),("reason",Lean.toJson r.spelling),
    ("expansions_capped",Lean.toJson (source.counts.getD entry 1))] else none

def emissionOrder (input : Input) (g : Graph) :=
  input.entry :: (g.physical.order.toList.filter (· != input.entry)).mergeSort

def inlineCandidates (input : Input) (g : Graph) (mode : CallPlan.Mode) (foldLeaves : Bool) (order : List String) :=
  Std.HashSet.ofList (order.filter fun n => n != input.entry && input.authored.all (·.contains n) &&
    (mode == .inline || (foldLeaves && g.source.foldLeaf n && g.physical.foldLeaf n)))

def context (input : Input) (g : Graph) (mode : CallPlan.Mode) (foldLeaves : Bool)
    (order : List String) : Inlining.Context :=
  ⟨g.decls,inlineCandidates input g mode foldLeaves order,{},input.entryChecks⟩

def publish (input : Input) (named : Bool) (frames : Retained.Frames) (names : Names) (name : String) :=
  let workerOnly := frames.workers.contains name && !frames.called.contains name
  let hidden := name != input.entry && (named || workerOnly || input.authored.any (!·.contains name))
  let d := frames.bodies.get! name
  definition d names hidden (Inlining.renamed d names)

def declarations (input : Input) (entry : String) (named : Bool) (frames : Retained.Frames) (order : List String) :=
  let names := symbolMap input entry order
  order.foldl (fun ds name => ds.push (publish input named frames names name)) input.preamble

/-- Rebuild each required frame once, then assign names in declaration order. -/
def emitPlan (input : Input) (g : Graph) (entry : String) (named : Bool) (mode : CallPlan.Mode)
    (foldLeaves : Bool) : Except String (Array Declaration) := do
  let order := emissionOrder input g
  let frames ← Retained.discover (context input g mode foldLeaves order) input.entry named
  return declarations input entry named frames (order.filter frames.required.contains)

def outputName (input : Input) (g : Graph) (symbol : Option String) : Except String String :=
  let entry := symbol.getD "surface_export"
  if !Identifier.valid entry then .error "--export-name requires one ASCII identifier"
  else if (if symbol.isSome then input.reserved else input.imported).contains entry then
    .error s!"'{entry}' collides with a public Core provider procedure. Choose another --export-name."
  else if symbol.isSome && input.authored.any (!·.contains entry) && g.decls.contains entry then
    .error "--export-name collides with a generated worker"
  else .ok entry

/-- The callable frames before a client renders them or binds a main entry. -/
structure Callable where
  entry : String
  reason : Reason
  declarations : Array Declaration

def Graph.callable (g : Graph) (input : Input) (mode : CallPlan.Mode)
    (symbol : Option String) : Except String Callable := do
  let entry ← outputName input g symbol
  let reason := choose g input.entry mode
  let ds ← emitPlan input g entry symbol.isSome reason.selected (reason.foldLeaves mode)
  return ⟨entry,reason,ds⟩

def produce (input : Input) (mode : CallPlan.Mode := .inline) (symbol : Option String := none) : Except String Product := do
  let g ← buildGraph input
  let c ← g.callable input mode symbol
  return render c.entry c.declarations (c.reason.report mode g.source input.entry) input.sourceFiles

/-- A value produces one word on success. A physical worker can also
    return it on refusal and can hold different grants on each exit. -/
private def mainSignature (out : String) (physical? : Option Core.Proc) (spawn? : Option Bool) : Signature :=
  let c := (physical?.map (·.capabilities)).getD {}
  let exit : Bool → Source.Exit := fun ok =>
    let live := physical?.elim ok fun p => (if ok then p.yes else p.no).contains out
    let fields := if live then ["result"] else []
    ⟨!c.used, fields ++ Std.GrantSyntax.grantWords (if ok then c.yes else c.no)⟩
  let result := Source.Field.slot {name := "result",type := some "word",live := false}
  {entry := result :: (Std.GrantSyntax.grantWords c.entry).map .capability,
    ok := exit true, err := exit false, spawn?}

/-- A scalar boundary has one vacant word anywhere among the live inputs. -/
private structure WordLayout where
  inputs : List String
  result : String
  position : Nat

@[specialize] private def wordLayout? (slots : List α) (name : α → String) (live word : α → Bool) :
    Option WordLayout := do
  guard (slots.all word)
  let (before,rest) := slots.span live
  let result :: after := rest | none
  guard (after.all live)
  return ⟨(before ++ after).map name,name result,before.length⟩

/-- Build the scalar executable entry for an already-checked callable frame. -/
def wordMain (target : String) (root : Declaration) (args : Array UInt64)
    (physical? : Option Core.Proc := none) : Except String Declaration := do
  let site := root.header
  let proc := root.procedure.get!
  let error {α : Type} (code msg : String) : Except String α :=
    failAt (site.file.getD "<source>") (Site.atPosition site.number site.column) code msg
  let layout? := match physical? with
    | some p => wordLayout? p.args (·.name) (·.live) (fun s => s.ty == Core.Ty.word && s.brand.isNone)
    | none => wordLayout? proc.frame.formals (·.name) (·.live) (·.type == some "word")
  let some layout := layout? |
    error "S_UNSUPPORTED" "standalone execution requires scalar word boundaries"
  unless Targets.name target == target do
    error "S_UNSUPPORTED" "standalone execution requires a concrete entry. Call the generic procedure from a scalar wrapper."
  unless layout.inputs.length == args.size do
    error "S_INPUT" (inputArityError proc.name layout.inputs args.size)
  let frame := mainSignature layout.result physical? proc.frame.spawn?
  let names := args.mapIdx fun i _ => s!"a{i}"
  let mut body : Array Line := #[]
  if !names.isEmpty then body := body.push {site with content := "locals" :: names.toList.map (· ++ ":word")}
  for (n,v) in names.zip args do body := body.push {site with content := ["set",n,toString v]}
  let call := names.toList.insertIdx layout.position "result"
  body := body.push {site with content := ["call",target] ++ call ++ ["else","refused"]}
  body := body.push {site with content := ["return","ok"]}
  body := body.push {site with content := ["refused:","return","err"]}
  return {
    header := {site with content := ["proc","main"] ++ frame.render}
    body
    procedure := some ⟨"main",frame,false⟩ }

/-- A standalone wrapper owns `main` and needs a fresh name for its worker. -/
def boundName (imported : Std.HashSet String) (occupied : String → Bool)
    (stem : String) : Except String String := do
  if imported.contains "main" then
    throw "Standalone execution needs 'main'. Rename the provider's 'main' or make it private."
  let mut name := stem
  while occupied name do name := name ++ "_"
  return name

/-- Bind scalar inputs once through the same exported ABI and refusal continuation
    as a native caller. The driver validates source-level JSON values and nominal types. -/
def bindWords (input : Input) (args : Array UInt64) (mode : CallPlan.Mode := .inline) : Except String Product := do
  let g ← buildGraph input
  let internal ← boundName input.imported input.reserved.contains "_surface_bound"
  let exported ← g.callable input mode (some internal)
  let main ← wordMain internal g.root args
  let ds := exported.declarations.map fun d =>
    if d.procedure.any (·.name == internal) then {d with header := {d.header with content := "private"::d.words}} else d
  return render "main" (ds.push main) none input.sourceFiles

end Vive.Surface.Export
