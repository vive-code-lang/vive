-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.InputArity
import Vive.Source.Signature
import Vive.Source.Targets
import Vive.Source.PathLiteral
import Vive.Identifier.Fresh
import Vive.Surface.Frame.Family.Private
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
  document : Thunk (String × Array Lean.Json)
  selection : Option Lean.Json := none

def Product.text (p : Product) : String := p.document.get.1
def Product.mapping (p : Product) : Array Lean.Json := p.document.get.2

def nameOf (d : Declaration) := d.procedure.get!.name
def callsOf (d : Declaration) := d.body.foldl (init := #[]) fun a l => a ++ (Source.Targets.names l.words).toArray

/-- The unnamed result uses a compiler-only place in memory. Give it a
    fresh physical name in the header and every instruction of the text. -/
private def resultName? (d : Declaration) : Option String := do
  let proc ← d.procedure
  guard (proc.frame.ok.fields.contains Frame.anonymousResult)
  let locals := (leadingLocals d.body 0 []).1
  let occupied := Std.HashSet.ofList (slotNames proc.frame locals)
  return Identifier.fresh occupied.inner '_' "result"

private def renderWords (result? : Option String) (words : List String) : String :=
  let words := match result? with
    | none => words
    | some result => words.map fun w =>
      (w.dropPrefix? Frame.anonymousResult).elim w (fun suffix => result ++ suffix.toString)
  String.intercalate " " words

private def renderHeader (name : Option String) (d : Declaration) : String := Id.run do
  let words := match d.header.words with
    | "import" :: path :: tail => "import" :: PathLiteral.render path :: tail
    | other => other
  let some proc := d.procedure | return renderWords name words
  let (pre,rest) := words.span (· != "(")
  let "(" :: rest := rest | return renderWords name words
  let (args,tail) := rest.span (· != ")")
  let left := if pre.getLast? == some proc.name then "(" else " ("
  return renderWords name pre ++ left ++ renderWords name args ++ ") " ++ renderWords name tail.tail

private def document (declarations : Array Declaration) (sourceFiles : Bool) :
    String × Array Lean.Json := Id.run do
  let mut text : Array String := #[]
  let mut mapping := #[]
  for d in declarations do
    let name := resultName? d
    text := text.push (renderHeader name d)
    for ln in d.body do
      let (mark,op) := Source.statement ln.words
      let indent := if mark.isSome then "" else "  "
      text := text.push (indent ++ renderWords name ln.words)
      if !op.isEmpty && op.head? != some "locals" then
        let row := [("core_line",Lean.toJson text.size),("line",Lean.toJson ln.number),("column",Lean.toJson ln.column)]
        mapping := mapping.push (Lean.Json.mkObj (row ++ (if sourceFiles then ln.file.toList else []).map fun f => ("source",Lean.toJson f)))
    let kind := d.words.headD ""
    if ["proc","frame","table","asm"].contains kind || (kind != "static" && !d.body.isEmpty) then
      text := text.push "end"
  return (String.intercalate "\n" (text.push "").toList,mapping)

/-- Executing a closed product needs only the declarations. Text and source
    positions share one traversal when a reader or an importer requests them. -/
def render (entry : String) (declarations : Array Declaration) (selection : Option Lean.Json := none)
    (sourceFiles := true) : Product :=
  ⟨entry,declarations,Thunk.mk fun _ => document declarations sourceFiles,selection⟩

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

/-- Build the scalar executable entry for an already-checked callable frame. -/
def wordMain (target : String) (root : Declaration) (args : Array UInt64) : Except String Declaration := do
  let site := root.header
  let formals := root.procedure.get!.frame.formals
  let incoming := formals.filter (·.live)
  let outgoing := formals.filter (!·.live)
  let error := fun code msg => failAt (site.file.getD "<source>") (Site.atPosition site.number site.column) code msg
  unless incoming.all (·.type == some "word") && outgoing.length == 1 && outgoing.head!.type == some "word" do
    error "S_UNSUPPORTED" "standalone execution requires scalar word boundaries"
  unless incoming.length == args.size do
    error "S_INPUT" (inputArityError root.procedure.get!.name (incoming.map (·.name)) args.size)
  let signature := Signature.words ["result?:word"] ["=","result"] ["="]
  let frame ← Signature.parse signature
  let names := args.mapIdx fun i _ => s!"a{i}"
  let mut body : Array Line := #[]
  if !names.isEmpty then body := body.push {site with content := "locals" :: names.toList.map (· ++ ":word")}
  for (n,v) in names.zip args do body := body.push {site with content := ["set",n,toString v]}
  let actuals := (incoming.zip names.toList).foldl (init := ({} : Std.HashMap String String)) fun a (f,n) => a.insert f.name n
  let call := formals.map fun f => actuals.getD f.name "result"
  body := body.push {site with content := ["call",target] ++ call ++ ["else","refused"]}
  body := body.push {site with content := ["return","ok"]}
  body := body.push {site with content := ["refused:","return","err"]}
  return {
    header := {site with content := ["proc","main"] ++ signature}
    body
    procedure := some ⟨"main",frame,false⟩ }

/-- Bind scalar inputs once through the same exported ABI and refusal continuation
    as a native caller. The driver validates source-level JSON values and nominal types. -/
def bindWords (input : Input) (args : Array UInt64) : Except String Product := do
  let g ← buildGraph input
  if input.imported.contains "main" then
    throw "Standalone execution needs 'main'. Rename the provider's 'main' or make it private."
  let mut internal := "_surface_bound"
  while input.reserved.contains internal do internal := internal ++ "_"
  let exported ← g.callable input .inline (some internal)
  let main ← wordMain internal g.root args
  let ds := exported.declarations.map fun d =>
    if d.procedure.any (·.name == internal) then {d with header := {d.header with content := "private"::d.words}} else d
  return render "main" (ds.push main) none input.sourceFiles

end Vive.Surface.Export
