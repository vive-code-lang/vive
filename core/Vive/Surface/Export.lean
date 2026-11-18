-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Surface.Export.Body
import Vive.Surface.Operations.Diagnostics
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
  /-- Provider names visible in the emitted unit constrain private helper naming. -/
  imported : Std.HashSet String := {}
  hostSchemas : Bool := false
  authored : Option (Std.HashSet String) := none
  calls : CallPlan.Calls := {}
  entryChecks : Std.HashMap String Std.Range := {}
  /-- Whole-program exclusions are descriptive; explicit strategies keep their
      existing admission. An empty list admits the current automatic profile. -/
  autoExclusions : Array String := #[]
  sourceFiles : Bool := true
  path : String := "<source>"
  deriving Inhabited

structure Product where
  entry : String
  declarations : Array Declaration
  text : String
  mapping : Array Lean.Json
  selection : Option Lean.Json := none
  deriving Inhabited

private def nameOf (d : Declaration) := d.procedure.get!.name
private def callsOf (d : Declaration) := d.body.foldl (init := #[]) fun a l => a ++ (Source.Targets.names l.words).toArray
private def errorAt (i : Input) (d : Declaration) (code message : String) :=
  s!"{d.header.file.getD i.path}:{d.header.number}:{d.header.column}: {code}: {message}"

private def budgetInfo? : String → Option (String × Nat)
  | "generated slot budget exceeded" => some ("frame-slots",CallPlan.frameSlots)
  | "generated instruction budget exceeded" => some ("instructions",CallPlan.instructions)
  | "call expansion budget exceeded" => some ("call-expansions",CallPlan.expansions)
  | "shared procedure budget exceeds 128" => some ("procedures",CallPlan.expansions)
  | "shared emitted program exceeds 8192 lines" => some ("program-lines",CallPlan.instructions)
  | _ => none

private def budget? (s : String) := (budgetInfo? s).isSome

/-- Recovery advice is presentation only: preserve the diagnostic and require an
    explicit new request. Shared lowering can also refuse; no admission is promised. -/
private def budgetError (input : Input) (root : Declaration) (mode : CallPlan.Mode)
    (message : String) : String :=
  let original := errorAt input root "S_LIMIT" message
  match mode, budgetInfo? message with
  | .inline, some (budget,limit) => Operations.Diagnostics.withDetails original (Lean.Json.mkObj [
      ("kind",Lean.toJson "call-plan-limit"),("requested",Lean.toJson "inline"),
      ("budget",Lean.toJson budget),("limit",Lean.toJson limit),
      ("action",Lean.toJson "try-shared"),("calls",Lean.toJson "shared"),
      ("hint",Lean.toJson "Retry with --calls shared to avoid inline expansion. Shared lowering still enforces every procedure and program budget; success is not guaranteed.")])
  | _, _ => original

def render (entry : String) (declarations : Array Declaration) (selection : Option Lean.Json := none) (sourceFiles := true) : Product := Id.run do
  let mut text : Array String := #[]
  let mut mapping := #[]
  for d in declarations do
    text := text.push (String.intercalate " " d.header.words)
    for ln in d.body do
      let (mark,op) := Source.statement ln.words
      let indent := if mark.isSome then "" else "  "
      text := text.push (indent ++ String.intercalate " " ln.words)
      if !op.isEmpty && op.head? != some "locals" then
        let row := [("core_line",Lean.toJson text.size),("line",Lean.toJson ln.number),("column",Lean.toJson ln.column)]
        mapping := mapping.push (Lean.Json.mkObj (row ++ (if sourceFiles then ln.file.toList else []).map fun f => ("source",Lean.toJson f)))
    if !d.body.isEmpty || ["proc","frame","table","asm"].contains (d.words.headD "") then
      text := text.push "end"
  return ⟨entry,declarations,String.intercalate "\n" (text.push "").toList,mapping,selection⟩

private structure Graph where
  decls : Std.HashMap String Declaration
  physical : CallPlan.Reachability
  source : CallPlan.Reachability
  root : Declaration
  deriving Inhabited

private def indexProcedures (procedures : Array Declaration) : Index :=
  procedures.foldl (init := {}) fun i d =>
    let n := nameOf d
    ⟨i.declarations.insert n d, i.physical.insert n (callsOf d)⟩

def Input.prepare (i : Input) : Input := {i with index := some (indexProcedures i.procedures)}

private def buildGraph (input : Input) : Except String Graph := do
  let index := match input.index with
    | some ready => ready
    | none => indexProcedures input.procedures
  let some root := index.declarations[input.entry]? | throw s!"{input.path}:1:1: S_ENTRY: unknown entry '{input.entry}'"
  let physical ← CallPlan.analyze index.physical input.entry
  let source ← if input.calls.isEmpty then pure physical else CallPlan.analyze input.calls input.entry
  return ⟨index.declarations,physical,source,root⟩

private def symbolMap (input : Input) (entry : String) (order : List String) : Std.HashMap String String := Id.run do
  let mut names := ({} : Std.HashMap String String).insert input.entry entry
  let mut occupied := input.imported.insert entry
  for name in order do
    if input.authored.any (!·.contains name) then occupied := occupied.insert name
  let mut i := 1
  for name in order do
    if name == input.entry || input.authored.any (!·.contains name) then continue
    while occupied.contains s!"surface_fn_{i}" do i := i+1
    let symbol := s!"surface_fn_{i}"
    names := names.insert name symbol
    occupied := occupied.insert symbol
    i := i+1
  return names

private def limits (d : Declaration) : Except String Unit := do
  let formals := d.procedure.get!.frame.formals.length
  let count := d.body.foldl (init := formals) fun n l => match l.words with
    | "locals" :: xs => n + (xs.filter (· != "-")).length | _ => n
  if count > CallPlan.frameSlots then throw "generated slot budget exceeded"
  if d.body.size > CallPlan.instructions then throw "generated instruction budget exceeded"

/-- Charge the logical slots cloned by an inline plan before assigning reusable
    physical homes. This makes the automatic strategy independent of register/slot
    reuse and bounds compile-time expansion on branching call DAGs. -/
private def expandedSlots (g : Graph) : Nat := Id.run do
  let mut costs : Std.HashMap String Nat := {}
  for n in g.physical.order do
    let d := g.decls.get! n
    let formals := d.procedure.get!.frame.formals
    let entry := if n == g.root.procedure.get!.name then formals.length else (formals.filter (·.byValue)).length
    let mut cost := entry
    for l in d.body do
      let (_,op) := Source.statement l.words
      match op with
      | "locals" :: xs => cost := cost + (xs.filter (· != "-")).length
      | "call" :: callee :: _ => cost := min (CallPlan.frameSlots+1) (cost+costs.getD callee 0)
      | _ => pure ()
    costs := costs.insert n cost
  return costs.get! g.root.procedure.get!.name

/-- Rebuild each retained frame once. A selected helper can still be reached by a
    slice argument or a parallel dispatch; keep that callee until its final use
    disappears from the resulting Core call graph. -/
private def emitPlan (input : Input) (g : Graph) (entry : String) (named : Bool) (mode : CallPlan.Mode)
    (foldLeaves : Bool) : Except String (Array Declaration) := do
  let order := input.entry :: (g.physical.order.toList.filter (· != input.entry)).mergeSort
  let selected := Std.HashSet.ofList (order.filter fun n => n != input.entry && input.authored.all (·.contains n) &&
    (mode == .inline || (foldLeaves && g.source.foldLeaf n)))
  -- Number only emitted definitions. Full inlining can leave some frames as explicit
  -- callees, so discover these calls before assigning their final names.
  let mut required := ({} : Std.HashSet String).insert input.entry
  let mut pending := [input.entry]
  let mut bodies : Std.HashMap String Declaration := {}
  let mut workers : Std.HashSet String := {}
  let mut called : Std.HashSet String := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    let d ← rebuild (g.decls.get! name) {} g.decls selected (name != input.entry && named) input.entryChecks
    limits d
    bodies := bodies.insert name d
    for ln in d.body do
      let (_,ins) := Source.statement ln.words
      let dispatched := ["parallel","fork"].contains (ins.headD "")
      for child in Source.Targets.names ins do
        if dispatched then workers := workers.insert child else called := called.insert child
        if g.decls.contains child && !required.contains child then
          required := required.insert child; pending := child :: pending
  if required.size > CallPlan.expansions then throw "shared procedure budget exceeds 128"
  let order := order.filter required.contains
  let names := symbolMap input entry order
  let mut ds := input.preamble
  let mut lines := 0
  for name in order do
    let d := bodies.get! name
    let workerOnly := workers.contains name && !called.contains name
    let hidden := name != input.entry && (named || workerOnly || input.authored.any (!·.contains name))
    ds := ds.push (← rebuild d names {} {} hidden)
    lines := lines + d.body.size + 2
    if lines > CallPlan.instructions then throw "shared emitted program exceeds 8192 lines"
  return ds

def produce (input : Input) (mode : CallPlan.Mode := .inline) (symbol : Option String := none) : Except String Product := do
  let g ← buildGraph input
  let entry := symbol.getD "surface_export"
  unless Identifier.valid entry do throw "--export-name requires one ASCII identifier"
  if input.reserved.contains entry && (input.hostSchemas || symbol.isSome) then
    throw ((if symbol.isSome then "--export-name" else "default export name") ++ " collides with a public Core provider procedure")
  if symbol.isSome && input.authored.any (!·.contains entry) && g.decls.contains entry then
    throw "--export-name collides with a generated worker"
  let fail := budgetError input g.root mode
  let full := emitPlan input g entry symbol.isSome
  let count := g.source.counts.getD input.entry 1
  if mode != .auto then
    if mode == .inline && count > CallPlan.expansions then throw (fail "call expansion budget exceeded")
    let ds ← (full mode false).mapError fun e => if budget? e then fail e else e
    return render entry ds none input.sourceFiles
  unless input.autoExclusions.isEmpty do
    throw (Operations.Diagnostics.withDetails
      (errorAt input g.root "S_UNSUPPORTED" "automatic call planning requires a pure copyable Source graph")
      (Lean.Json.mkObj [("kind",Lean.toJson "call-plan-profile"),("requested",Lean.toJson "auto"),
        ("excluded",Lean.toJson input.autoExclusions),("action",Lean.toJson "select-explicit"),
        ("strategies",Lean.toJson (#["inline","shared"] : Array String)),
        ("hint",Lean.toJson "Select an explicit call strategy within the existing profile. This does not grant unsupported capabilities or guarantee emission.")] ))
  let decision := fun (selected : CallPlan.Mode) (reason : String) => Lean.Json.mkObj [
    ("selected",Lean.toJson selected.spelling),("reason",Lean.toJson reason),("expansions_capped",Lean.toJson count)]
  let mut reason := "expansion-limit"
  let mut inlineError : Option String := none
  if count <= CallPlan.expansions then
    let inlinePlan := if expandedSlots g > CallPlan.frameSlots then .error "generated slot budget exceeded"
                      else full .inline false
    match inlinePlan with
    | .ok ds => return render entry ds (decision .inline "within-budget") input.sourceFiles
    | .error error =>
      if !budget? error then throw error
      inlineError := some error
      reason := "inline-limit"
  let ds ← match full .shared true with
    | .ok ds => pure ds
    | .error error =>
      unless budget? error do throw error
      (full .shared false).mapError fun e => if budget? e then
        fail (inlineError.elim e fun original => s!"inline: {original}; shared: {e}") else e
  return render entry ds (decision .shared reason) input.sourceFiles

/-- Build the scalar executable entry for an already-checked callable frame. -/
def wordMain (target : String) (root : Declaration) (args : Array UInt64) : Except String Declaration := do
  let site := root.header
  let formals := root.procedure.get!.frame.formals
  let incoming := formals.filter (·.live)
  let outgoing := formals.filter (!·.live)
  let error := fun code msg => failAt (site.file.getD "<source>") (Site.atPosition site.number site.column) code msg
  unless incoming.all (·.type == some "word") && outgoing.length == 1 && outgoing.head!.type == some "word" do
    error "S_UNSUPPORTED" "standalone execution requires scalar word boundaries"
  unless incoming.length == args.size do error "S_INPUT" s!"entry needs {incoming.length} input values"
  let frame ← Signature.parse ["in","result?:word","ok","=","result","err","="]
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
    header := {site with content := ["proc","main","in","result?:word","ok","=","result","err","="]}
    body
    procedure := some ⟨"main",frame,false⟩ }

/-- Bind scalar inputs once through the same exported ABI and refusal continuation
    as a native caller. The driver validates source-level JSON values and nominal types. -/
def bindWords (input : Input) (args : Array UInt64) : Except String Product := do
  let g ← buildGraph input
  let mut internal := "_surface_bound"
  while input.reserved.contains internal do internal := internal ++ "_"
  let exported ← produce input .inline (some internal)
  let main ← wordMain internal g.root args
  let mut ds := #[]
  for d in exported.declarations do
    ds := ds.push (if d.procedure.any (·.name == internal) then {d with header := {d.header with content := "private"::d.words}} else d)
  return render "main" (ds.push main) none input.sourceFiles

end Vive.Surface.Export
