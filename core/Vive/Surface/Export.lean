-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Surface.Export.Body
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
  let physical := CallPlan.analyze index.physical input.entry
  let source := if input.calls.isEmpty then physical else CallPlan.analyze input.calls input.entry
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

/-- Estimate the frame and code duplicated by a full expansion. Reusing
    temporary words and skipping callee entry checks can reduce the actual
    cost. A large original procedure is always eligible for shared emission. -/
private def fitsInline (g : Graph) : Bool := Id.run do
  let mut costs : Std.HashMap String (Nat × Nat) := {}
  for n in g.physical.order do
    let d := g.decls.get! n
    let formals := d.procedure.get!.frame.formals
    let entry := if n == g.root.procedure.get!.name then formals.length else (formals.filter (·.byValue)).length
    let mut slots := entry
    let mut lines := d.body.size
    for l in d.body do
      let (_,op) := Source.statement l.words
      match op with
      | "locals" :: xs => slots := slots + (xs.filter (· != "-")).length
      | "call" :: callee :: _ =>
        if let some (args,body) := costs[callee]? then
          slots := slots + args
          lines := lines + body
      | _ => pure ()
    if slots > CallPlan.frameSlots || lines > CallPlan.instructions then return false
    costs := costs.insert n (slots,lines)
  return true

/-- Rebuild each retained frame once. A selected helper can still be reached by a
    slice argument or a parallel dispatch; keep that callee until its final use
    disappears from the resulting Core call graph. -/
private def emitPlan (input : Input) (g : Graph) (entry : String) (named : Bool) (mode : CallPlan.Mode)
    (foldLeaves : Bool) : Except String (Array Declaration) := do
  let order := input.entry :: (g.physical.order.toList.filter (· != input.entry)).mergeSort
  let selected := Std.HashSet.ofList (order.filter fun n => n != input.entry && input.authored.all (·.contains n) &&
    (mode == .inline || (foldLeaves && g.source.foldLeaf n && g.physical.foldLeaf n)))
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
    bodies := bodies.insert name d
    for ln in d.body do
      let (_,ins) := Source.statement ln.words
      let dispatched := ["parallel","fork"].contains (ins.headD "")
      for child in Source.Targets.names ins do
        if dispatched then workers := workers.insert child else called := called.insert child
        if g.decls.contains child && !required.contains child then
          required := required.insert child; pending := child :: pending
  let order := order.filter required.contains
  let names := symbolMap input entry order
  let mut ds := input.preamble
  for name in order do
    let d := bodies.get! name
    let workerOnly := workers.contains name && !called.contains name
    let hidden := name != input.entry && (named || workerOnly || input.authored.any (!·.contains name))
    ds := ds.push (← rebuild d names {} {} hidden)
  return ds

def produce (input : Input) (mode : CallPlan.Mode := .inline) (symbol : Option String := none) : Except String Product := do
  let g ← buildGraph input
  let entry := symbol.getD "surface_export"
  unless Identifier.valid entry do throw "--export-name requires one ASCII identifier"
  if input.reserved.contains entry && (input.hostSchemas || symbol.isSome) then
    throw ((if symbol.isSome then "--export-name" else "default export name") ++ " collides with a public Core provider procedure")
  if symbol.isSome && input.authored.any (!·.contains entry) && g.decls.contains entry then
    throw "--export-name collides with a generated worker"
  let count := g.source.counts.getD input.entry 1
  let recursive := g.physical.recursive || g.source.recursive
  let reason := if mode == .shared then "requested"
    else if recursive then "recursive"
    else if count > CallPlan.expansions || g.physical.counts.getD input.entry 1 > CallPlan.expansions then "expansion-limit"
    else if !fitsInline g then "inline-limit"
    else "within-budget"
  let selected := if reason == "within-budget" then CallPlan.Mode.inline else .shared
  let foldLeaves := mode == .auto && selected == .shared && !recursive
  let ds ← emitPlan input g entry symbol.isSome selected foldLeaves
  let decision := if mode == .auto || selected != mode then some <| Lean.Json.mkObj [
    ("selected",Lean.toJson selected.spelling),("reason",Lean.toJson reason),("expansions_capped",Lean.toJson count)] else none
  return render entry ds decision input.sourceFiles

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
