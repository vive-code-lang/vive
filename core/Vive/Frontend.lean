import Vive.Frontend.Capabilities
import Vive.Frontend.Layouts
import Vive.Source.Call
import Vive.Source.Module
import Vive.Core.Syntax.Variants
import Vive.Core.Aliases
import Vive.Core.ByteFields
import Vive.Core.ByteMap
import Vive.Core.LayoutFamilies
import Vive.Core.LiteralTable
import Vive.Core.SourceScope
import Vive.Core.Syntax.CallResults
import Vive.Core.Syntax.RawProc

/-! Resolve a linked Core program. Each procedure has one signature, one lexical
    scope and one body, including its data operations and library grants. -/
namespace Vive.Frontend

open Vive.Core

open Vive.SourceSlots (identifier)
open Vive.Core.Syntax (RawProc)

private abbrev Resolve := List String → String → Result Ty

private def slotType (resolve : Resolve) (params : List String) (location name spelling : String)
    (live : Bool) : Result Slot := do
  let (spelling, origins) ← match spelling.splitOn "@" with
    | [ty] => pure (ty, none)
    | [ty, roots] => match roots.splitOn "&" with
      | [names] => do
        let first :: rest ← (names.splitOn "|").mapM identifier | throw "expected a borrow source"
        pure (ty, some (LoanOrigin.choices first rest ()))
      | [a,b] => do pure (ty, some (.product (← identifier a) (← identifier b)))
      | _ => throw "a paired position requires two view names"
    | _ => throw s!"expected one borrow-source annotation in '{name}:{spelling}'"
  return { name, ty := ← resolve params spelling, live, origins, location := some location }

private def slot (resolve : Resolve) (params : List String) (location token : String) : Result Slot := do
  let [raw, spelling] := token.splitOn ":" | throw s!"expected name:type, got '{token}'"
  let (name, vacant) ← SourceSlots.storageSlotName raw
  slotType resolve params location name spelling (!vacant)

private def distinct (kind : String) (names : List String) : Result Unit := do
  unless Vive.allDistinct names do throw s!"duplicate {kind}"

private def listOrDash : List String → Result (List String)
  | ["-"] => .ok []
  | [] => .error "expected a list or '-'"
  | ws => .ok ws

private def typeName (name : String) : Result String := do
  let name ← identifier name
  if reservedTypeName name then throw s!"reserved type name '{name}'"
  return name

private def header (resolve : Resolve) (imports : List Vive.Std.Library) (loc origin name : String) (isPrivate : Bool) (signature : Vive.Source.Signature) : Result Proc := do
  let declaration ← declaredProc name
  let params := declaration.params
  let edits := Std.HashSet.ofList ((signature.logical.map (·.edits)).getD [])
  let args ← signature.formals.mapM fun formal => do
    let type := formal.type <|> signature.resultType formal.name
    let spelling := type.getD "word"
    let binding := if edits.contains formal.name then some (FormalBinding.edit formal.name) else none
    return {(← slotType resolve params loc formal.name spelling formal.live) with brand := formal.brand, binding}
  distinct "argument name" (args.map (·.name))
  let exitNames := fun (exit : Vive.Source.Exit) => do
    let mut names := []
    let mut mentioned := []
    for token in exit.tokens signature.entry do
      if token.startsWith "@" then continue
      let (name, kind) ← match token.splitOn ":" with
        | [name] => pure (name, none)
        | [name, type] => pure (name, some type)
        | _ => throw s!"invalid exit slot '{token}'"
      let some arg := args.find? (·.name == name) | throw s!"unknown exit slot '{name}'"
      if mentioned.contains name then throw s!"duplicate exit slot '{name}'"
      mentioned := name :: mentioned
      if kind == some "vacant" then continue
      if let some type := kind then
        let ty ← resolve params ((type.splitOn "@").head!)
        if exit.fields.contains token && ty.isHostBorrow then throw "borrowed host values cannot escape as results"
        unless ty == arg.ty do
          throw s!"exit slot '{name}' has the wrong type"
      names := name :: names
    return names.reverse
  let yes ← exitNames signature.ok
  let no ← exitNames signature.err
  let valueInputs := (signature.formals.filter (·.byValue)).map (·.name)
  let capabilities ← Frontend.parseCapabilities imports signature
  return { imports, capabilities, name := declaration.name, params, args, locals := [], yes, no, labels := [], body := #[], location := loc,
           origin, isPrivate, keyParams := declaration.keyParams, orderParams := declaration.orderParams,
           floatFamily := declaration.floatFamily, valueInputs,
           requiredReadOnly := signature.requiredReadOnly }

private structure RecordSource where
  location : String
  origin : String
  name : String
  params : List String
  fields : List String
  isPrivate : Bool
  isResource : Bool
  isHostOwned : Bool
  isHostView : Bool
  isVariant : Bool
  openCases : Bool
  mobile : Bool

private def recordHeader (origin : String) (ln : Line) : Result RecordSource := do
  let (isPrivate,mobile,words) := Vive.Source.recordModifiers ln.words
  let kind :: raw :: fields := words | throw "expected a record or resource declaration"
  let isResource := kind == "resource"
  let isHostOwned := kind == "opaque"
  let (name, params) ← declaredName raw
  discard <| typeName name
  if isHostOwned && (!params.isEmpty || !fields.isEmpty) then
    throw "an opaque host type is concrete and has no source fields"
  return ⟨ln.location, origin, name, params, fields, isPrivate, isResource, isHostOwned, kind == "host", kind == "variant", ln.words.head? == some "sealed", mobile⟩

private def recordDecl (resolve : Resolve) (r : RecordSource) : Result Record := do
  if let "vtable" :: methods := r.fields then
    unless r.params.isEmpty && !r.isResource && !r.isVariant && !r.isHostView && !r.mobile do
      throw "an open interface descriptor is a concrete borrowed record"
    let vtable ← (Syntax.Variants.alternatives methods).mapM fun words => do
      let member :: args := words | throw "expected an interface member"
      let slots ← args.mapM (slot resolve [] r.location)
      return (← identifier member,slots.map fun s => (s.ty,s.live))
    return {name := r.name,origin := r.origin,isPrivate := r.isPrivate,fields := [],vtable}
  let members := Vive.Source.recordMembers r.fields
  if (r.isHostView || r.isHostOwned || r.isVariant) && (members.reprC || members.alignment.isSome || members.allocator.isSome) then
    throw "layout declarations apply to ordinary records"
  let alignment ← members.alignment.mapM fun text => do
    let some n := text.toNat? | throw "expected a power-of-two alignment"
    unless n > 0 && (n &&& (n-1)) == 0 do throw "expected a power-of-two alignment"
    pure n
  let anchor ← members.anchor.mapM (resolve r.params)
  let anchorField ← members.viaField.mapM identifier
  let pairedFields ← members.paired.mapM fun (a,b) => do pure (← identifier a, ← identifier b)
  let tokens := members.fields
  let suffix := members.derives
  let derives ← suffix.drop 1 |>.mapM fun
    | "copy" => pure ValueUse.duplicate
    | "forget" => pure ValueUse.forget
    | "share" => pure ValueUse.share
    | n => throw s!"unknown derived use '{n}'"
  if !suffix.isEmpty && (derives.isEmpty || derives.eraseDups.length != derives.length) then
    throw "expected distinct operations after derive"
  if r.isVariant then
    let mut cases := #[]
    let mut members := #[]
    let mut tags : Std.HashSet String := {}
    let tokens := if tokens.head? == some "=" then tokens.drop 1 else tokens
    for words in Syntax.Variants.alternatives tokens do
      let arm :: payload := words | throw "expected a named alternative"
      let arm ← identifier arm
      if tags.contains arm then throw s!"duplicate case '{arm}'"
      tags := tags.insert arm
      let fs ← payload.mapM (slot resolve r.params r.location)
      distinct "payload field" (fs.map (·.name))
      unless fs.all (fun f => f.live && f.origins.isNone) do throw "a variant payload must be initialized"
      for f in fs do members := members.push {f.toField with name := arm ++ "." ++ f.name}
      cases := cases.push (arm,fs.length)
    return {
      name := r.name, params := r.params, fields := members.toList, cases := cases.toList, derives := derives, openCases := r.openCases
      origin := r.origin, isPrivate := r.isPrivate, anchor, anchorField, pairedFields }
  let mut fields := #[]
  let mut readable := #[]
  let mut markers : List String := []
  for token in tokens do
    if token == "read" || token == "order" then
      if markers.contains token then throw s!"'{token}' must precede a field"
      markers := token :: markers
    else
      let s ← slot resolve r.params r.location token
      if s.origins.isSome then throw "only borrowed results can declare a borrow source"
      unless s.live do throw s!"record field '{s.name}' cannot be vacant"
      fields := fields.push { s.toField with isOrderField := markers.contains "order" }
      if markers.contains "read" then readable := readable.push s.name
      markers := []
  if let mark :: _ := markers then throw s!"'{mark}' must precede a field"
  distinct "record field" (fields.toList.map (·.name))
  return { name := r.name, params := r.params, fields := fields.toList, origin := r.origin,
           isPrivate := r.isPrivate, isResource := r.isResource, isHostOwned := r.isHostOwned, isHostView := r.isHostView,
           allocator := members.allocator.map (fun (allocate,release) => {allocate,release})
           alignment, reprC := members.reprC, readableFields := readable.toList, anchor, anchorField, pairedFields, derives, mobile := r.mobile }

private def resolveCall (resolve : Resolve) (params : List String) (ln : Line) (target : String) : Result Line := do
  let (_, spellings) ← nameArg target
  return { ln with resolvedCall := some (← spellings.mapM (resolve params)) }

private def appendInstruction (resolve : Resolve) (p : Proc) (ln : Line) : Result Proc := do
  match ln.words with
  | "call" :: target :: args =>
    let before := args.takeWhile fun w => w != "->" && w != "else" && w != "?"
    let binding := Vive.Source.Call.parse before
    let line ← resolveCall resolve p.params {ln with grantCut := ← Vive.Std.Primitives.grantCut? p.imports binding.grants} target
    Syntax.appendCall p line target args
  | "split.call" :: target :: _ | "ranges.call" :: target :: _ | "edit.call" :: target :: _ =>
    return { p with body := p.body.push (← resolveCall resolve p.params ln target) }
  | _ => return { p with body := p.body.push ln }

/-- Each worker keeps a distinct physical capture. An immutable incoming view
    can supply several descriptors of the same bytes without transferring storage. -/
def parallelInputs (p : Proc) (seen : List String) (actuals : List String) (ln : Line) :
    Proc × List String := Id.run do
  let mut proc := p
  let mut used := seen
  let mut args := #[]
  for a in actuals do
    let source := if used.contains a then p.args.findIdx? (fun s => s.name == a && s.ty == .bytes) else none
    if let some i := source then
      let name := s!"shared input {i} of parallel {p.body.size} at {proc.locals.length}"
      let capture : Slot := {name, ty := .bytes, live := true, byteSource := some (.input i), location := some ln.location}
      proc := {proc with locals := proc.locals ++ [capture]}
      args := args.push name
    else args := args.push a
    used := a :: used
  return (proc,args.toList)

/-- The ordinary call checker sees all four pairs of worker exits and untouched dispatch refusal.
    Internal labels contain a space and cannot be targeted by source. -/
private def appendParallel (resolve : Resolve) (p : Proc) (ln : Line) (words : List String) : Result Proc := do
  let (left, tail) ← Vive.Source.splitClause "|" words
  let (right, exits) ← Vive.Source.splitClause "->" tail
  let [both, leftOnly, rightOnly, neither, unstarted] := exits
    | throw "parallel requires both, left-only, right-only, neither and unstarted labels"
  let l :: largs := left | throw "parallel requires two named workers"
  let r :: rargs := right | throw "parallel requires two named workers"
  let (p,xs) := parallelInputs p [] largs ln
  let (p,ys) := parallelInputs p largs rargs ln
  let left := l :: xs
  let right := r :: ys
  let start := p.body.size
  let hidden := fun (suffix : String) => s!"parallel {start} {suffix}"
  let labels := [(hidden "left", start+1), (hidden "left yes", start+2), (hidden "left no", start+3)]
  -- An unconditional fork has no unstarted edge. In the serial
  -- Reference graph both gate results must therefore run the workers.
  let fallback := if ln.totalFork then hidden "left" else unstarted
  let calls := [["parallel dispatch", "->", hidden "left", fallback],
    ["call"] ++ left ++ ["->", hidden "left yes", hidden "left no"],
    ["call"] ++ right ++ ["->", both, leftOnly], ["call"] ++ right ++ ["->", rightOnly, neither]]
  let lines ← calls.mapM fun ws => do
    let line := { ln with content := ws }
    if let "call" :: target :: _ := ws then resolveCall resolve p.params line target
    else pure line
  return {p with body := p.body ++ lines.toArray, labels := labels.reverse ++ p.labels}

private def appendStatement (resolve : Resolve) (records : List Record) (p : Proc) (ln : Line) : Result Proc := do
  match ln.words with
  | "match" :: "call" :: target :: rest =>
    return {p with body := p.body.push (← resolveCall resolve p.params {ln with content := "match call" :: target :: rest} target)}
  | "match" :: value :: arms => Syntax.Variants.matchValue records p ln value arms
  | "return" :: result :: arm :: fields =>
    return {p with body := (p.body.push {ln with content := ["inject",result,arm] ++ fields}).push {ln with content := ["return","ok"]}}
  | "call.isolated" :: name :: rest =>
    appendInstruction resolve p {ln with content := "call" :: name :: rest, isolatedCall := true}
  | "parallel" :: rest => appendParallel resolve p ln rest
  | "fork" :: left :: right :: "with" :: rest => do
    let (actuals, exits) ← Vive.Source.splitClause "->" rest
    let [yes, no] := exits | throw "fork requires success and refusal labels"
    let binding := Vive.Source.Call.parse ("with" :: actuals)
    let leftSlots := binding.operands.getD []
    let rightSlots := (p.args.map (·.name)).filter (!leftSlots.contains ·)
    let line := {ln with grantCut := ← Vive.Std.Primitives.grantCut? p.imports binding.grants, totalFork := true}
    appendParallel resolve p line ([left] ++ leftSlots ++ ["|",right] ++ rightSlots ++
      ["->",yes,no,no,no,no])
  | "tail" :: name :: args => do
    let yes := s!"tail success {p.body.size}"
    let no := s!"tail refusal {p.body.size}"
    let q ← appendInstruction resolve p {ln with content := ["call", name] ++ args ++ ["->",yes,no], tailCall := true}
    return {q with labels := (no,q.body.size+1) :: (yes,q.body.size) :: q.labels
                   body := q.body ++ #[{ln with content := ["return","ok"]},{ln with content := ["return","err"]}]}
  | "tabulate" :: config =>
    if p.tabulate.isSome then throw s!"duplicate tabulate directive in '{p.name}'"
    unless p.body.isEmpty && p.labels.isEmpty do throw "tabulate must precede instructions and labels"
    let [storage, count] := config | throw "expected 'tabulate u8|u16|u32|u64 count'"
    let width ← tableWidth storage
    let some n := count.toNat? | throw s!"expected a decimal table count, got '{count}'"
    return { p with tabulate := some { count := n, width, sourceName := p.name, location := ln.location } }
  | "locals" :: _ => throw "locals must precede instructions and labels"
  | first :: rest =>
    if first.startsWith "call.permit[" then
      let name :: args := rest | throw "restricted call requires a named target"
      let before := args.takeWhile fun w => !["->","else","?"].contains w
      let actuals := (Vive.Source.Call.parse before).operands.getD (p.args.map (·.name))
      let limit ← Core.Effects.parseLimit first actuals
      return ← appendInstruction resolve p {ln with content := "call" :: name :: args, effectLimit := some limit}
    if ["end", "import", "proc", "table", "map", "record", "resource"].contains first then throw s!"unexpected '{first}' in {p.name}"
    return ← appendInstruction resolve p ln
  | [] => return p

private def appendLine (resolve : Resolve) (records : List Record) (p : Proc)
    (sourceLabels : Std.HashSet String) (ln : Line) : Result (Proc × Std.HashSet String) := do
  if let .invoke c := ln.content then
    let line ← resolveCall resolve p.params {ln with grantCut := ← Vive.Std.Primitives.grantCut? p.imports c.binding.grants} c.target
    return ({p with body := p.body.push line},sourceLabels)
  let (label, words) := Vive.Source.statement ln.words
  let some raw := label | return (← appendStatement resolve records p ln,sourceLabels)
  let label ← identifier raw
  let (present,sourceLabels) := sourceLabels.containsThenInsert label
  if present then throw s!"duplicate label '{label}' in {p.name}"
  let p := {p with labels := (label,p.body.size) :: p.labels}
  if words.isEmpty then return (p,sourceLabels)
  return (← appendStatement resolve records p {ln with content := .text words},sourceLabels)

private structure Source where
  path : String
  imports : List Vive.Std.Library := []
  aliases : Array Line := #[]
  layouts : Array Line := #[]
  byteFields : Array Line := #[]
  records : Array Line := #[]
  procs : Array RawProc := #[]
  bindings : Array Line := #[]
  deriving Inhabited

private def parseModule (module : Vive.Source.Module) : Result Source := do
  let path := module.file.getD ""
  let line := fun (ln : Vive.Source.Line) => { location := s!"{ln.file.getD path}:{ln.number}", content := ln.content : Line }
  let mut doc : Source := { path }
  let mut declarations := false
  for decl in module.declarations do
    let ln := line decl.header
    let words := ln.words
    let loc := ln.location
    let body := decl.body.map line
    if words.head? != some "import" then declarations := true
    match words with
    | "frame" :: _ | "codes" :: _ :: _ => pure ()
    | ["import", dep] =>
      if let .ok lib := Vive.Std.Library.resolve dep then
        if declarations then throw s!"{loc}: imports must precede declarations"
        doc := { doc with imports := lib :: doc.imports }
        continue
      unless dep.endsWith ".vive" && (System.FilePath.mk dep).isRelative do
        throw s!"{loc}: expected a standard library or a relative .vive import, got '{dep}'"
    | "sealed" :: "variant" :: _ | "variant" :: _ | "private" :: "variant" :: _ | "host" :: _ | "record" :: _ | "resource" :: _ | "opaque" :: _ => doc := { doc with records := doc.records.push ln }
    | "mobile" :: "resource" :: _ | "mobile" :: "record" :: _
    | "private" :: "mobile" :: "record" :: _ | "private" :: "record" :: _
    | "private" :: "resource" :: _ => doc := { doc with records := doc.records.push ln }
    | "type" :: _ => doc := { doc with aliases := doc.aliases.push ln }
    | "layouts" :: _ => doc := { doc with layouts := doc.layouts.push ln }
    | "bytefields" :: _ => doc := { doc with byteFields := doc.byteFields.push ln }
    | "map" :: args => doc := { doc with procs := doc.procs ++ [RawProc.pendingMap ln false args] }
    | "private" :: "map" :: args => doc := { doc with procs := doc.procs ++ [RawProc.pendingMap ln true args] }
    | "table" :: args => doc := { doc with procs := doc.procs.push { (← problemAt loc (RawProc.table ln false args)) with body } }
    | "private" :: "table" :: args => doc := { doc with procs := doc.procs.push { (← problemAt loc (RawProc.table ln true args)) with body } }
    | "private" :: "ambient" :: name :: spelling :: expr =>
      doc := { doc with procs := doc.procs.push (← problemAt loc (RawProc.ambient ln name spelling expr)) }
    | "private" :: "asm" :: args =>
      let decl ← problemAt loc (RawProc.assembly ln args body)
      doc := {doc with procs := doc.procs.push decl}
    | "foreign" :: _ | "private" :: "foreign" :: _ =>
      let binding ← decl.foreignBinding
      doc := {doc with procs := doc.procs.push {
        header := ln, name := binding.procedure.name, sig := [], frame := some binding.procedure.frame,
        isPrivate := decl.isPrivate, nativeLeaf := some binding.target, foreignMode := binding.mode,
        callback := binding.callback, effect := binding.effect }}
    | "method" :: name :: sig | "private" :: "method" :: name :: sig =>
      doc := {doc with procs := doc.procs.push {
        header := ln, name, sig, frame := decl.procedure.map (·.frame), isPrivate := decl.isPrivate, isMethod := true }}
    | "bind" :: _ => doc := { doc with bindings := doc.bindings.push ln }
    | "proc" :: _ | "policy" :: "proc" :: _ | "private" :: "proc" :: _ =>
      let some p := decl.procedure | throw s!"{loc}: expected a procedure signature"
      if body.isEmpty then throw s!"{loc}: empty procedure '{p.name}'"
      doc := {doc with procs := doc.procs.push {
        header := ln, name := p.name, sourceName? := decl.sourceName?, sourceSlots := decl.sourceSlots,
        sig := [], frame := some p.frame, cold := p.cold, isPrivate := decl.isPrivate, body }}
    | _ => throw s!"{loc}: {Syntax.expectedDeclaration}"
  return doc

private def providerEffect (p : Proc) (nowait : Bool) (spec : String) : Result Core.Effects.Provider := do
  if spec == "pure" then return ⟨"pure",none,.immediate,none⟩
  let arg := fun (name : String) => do
    let some i := p.args.findIdx? (·.name == name) | throw s!"unknown provider operand '{name}'"
    return i
  let [label,subject] := spec.splitOn "@" | throw "expected effect@input"
  unless label != "pure" && (label.splitOn ".").all (Identifier.valid ·) do throw s!"invalid effect '{label}'"
  let kind := Core.Effects.Wait.parse label
  if nowait && kind != .unknown then throw "a protocol transition defines its own wait behavior"
  let (slot,mode) ← match subject.splitOn ":" with
    | [id] => pure (← arg id, none)
    | [id,flag] => pure (← arg id, some (← arg flag))
    | _ => throw "expected effect@slot or effect@slot:wait"
  let target := p.args[slot]!
  if kind == .newLock || kind == .open then
    unless target.ty == .word && p.isFreshSuccessResult target do throw "creation requires a fresh word identity"
  else if kind != .unknown then
    unless target.live && target.ty == .word do throw "a protocol transition requires a live word identity"
  if let some i := mode then
    unless (kind == .lock || kind == .send || kind == .receive) && p.args[i]!.live && p.args[i]!.ty == .word do
      throw "a wait mode requires a lock or channel operation and a live word"
  return ⟨label, some slot, if nowait then .immediate else kind, mode⟩

private def procedure (resolve : Resolve) (records : List Record) (fields : List ByteFields)
    (file : String) (imports : List Vive.Std.Library) (raw : RawProc) : Result Proc := do
  let loc := raw.header.location
  if let some spec := raw.byteMap then return spec.declaration raw.name file loc raw.isPrivate
  if let some width := raw.tableWidth then return ← WordTable.procedure raw.name file loc raw.isPrivate width raw.body
  let signature ← match raw.frame with
    | some signature => pure signature
    | none => problemAt loc (Vive.Source.Signature.parse raw.sig)
  let mut p ← problemAt loc (header resolve imports loc file raw.name raw.isPrivate signature)
  let kind := if raw.isMethod then "method" else "proc"
  let modifiers := raw.header.words.drop (raw.header.words.idxOf kind + 2)
  let deadlockFree := (modifiers.dropWhile (· == "cold")).head? == some "deadlock_free"
  p := {p with
    deadlockFree,
    sourceName := raw.sourceName?.getD p.name, sourceSlots := raw.sourceSlots
    cold := raw.cold, policyDefault := raw.header.words.head? == some "policy"}
  if raw.isMethod then return {p with isMethod := true, interfaceMember := signature.member}
  if let some leaf := raw.nativeLeaf then
    let callback ← raw.callback.mapM fun spec => problemAt loc do
      let (name,args) ← nameArg spec
      return (name,← args.mapM (resolve p.params))
    let effect ← raw.effect.mapM fun (instant,spec) => problemAt loc (providerEffect p instant spec)
    return {p with nativeLeaf := some leaf, foreignMode := raw.foreignMode, callback, providerEffect := effect}
  let mut names := Std.HashSet.ofList (p.slots.map (·.name))
  let mut locals := p.locals.toArray
  let mut sourceLabels := {}
  for ln in raw.body do
    if sourceLabels.isEmpty && p.body.isEmpty then
      if let "locals" :: ws := ln.words then
        let extra ← problemAt ln.location do
          (← listOrDash ws).mapM (slot resolve p.params ln.location)
        for s in extra do
          if names.contains s.name then throw s!"{ln.location}: duplicate slot name"
          names := names.insert s.name
          locals := locals.push {s with live := false}
        continue
      p := {p with locals := locals.toList}
    let (next,labels) ← problemAt ln.location do
      let line ← if fields.isEmpty then pure ln else
        ByteFields.resolveLine fields (FieldProjection.recordReceiver p) ln
      appendLine resolve records p sourceLabels line
    p := next
    sourceLabels := labels
  if p.body.isEmpty then throw s!"{loc}: empty procedure '{p.name}'"
  if p.labels.any (fun l => l.2 ≥ p.body.size) then throw s!"{loc}: label without an instruction in {p.name}"
  return {p with labels := p.labels.reverse}

/-- Byte layouts describe source spelling. Checked operations and host signatures remain in the program. -/
structure SourceDeclarations where
  program : Program
  byteLayouts : List ByteFields

private def parseLinked (modules : List Vive.Source.Module) : Result SourceDeclarations := do
    let codes := modules.flatMap fun m => m.declarations.toList.filterMap fun d =>
      if d.header.words.head? == some "codes" then some d.header.words else none
    distinct "code family" (codes.filterMap (·[1]?))
    distinct "code macro" (codes.filterMap (·[3]?))
    let files ← modules.mapM parseModule
    let aliases ← (files.flatMap (·.aliases.toList)).mapM fun ln =>
      problemAt ln.location (parseAlias ln.location ln.words)
    let rawRecords ← files.flatMapM fun f => f.records.toList.mapM fun ln =>
      problemAt ln.location (recordHeader f.path ln)
    let arities := rawRecords.map fun r => (r.name, r.params.length)
    let hosts := (rawRecords.filter (·.isHostView)).map (·.name)
    let types ← TypeScope.prepare aliases arities hosts
    let resolve := types.resolve
    let mut declared : Std.HashSet String := {}
    let mut parsedRecords := #[]
    for r in rawRecords do
      let (present, next) := declared.containsThenInsert r.name
      if present then throw s!"{r.location}: duplicate record '{r.name}'"
      declared := next
      parsedRecords := parsedRecords.push (← problemAt r.location (recordDecl resolve r))
    let records := parsedRecords.toList
    let sets ← (files.flatMap (·.layouts.toList)).mapM fun ln =>
      problemAt ln.location (LayoutSet.parse ln.words)
    distinct "layout set" (sets.map (·.name))
    let mut reverseFields : List ByteFields := []
    for ln in files.flatMap (·.byteFields.toList) do
      let layout ← problemAt ln.location (ByteFields.parse ln.words)
      if reverseFields.any (·.name == layout.name) then
        throw s!"{ln.location}: duplicate byte layout '{layout.name}'"
      reverseFields := layout :: reverseFields
    let fields := reverseFields.reverse
    let procs ← files.flatMapM fun f => do
      let raw ← f.procs.toList.flatMapM fun d => do
        if let some args := d.mapArgs then
          problemAt d.header.location (RawProc.expandMap sets d.header d.isPrivate args)
        else pure [d]
      raw.mapM (procedure resolve records fields f.path f.imports)
    ProcedureScope.checkNames procs
    let bindings ← files.flatMapM fun f => f.bindings.toList.mapM fun line => problemAt line.location do
      let ["bind", spec, target] := line.words | throw "expected 'bind method<T,...> implementation'"
      let (method, args) ← nameArg spec
      let (concrete, openArity) ← if args.contains "_" then do
        let receiver :: rest := args | throw "a receiver binding needs a nominal policy"
        unless receiver != "_" && !rest.isEmpty && rest.all (· == "_") do
          throw "a receiver binding needs a concrete policy followed by open type arguments"
        pure ([receiver], rest.length)
      else pure (args, 0)
      let (target,params) ← declaredName target
      return { method, types := ← concrete.mapM (resolve params), openArity, target, params,
               origin := f.path, location := line.location : MethodBinding }
    return ⟨{ records, procs, bindings }, fields⟩

def declarations (modules : List Vive.Source.Module) : Result SourceDeclarations :=
  Frontend.Layouts.resolve modules >>= parseLinked

/-- Providers publish their resolved source vocabulary and frame headers. Their
    procedure bodies and method bindings have already passed Core admission. -/
def packageDeclarations (modules imports : List Vive.Source.Module) :
    Result (SourceDeclarations × List Vive.Source.Module) := do
  let all ← Frontend.Layouts.resolve (modules ++ imports)
  let own := all.take modules.length
  let vocabulary := fun (d : Vive.Source.Declaration) =>
    ["codes","frame","host","record","resource","mobile","variant","sealed","opaque","type","layouts","bytefields","import"].contains (d.words.headD "")
  let imported := (all.drop modules.length).map fun m =>
    {m with declarations := m.declarations.filter vocabulary}
  let header := fun (d : Vive.Source.Declaration) => do
    if vocabulary d then return some d
    let some p ← d.procedure? | return none
    return some {d with procedure := some p, body := #[], missingCalls? := none}
  let headers ← own.mapM fun m => do return {m with declarations := ← m.declarations.filterMapM header}
  return (← parseLinked (own ++ imported), headers)

/-- Elaborate a linked source set with its module identities and import edges. -/
def fromFiles (input : Vive.Source.Files) : Result SourceDeclarations :=
  input.modules >>= declarations

end Vive.Frontend
