-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Interface
import Vive.Surface.Frame.Emit
import Vive.Surface.Frame.OperationSyntax

/-! A stored function owns a nominal environment. Its worker takes the
    receiver itself or the fields supplied by a method adapter. -/
namespace Vive.Surface.Frame.Closure

def captureName (i : Nat) (used : String → Bool) : String := Id.run do
  let mut n := "_capture" ++ toString i
  while used n do n := n ++ "_"
  return n

/-- A fragment's private lexical spelling can be a worker parameter, but
    a nominal environment needs identifier-shaped field names. Preserve
    the public captures and give each private one its own ordinal. -/
def receiverFields (captures : List Capture) : List Capture :=
  if !captures.any (privateName ·.name) then captures
  else
    let used := Std.HashSet.ofList (captures.map Capture.name)
    captures.zipIdx.map fun (c,i) =>
      if privateName c.name then {c with name := captureName i used.contains} else c

structure Environment where
  constructor : String
  params : List String
  method : String
  arguments : List String
  call : Callable

/-- Private generated types share the defining module's symbol namespace. -/
def nominalName (calls : Callables) (stem role : String) :=
  (calls.fileScope.map (·.symbolPrefix)).getD "" ++ stem ++ "_" ++ role

namespace Environment

def receiver (e : Environment) := Interface.applied e.constructor e.params

def self (e : Environment) : Source.Formal :=
  (e.call.frame.entry.findSome? fun | .slot f => some f | _ => none).get!

def shared (e : Environment) := e.self.type.any (·.startsWith "ref<")

def receiverSlot := Identifier.privatePrefix ++ "receiver"

def declaration (e : Environment) (fields : List Capture) :=
  ["private","mobile","record",e.receiver] ++ fields.map fun c => c.name ++ ":" ++ c.ty

def resolve (calls : Callables) (site : Source.Line) (spec : Token) (stem : String)
    (params : List String) : Except String Environment := do
  -- The annotation reader has bound each type argument at its own token.
  -- Only the interface name belongs to the site of the heading.
  let (name,args) ← qualifiedApplication spec.text
  let scope? := calls.protocolScope? name (calls.owner? spec.toSite)
  let some (target,method) := calls.firstTarget? name scope? |
    site.problem s!"unknown interface '{name}'"
  let count := method.frame.member.get!.siblings.length
  unless count == 1 do site.problem s!"a closure implements one method, but '{name}' declares {count}"
  let ctor := nominalName calls stem "env"
  let arguments := Interface.applied ctor params :: args.map TypeNames.expandNotation
  let call ← method.specialize arguments
  return ⟨ctor,params,target,arguments,call⟩

def retains (e : Environment) (exit_ : Source.Exit) :=
  exit_.inheritEntry || exit_.fields.contains e.self.name

private def outputs (e : Environment) :=
  let self := e.self.name
  e.call.successResults.filter (·.name != self)

/-- Bind method inputs and lenders by position. A worker input may take
    the receiver's written name without taking over its loans. -/
def expressionScope (e : Environment) (scope : HeaderScope) (names : List String) : HeaderScope := Id.run do
  let [out] := e.outputs | return scope
  if out.live then return scope
  let inputs := e.call.inputs.tail!.zip names
  let aliases := Std.HashMap.ofList (inputs.map fun (input,n) => (input.name,n))
  let bind := fun ty => mapAnchors ty (fun n =>
    if n == e.self.name && e.shared then receiverSlot else aliases.getD n n)
  let mut named := scope.defaults.named.insert anonymousResult (bind out.type.get!)
  for (input,n) in inputs do named := named.insertIfNew n (bind input.type.get!)
  return {scope with defaults := {scope.defaults with named}}

/-- A contextual closure inherits the method's inputs and exits except for
    the receiver. With `=>`, a single fresh result is anonymous, so its
    method name cannot hide a capture. A returned input keeps its name. -/
def header (e : Environment) (site : Source.Line) (name : String)
    (expression? : Option (Array Token) := none) : Logical.Header :=
  let f := e.call.frame
  let self := e.self.name
  let outputs := e.outputs
  let key := match outputs with
    | [out] => if expression?.isSome && !out.live then
        fun n => if n == out.name then anonymousResult else n
      else id
    | _ => id
  let rest := fun (xs : List String) => xs.filterMap fun n => if n == self then none else some (key n)
  let m := f.logical.get!
  let logical := {m with consumed := .ofList (rest m.consumed.names), success := rest m.success, failure := rest m.failure}
  let formals := f.formals.filter (·.name != self)
  let frame : Source.Signature := {
    entry := formals.map fun a => .slot {a with name := key a.name}
    logical := some logical
    ok := {f.ok with fields := rest f.ok.fields}
    err := {f.err with fields := rest f.err.fields}}
  let inputGroups := m.inputGroups
  let param := fun (a : Source.Formal) =>
    ({name := key a.name, ty := a.type.get!, mode := (e.call.mode a).parameter,
      inputPath := inputGroups.paths.getD a.name []} : Logical.Parameter)
  {inputGroups, declaration := Source.Declaration.worker site name frame #[]
   inputs := e.call.inputs.tail!.map param
   outputs := outputs.map param
   failure := logical.failure, expression := expression?.getD #[]}

/-- A method keeps its public labels. The worker uses physical names
    in its call, including the receiver, exits and lender roots. -/
@[inline] def forAdapter (e : Environment) : Environment × List (String × String) :=
  let aliases := e.call.frame.protectedSlots
  if aliases.isEmpty then (e,[]) else
  let frame := e.call.frame.relabel SourceSlots.operandName
  ({e with call := {e.call with frame}},aliases.map Prod.swap)

/-- The adapter lends fields for a reusable call and opens a consuming
    environment exactly once. Refusal may restore it if the method says so. -/
private def adapter (e : Environment) (site : Source.Line) (target : String) (captures : List Capture) :
    Source.Declaration := Id.run do
  let (e,labels) := e.forAdapter
  let self := e.self
  let f := e.call.frame
  let args := (f.formals.filter (·.name != self.name)).map (·.name)
  let emit := fun (ws : List String) => {site with content := .text ws}
  let worker := Interface.applied (e.constructor ++ "_call") e.params
  let mut body := #[]
  if e.call.mode self != .take then
    let fields := captures.map fun c => self.name ++ "." ++ c.name
    body := #[emit (["call",target] ++ args ++ fields ++ ["?"]),emit ["return","ok"]]
  else
    let fields := captures.zipIdx.map fun (_,i) => captureName i (fun n => n == self.name || args.contains n)
    unless fields.isEmpty do
      body := body.push <| emit ("locals" :: fields.zipWith (fun n c => n ++ ":" ++ c.ty) captures)
    body := body.push (emit (["unpack",self.name] ++ fields))
    body := body.push (emit (["call",target] ++ args ++ fields ++ ["->","accepted","declined"]))
    for (label,outcome,exit_) in [("accepted","ok",f.ok),("declined","err",f.err)] do
      body := body.push (emit [label ++ ":"])
      if e.retains exit_ then body := body.push (emit (["pack",self.name] ++ fields))
      else
        for (slot,c) in fields.zip captures do
          if c.mode != .take then body := body.push (emit ["drop",slot])
      body := body.push (emit ["return",outcome])
  let worker := Source.Declaration.worker site worker {f with member := none} body
  return {worker with sourceSlots := labels}

private def captureLabel (name : String) : Compile String := do
  let s ← get
  let spelling? := if !privateName name then some name else
    s.cursor.tokens.findSome? fun t => if t.text == name then t.privateSpelling? name else none
  return spelling?.elim "a captured place" fun label => s!"capture '{label}'"

def checkCaptures (e : Environment) (t : Token) (captures : List Capture) : Compile Unit := do
  let mode := e.call.mode e.self
  for c in captures do
    if c.mode == .take && mode != .take then
      problem t s!"consuming {← captureLabel c.name} requires a take receiver"
    if c.mode == .edit && (mode == .read || e.shared) then
      problem t s!"editing {← captureLabel c.name} requires a writable receiver"

def construct (e : Environment) (t : Token) (site : Source.Line) (target : String)
    (captures : List Capture) (moveAll projected : Bool) : Compile Unit := do
  let mut fields := #[]
  for c in captures do
    let field ← if moveAll || c.mode != .read then pure c.actual else do
      unless (← get).outer.isEmpty do captureUse (c.actual.takeWhile (· != '.')) .read
      let copy ← freshSlot c.ty
      emit t.toSite ["dup",copy,c.actual]
      pure copy
    fields := fields.push field
  let stored := receiverFields captures
  let record := e.declaration stored
  let bind := Interface.binding site e.method e.arguments
  let workers := if projected then #[bind target] else
    let adapter := e.adapter site target stored
    #[adapter,bind adapter.procedure.get!.name]
  let key := e.call.memberKey e.constructor
  let methods := [(e.call.frame.member.get!.name,e.method)]
  modify fun s => {s with
    calls := {s.calls with associated := s.calls.associated.insert key ⟨e.arguments.tail!,e.params,true⟩ methods}
    shapes := s.shapes.add record
    helpers := (s.helpers.push {header := {site with content := .text record}}) ++ workers}
  let place ← declare t e.receiver
  emit t.toSite (["pack",place] ++ fields.toList)

end Environment

def Capture.grouped (x : Capture) := Source.hasMarker x.name '%'

def Capture.formal (x : Capture) := x.mode.captured x.name (some x.ty)

def Capture.field (x : Capture) : Source.Field := if x.grouped then .group x.ty else .slot x.formal

def Capture.role (x : Capture) := if x.grouped then x.ty else x.name

def signature (sig : Source.Signature) (captures : List Capture) (env : Option Environment) : Source.Signature :=
  let fields := captures.map Capture.field
  let exit := fun (e : Source.Exit) (ok : Bool) =>
    let keep := env.any fun ctx => ctx.retains (if ok then ctx.call.frame.ok else ctx.call.frame.err)
    let retained := (captures.filter fun x => keep || x.mode != .take).map Capture.role
    if e.inheritEntry && retained.length == fields.length then e
    else ⟨false,e.tokens sig.entry ++ retained⟩
  let logical := sig.logical.map fun m => {m with
    consumed := .ofList (m.consumed.names ++ (captures.filter (·.mode == .take)).map (·.name))}
  {sig with entry := sig.entry ++ fields, ok := exit sig.ok true, err := exit sig.err false, logical}

private def receiverFields? (shapes : RecordShapes) (types : Std.HashMap String String) := do
  let fields ← ((types[Environment.receiverSlot]?).bind shapes.referent?).bind (·.product)
  return fields.byName.get

private def members (captured : Std.HashMap String String) (group : FrameSyntax.Frame) :=
  group.fields.map fun f =>
    if captured.contains f.name then Environment.receiverSlot ++ "." ++ f.name else SourceSlots.operandName f.name

private def forwardedGroup? (calls : Callables) (n : String) : Option FrameSyntax.Frame := do
  guard (Source.hasMarker n '%')
  let (group,state) ← calls.frame? n
  guard state.isNone
  return group

/-- A stored method forwards the original members of a captured frame
    even when a local shadows one of the receiver's fields. -/
def receiverCut (calls : Callables) (shapes : RecordShapes) (types : Std.HashMap String String)
    (args : List String) : List String := Id.run do
  if calls.frames.isEmpty || !args.any (Source.hasMarker · '%') then return args
  let some fields := receiverFields? shapes types | return args
  return args.flatMap fun n => Id.run do
    let some group := forwardedGroup? calls n | return [n]
    unless group.fields.any (fun f => fields.contains f.name) do return [n]
    return members fields group

/-- Expose individually declared roles for type inference and worker inputs.
    A joined worker keeps groups owned by either declaration. A direct
    call can consult the caller's bound places without forwarding them individually. -/
def workerFields? (calls : Callables) (shapes : RecordShapes) (types : Std.HashMap String String)
    (entry : List Source.Field) (original : Callable) (joined : Bool) (file : Option String)
    (bindings : Std.HashMap String String) (args : List α)
    (place : α → Option String) (replace : α → String → α) : Option (List α × Std.HashMap String String) := do
  let keys := fun fields => Frontend.Layouts.frameKeys fields fun k => (calls.frame? k).map (·.1.key)
  let owned := keys entry
  let groups := keys original.frame.entry
  let forwarded? (x : α) := ((place x).bind (forwardedGroup? calls)).filter fun g =>
    !groups.contains g.key && !(joined && owned.contains g.key)
  let receiver := (receiverFields? shapes types).getD {}
  let mut expanded := false
  let mut fixed := bindings
  let mut row := #[]
  for a in args do
    match forwarded? a with
    | none => row := row.push a
    | some group =>
      expanded := true
      let names := if owned.contains group.key then
          calls.groupMembers file entry group SourceSlots.operandName
        else members receiver group
      for member in names do
        let (key,next) := fixedOperand fixed member
        fixed := next
        row := row.push (replace a key)
  guard expanded
  return (row.toList,fixed)

/-- Reading a receiver projection as a value needs the field expression
    as well as the name used by the complete frame. -/
def receiverOperand (value : Bool) (site : Site) (n : String) : CallOperand :=
  let root := Environment.receiverSlot
  if value && n.startsWith (root ++ ".") then
    .resident (.field (.name (site.token root)) (site.token (n.drop (root.length+1))))
  else .place n

/-- In a direct call the group still lends its storage. Consult the
    individual types to allocate fresh results without staging its reads. -/
def inferredGroup [Monad m] (calls : Callables) (original : Callable) (places : List (Option String))
    (typeOf : String → m (Option String)) (declared : String → Option String) : m Callable := do
  let names := places.map (·.getD "")
  let layout := (original.writtenFrame names).layout.atCut calls 0 names
  let (fields,slots) := layout.individuals 0 places
  let pairs := (fields.zip slots).filterMap fun (f,n) => n.map (f,·)
  let resolved ← calls.inferPlaces original none pairs typeOf declared
  return resolved.toOption.getD original

end Vive.Surface.Frame.Closure
