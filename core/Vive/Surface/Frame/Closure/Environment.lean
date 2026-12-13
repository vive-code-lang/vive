-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Interface
import Vive.Surface.Frame.Emit

/-! An implementing closure owns a nominal environment. Library callers see
    the usual static method contract. Its worker exposes the fields to the
    same lifted body as a lexical closure. -/
namespace Vive.Surface.Frame.Closure

structure Capture where
  name : String
  actual : String
  ty : String
  mode : CallMode
  deriving Inhabited

private def captureName (i : Nat) (used : String → Bool) : String := Id.run do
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

def resolve (calls : Callables) (site : Source.Line) (spec : Token) (stem : String)
    (params : List String) : Except String Environment := do
  let (name,args) ← qualifiedApplication ((calls.nominalsAt spec.toSite).call spec.text)
  let selected := calls.firstTarget? name (calls.scopeAt? spec.toSite)
  let generated := fun _ : Unit => (calls.firstTarget? name none).filter fun (key,m) =>
    calls.own.contains key && m.origin.file == calls.module? spec.toSite
  let some (target,method) := selected.orElse generated |
    site.problem s!"unknown interface '{name}'"
  let count := method.frame.member.get!.siblings.length
  unless count == 1 do site.problem s!"a closure implements one method, but '{name}' declares {count}"
  let ctor := nominalName calls stem "env"
  let arguments := Interface.applied ctor params :: args
  let call ← method.specialize arguments
  return ⟨ctor,params,target,arguments,call⟩

def retains (e : Environment) (exit_ : Source.Exit) :=
  exit_.inheritEntry || exit_.fields.contains e.call.inputs.head!.name

private def outputs (e : Environment) :=
  let self := e.call.inputs.head!.name
  e.call.successResults.filter (·.name != self)

/-- The adapter passes inputs in declaration order. Bind their types and
    the result's lenders under the worker's own parameter names. -/
def expressionScope (e : Environment) (scope : HeaderScope) (names : List String) : HeaderScope := Id.run do
  let [out] := e.outputs | return scope
  if out.live then return scope
  let inputs := e.call.inputs.tail!.zip names
  let aliases := Std.HashMap.ofList (inputs.map fun (input,n) => (input.name,n))
  let bind := fun ty => mapAnchors ty (fun n => aliases.getD n n)
  let mut named := scope.defaults.named.insert anonymousResult (bind out.type.get!)
  for (input,n) in inputs do named := named.insertIfNew n (bind input.type.get!)
  return {scope with defaults := {scope.defaults with named}}

/-- A contextual closure inherits the method's inputs and exits except for
    the receiver. With `=>`, a single fresh result is anonymous, so its
    method name cannot hide a capture. A returned input keeps its name. -/
def header (e : Environment) (site : Source.Line) (name : String)
    (expression? : Option (Array Token) := none) : Logical.Header :=
  let f := e.call.frame
  let self := e.call.inputs.head!.name
  let outputs := e.outputs
  let key := match outputs with
    | [out] => if expression?.isSome && !out.live then
        fun n => if n == out.name then anonymousResult else n
      else id
    | _ => id
  let rest := fun (xs : List String) => xs.filterMap fun n => if n == self then none else some (key n)
  let m := f.logical.get!
  let logical := {m with consumed := rest m.consumed, success := rest m.success, failure := rest m.failure}
  let formals := f.formals.filter (·.name != self)
  let frame : Source.Signature := {
    entry := formals.map fun a => .slot {a with name := key a.name}
    logical := some logical
    ok := {f.ok with fields := rest f.ok.fields}
    err := {f.err with fields := rest f.err.fields}}
  let param := fun (a : Source.Formal) =>
    ({name := key a.name, ty := a.type.get!, mode := (e.call.mode a).parameter} : Logical.Parameter)
  {declaration := Source.Declaration.worker site name frame #[]
   inputs := e.call.inputs.tail!.map param
   outputs := outputs.map param
   failure := logical.failure, expression := expression?.getD #[]}

/-- The adapter lends fields for a reusable call and opens a consuming
    environment exactly once. Refusal may restore it if the method says so. -/
private def adapter (e : Environment) (site : Source.Line) (target : String) (captures : List Capture) :
    Source.Declaration := Id.run do
  let self := e.call.inputs.head!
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
  return Source.Declaration.worker site worker {f with member := none} body

def construct (e : Environment) (t : Token) (site : Source.Line) (target : String)
    (captures : List Capture) (moveAll : Bool) : Compile Unit := do
  let self := e.call.inputs.head!
  let mode := e.call.mode self
  let mut fields := #[]
  for c in captures do
    if c.mode == .take && mode != .take then
      problem t s!"consuming capture '{c.name}' requires a take receiver"
    if c.mode == .edit && (mode == .read || self.type.any (·.startsWith "ref<")) then
      problem t s!"editing capture '{c.name}' requires a writable receiver"
    let field ← if moveAll || c.mode != .read then pure c.actual else do
      let copy ← freshSlot c.ty
      emit t.toSite ["dup",copy,c.actual]
      pure copy
    fields := fields.push field
  let stored := receiverFields captures
  let record := ["private","mobile","record",e.receiver] ++ stored.map fun c => c.name ++ ":" ++ c.ty
  let adapter := e.adapter site target stored
  let bind := Interface.binding site e.method e.arguments adapter.procedure.get!.name
  let key := e.call.memberKey e.constructor
  let methods := [(e.call.frame.member.get!.name,e.method)]
  modify fun s => {s with
    calls := {s.calls with associated := s.calls.associated.insert key ⟨e.arguments.tail!,e.params,true⟩ methods}
    shapes := s.shapes.add record
    helpers := s.helpers ++ #[{header := {site with content := .text record}},adapter,bind]}
  let place ← declare t e.receiver
  emit t.toSite (["pack",place] ++ fields.toList)

end Environment

def signature (sig : Source.Signature) (captures : List Capture) (env : Option Environment) : Source.Signature :=
  let fields := captures.map fun x => Source.Field.slot {
    name := x.name, type := some x.ty, live := true, mode := if x.mode == .read then .read else if x.mode == .edit then .edit else .place }
  let exit := fun (e : Source.Exit) (ok : Bool) =>
    let keep := env.any fun ctx => ctx.retains (if ok then ctx.call.frame.ok else ctx.call.frame.err)
    let retained := (captures.filter fun x => keep || x.mode != .take).map (·.name)
    if e.inheritEntry && retained.length == fields.length then e
    else ⟨false,e.tokens sig.entry ++ retained⟩
  let logical := sig.logical.map fun m => {m with
    consumed := m.consumed ++ (captures.filter (·.mode == .take)).map (·.name)}
  {sig with entry := sig.entry ++ fields, ok := exit sig.ok true, err := exit sig.err false, logical}

end Vive.Surface.Frame.Closure
