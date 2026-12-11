-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits.Program
import Vive.Compiler.Inspect.Site
import Vive.Editor.Holes.Source
import Vive.Editor.Holes.Frame

namespace Vive.Editor.Holes
open Core Compiler.Inspect
open Lean (Json toJson)

structure Peer where
  spelling : String
  worker : CheckedProc
  call : Surface.Frame.Callable
  value? : Option Edits.Value
  emptyValue : Bool

/-- Shared by every hole and completion in the snapshot. -/
structure Context where
  program : Edits.Program
  effects : Effects
  requirements : Requirements.Context
  callers : Std.HashMap String (List Requirements.Call)
  src : Core.Program
  peers : List Peer
  typeName? : String → Option String
  display : Surface.Ty → String
  names : Std.HashSet String

/-- Both clients need the checked text. Only a full hole report needs
    the callee's bindings, effects and residual requirements. -/
structure Suggestion where
  text : String
  details : Thunk (List (String × Json)) := Thunk.pure []

instance : Lean.ToJson Suggestion where
  toJson s := Json.mkObj (("text",toJson s.text) :: s.details.get)

structure Reply where
  options : List Suggestion
  fields : Thunk (List (String × Json))

instance : Inhabited Reply := ⟨⟨[], Thunk.pure []⟩⟩

instance : Lean.ToJson Reply where
  toJson r := Json.mkObj (("completions",toJson r.options) :: r.fields.get)

private structure CallInputs where
  destinations : List (String × Nat)
  types : List (String × Ty)
  indices : Array Nat
  operands : Array String

/-- Result types and lender origins constrain the inputs of a candidate. -/
private def bindCall (ctx : Context) (f : Frame) (peer : Peer) : Option CallInputs := do
  let q := peer.worker
  let c := peer.call
  let outputs := c.successResults
  guard (outputs.length == f.destinations.length && !outputs.isEmpty)
  let dst := (outputs.map (·.name)).zip f.destinations
  let slots := f.slots
  let mut parents := []
  let mut types := []
  for (formal,i) in dst do
    let t ← q.decl.args.find? (·.name == formal)
    types ← (Check.inferCallBinding q.decl.name types t.ty slots[i]!.ty).toOption
    guard (t.ty.subst types == slots[i]!.ty && !f.worker.decl.requiredReadOnly.contains i)
    if let some source := t.exactRoot? then
      if let some actual := slots[i]!.exactRoot? then parents := (source,actual) :: parents
  let mut indices := #[]
  let mut args := #[]
  let labels := Surface.Frame.inputLabels c.frame.logical
  let mut forward := !labels.isEmpty
  let inputs := c.inputs
  for (formal,k) in q.decl.args.zipIdx do
    unless formal.live do
      indices := indices.push (← dst.lookup formal.name)
      continue
    let label := Surface.Frame.inputLabel labels formal.name
    let preferred := (parents.lookup formal.name).elim label (Surface.Frame.inputLabel f.labels)
    let (name,i,bindings) ← select preferred f.available fun index => do
      guard (!indices.contains index)
      let slot := slots[index]!
      let bs ← (Check.inferCallBinding q.decl.name types formal.ty slot.ty).toOption
      guard (formal.ty.subst bs == slot.ty)
      return (index,bs)
    let a ← inputs.find? (·.name == formal.name)
    let mode := (c.mode a).argument
    if f.worker.decl.requiredReadOnly.contains i then
      guard mode.isEmpty
      if slots[i]!.ty.isScalar then
        guard (q.decl.requiredReadOnly.contains k || ScalarInputs.acceptsReadOnly ctx.program.checked q k)
    -- A bare range resolves the callee's slot key in the caller's scope.
    forward := forward && name == label && slots[i]!.name == formal.name
    args := args.push (if mode.isEmpty then name else mode ++ " " ++ name)
    indices := indices.push i
    types := bindings
  return ⟨dst,types,indices,if forward then #[".."] else args⟩

/-- Validate the selected call, its residual obligations and both exits. -/
private def call? (ctx : Context) (f : Frame) (peer : Peer) : Option Suggestion := do
  let ⟨dst,types,indices,args⟩ ← bindCall ctx f peer
  let q := peer.worker
  let slots := f.slots
  let ts ← (Check.inferredCallTypes q.decl.name q.decl.params types).toOption
  let actuals := indices.toList.map fun i => (i,none)
  let op ← (Check.resolveCall ctx.src ctx.program.checked.methods (.indexed f.body slots) q.decl ts actuals).toOption
  if f.held.used then guard (!ctx.effects.faults.names.contains q.decl.name)
  let (yes,no) ← (f.transfer op).toOption
  let mut yes := yes
  -- A callee may return a taken input in its original place.
  for (formal,i) in q.decl.args.zip indices.toList do
    if let some dest := dst.lookup formal.name then
      if dest != i then
        let (state,_) ← (Check.effect ctx.src f.body yes (.move i dest)).toOption
        yes := state
  guard (f.finish yes f.exits).isOk
  unless ctx.effects.withoutErr.contains q.decl.name do
    guard (f.finish no (some false)).isOk
  let caller : Requirements.Call := ⟨f.body.name,f.body.body[f.pc]!.location,types⟩
  let mut obligations := []
  let site ← Requirements.select ctx.requirements.procs ctx.effects.faults (.step op 0 0) f.pc
  for use in site.uses f.worker ctx.program.checked do
    let residual ← (Requirements.reduce ctx.requirements f.body.name use).toOption
    obligations := obligations ++ residual
  for use in ctx.program.requirements.getD q.decl.name [] do
    let residual ← (caller.forward ctx.requirements ⟨q.decl.name,use⟩).toOption
    obligations := obligations ++ residual
  unless obligations.isEmpty do
    let graph : Requirements.Graph := ⟨obligations,ctx.callers⟩
    guard (graph.facts ctx.requirements).isOk
  let text := if peer.emptyValue then "..0" else peer.spelling ++ "(" ++ String.intercalate ", " args.toList ++ ")?"
  let details := Thunk.mk fun _ =>
    let bindings := indices.toList.map fun i => slots[i]!.name
    let call := JsonOutput.object <| callInfo ctx.program.checked ctx.effects q ts bindings
    [("call",toJson call),("requirements",toJson (obligations.map fun r => Declarations.requirement false r.use))]
  return {text,details}

private def payloads (ctx : Context) (f : Frame) : List Suggestion :=
  f.simple.foldr (fun text rest => {text} :: rest) (ctx.peers.filterMap (call? ctx f))

/-- Resolve each inverse once, using the same slot and layout checks as an
    emitted scope action. Taken scalar clears follow lexical cleanup. -/
private def closingAt (src : Core.Program) (body : Proc)
    (actions : Source.LabelCleanup) (logical : Option Source.LogicalCall) : Result Closing := do
  let operands := Thunk.mk fun _ => Check.OperandScope.ofProc body
  let mut yes := #[]
  let mut no := #[]
  for (onSuccess,words) in actions do
    let op ← Check.resolveDataOp src operands.get words
    -- An unused local loan may already end before the suspended jump.
    let op := match op with
      | .drop i =>
        if i ≥ operands.get.arguments && (operands.get.slot i).ty.isLoan then Op.endLoans [i] else op
      | _ => op
    if onSuccess then yes := yes.push op
    no := no.push op
  if let some frame := logical then
    for n in frame.consumed do
      let i ← operands.get.index n
      let slot := operands.get.slots[i]!
      unless slot.ty.isScalar do continue
      unless body.liveOnExit true slot do yes := yes.push (.clear i)
      unless body.liveOnExit false slot do no := no.push (.clear i)
  return {yes, no}

/-- Core keeps field partitions open between instructions. Lower the
    straight-line lexical cleanup and return with the same plan. -/
private def Closing.restore (c : Closing) (src : Core.Program) (body : Proc)
    (slots : Array Slot) : Result Closing := do
  let mut builder : Check.PlaceOperands.Builder := {slots := #[]}
  for slot in slots do
    match slot.placeHome with
    | none => builder := builder.push slot
    | some (root,0) => builder := (← builder.expose src.records body root).1
    | some _ => pure ()
  let scope : ProcedureScope := {procs := src.procs}
  let line : Line := {location := body.location, content := .text []}
  let emit := fun (b : Check.PlaceOperands.Block) ins => b.emit builder.plan scope body slots ins line
  let close := fun (actions : Array Op) ok =>
    let body := actions.foldl (fun b op => emit b (.step op 0 0)) {}
    (emit body (.ret ok)).ops.filterMap fun ins =>
      match ins with | .step op .. => some op | _ => none
  return {yes := close c.yes true, no := close c.no false}

/-- A nested opening uses the physical parent as its projection root.
    Parents precede fresh fields. Rebuild source paths in that order,
    preferring explicit bindings over projections of the same slot. -/
private def openedPlaces (body : Proc) (labels : Std.HashMap String String)
    (aliases : List (String × String)) : Std.HashMap String String × List (String × String) := Id.run do
  let mut names := Std.HashMap.ofList (aliases.map Prod.swap)
  unless aliases.any (fun a => a.1.contains '.') do return (names,aliases)
  let project := fun (names : Std.HashMap String String) (name : String) =>
    match Identifier.qualified name with
    | none => name
    | some (parent,field) =>
      match names[parent]? <|> labels[parent]? with
      | none => name
      | some root => root ++ "." ++ field
  for slot in body.slots do
    if let some n := names[slot.name]? then names := names.insert slot.name (project names n)
  return (names,aliases.map fun (n,i) => (project names n,i))

/-- An update may leave the parent vacant and its fields in live slots.
    Keep the parent's source spelling while walking those partitions. -/
private def liveInputs (slots : Array Slot) (live : Check.Live)
    (labels bySlot : Std.HashMap String String) (written shadowed : Std.HashSet String) :
    List (String × Nat) := Id.run do
  let mut names : Array (Option String) := #[]
  let mut visible := []
  for h : i in [:slots.size] do
    let slot := slots[i]
    let name? := bySlot[slot.name]? <|> do
      if let some (parent,_) := slot.placeHome then
        return (← names[parent]!) ++ "." ++ Identifier.short slot.name
      guard (labels.contains slot.name || written.contains slot.name)
      let name := Surface.Frame.inputLabel labels slot.name
      guard (!shadowed.contains name)
      return name
    names := names.push name?
    if let some name := name? then
      if live[i]!.present == some true then visible := (name,i) :: visible
  return visible.reverse

def frameReply (ctx : Context) (q : CheckedProc) (decl : Source.Declaration)
    (hole : Hole) (site : Compiler.Inspect.Site) : Result Reply := do
  let kind := hole.kind
  let bindings := (decl.labelPlaces.lookup hole.marker).getD []
  let aliases := match kind with
    | .assign _ (some before) => (decl.labelPlaces.lookup before).getD []
    | _ => bindings
  let body := site.body
  let logical := decl.procedure.bind (·.frame.logical)
  let labels := Surface.Frame.inputLabels logical
  let (bySlot,aliases) := openedPlaces body labels aliases
  let names ← match kind with
    | .exit ok => do
      let some frame := logical | throw "return payload requires a logical procedure"
      pure (if ok then frame.success else frame.failure)
    | .assign n _ =>
      if let some slot := bindings.lookup n then pure [slot]
      else
        let parts := n.splitOn "."
        let root := (bindings.lookup parts.head!).getD parts.head!
        pure [parts.tail!.foldl (fun place field =>
          let key := place ++ "." ++ field
          (bindings.lookup key).getD key) root]
    | _ => pure []
  let dests ← names.mapM (Check.slotIndex body)
  let exit? := if let .exit ok := kind then some ok else none
  let mut options : List Suggestion := []
  if let some live := site.live then
    let slots := body.slots.toArray
    let shadowed := Std.HashSet.ofList (aliases.map Prod.fst)
    let available := liveInputs slots live labels bySlot ctx.names shadowed
    let places := Check.Places.ofSlots slots
    let actions := (decl.labelCleanup?.bind (·.lookup hole.marker)).getD []
    let closing ← closingAt ctx.src body actions logical
    let closing ← if places.isSome then closing.restore ctx.src body slots else pure closing
    let f : Frame := {
      src := ctx.src, worker := q, pc := site.pc, body, live, held := site.held.getD {}, slots, available, labels, places
      loans := Check.PlaceLoans.ofState places slots live
      closing, exits := exit?, destinations := dests }
    if kind == .statement then
      for ok in [true,false] do
        let head := if logical.isNone then (if ok then "return ok" else "return err")
          else (if ok then "return" else "fail")
        if (f.finish live (some ok)).isOk then
          options := options ++ [{text := head}]
        else if let some frame := logical then
          let destinations ← (if ok then frame.success else frame.failure).mapM (Check.slotIndex body)
          let values := payloads ctx {f with exits := some ok, destinations}
          options := options ++ values.map fun v => {v with text := head ++ " " ++ v.text}
    else options := payloads ctx f
  let fields := Thunk.mk fun _ =>
    let expected := dests.map fun i =>
      let s := body.slots[i]!
      let name := if let .assign n _ := kind then n else s.name
      Json.mkObj [("name",toJson name),("type",toJson s.ty.spelling),("origins",toJson s.roots)]
    let places := labels.toList.map (fun (slot,name) => (name,toJson slot)) ++
      aliases.map (fun (name,slot) => (name,toJson slot))
    [("expected",toJson expected),("places",Json.mkObj places),
     ("exit",toJson (exit?.map fun ok => if ok then "ok" else "err"))]
  return {options,fields}

private def valueApplication? (vars : List (String × Surface.Ty)) (callee : String)
    (params : Array (String × Surface.Ty)) : Option String := do
  let args ← params.toList.mapM fun (name,t) =>
    (select name vars (fun actual => guard (actual == t))).map Prod.fst
  return callee ++ "(" ++ String.intercalate ", " args ++ ")"

private def valueConstructors (ctx : Context) (vars : List (String × Surface.Ty))
    (types : Surface.TypeEnv) (ty : Surface.Ty) : List String := Id.run do
  if types.ownerCount ty != 0 then return []
  let mut pre := ""
  if let .named n := ty then
    let some spelling := ctx.typeName? n | return []
    if types.isRecord ty then return (valueApplication? vars spelling (types.fields ty)).toList
    pre := spelling ++ "."
  return (types.alternatives ty).toList.filterMap fun (tag,params) =>
    valueApplication? vars (pre ++ tag) (params.map fun t => ("",t))

/-- Value expressions use the Surface solver's nominal types and shadowing.
    A machine word with a different domain is not a candidate. -/
def valueReply (ctx : Context) (visible : List (String × Surface.Ty)) (v : Edits.Value) : Reply := Id.run do
  let ty := v.fn.result
  let range? := v.domain?.map fun d => (d.lower,d.upper)
  let display := ctx.display
  let vars := visible.mergeSort (·.1 < ·.1)
  let mut names := vars.filterMap fun (n,t) => if t == ty then some n else none
  if ty == .named "Bool" then names := names ++ ["false","true"]
  if let some (lo,hi) := range? then names := names ++ (integerLiterals lo hi).map toString
  names := names ++ valueConstructors ctx vars v.types ty
  let mut options : Array Suggestion := names.toArray.map fun text => {text}
  for c in ctx.peers do
    let some v := c.value? | continue
    let f := v.fn
    if f.result != ty || !f.effects.isEmpty then continue
    let .function decl := f.decl.value | continue
    unless decl.params.all (·.mode == .value) do continue
    let some text := valueApplication? vars c.spelling f.params | continue
    let details := Thunk.mk fun _ =>
      let call := Json.mkObj [("procedure",toJson c.spelling),
        ("parameters",toJson (f.params.map fun (name,t) => (name,display t))),
        ("effects",toJson (ctx.effects.report c.worker []))]
      [("call",call)]
    options := options.push {text,details}
  let fields := Thunk.mk fun _ =>
    let bounds := range?.map fun (lo,hi) => [Surface.Driver.integerJson lo,Surface.Driver.integerJson hi]
    let expected := Json.mkObj [("type",toJson (display ty)),("bounds",toJson bounds)]
    [("expected",toJson [expected]),("visible",Json.mkObj (vars.map fun (n,t) => (n,toJson (display t))))]
  return ⟨options.toList,fields⟩

end Vive.Editor.Holes
