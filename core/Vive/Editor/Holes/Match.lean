-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits.Program
import Vive.Compiler.Inspect.Site
import Vive.Editor.Holes.Source
import Vive.Editor.Properties

namespace Vive.Editor.Holes
open Core Compiler.Inspect
open Lean (Json toJson)

structure Peer where
  spelling : String
  worker : CheckedProc
  call : Surface.Frame.Callable
  value? : Option Edits.Value

/-- Shared by every hole and completion in the snapshot. -/
structure Context where
  program : Edits.Program
  effects : Effects
  requirements : Requirements.Context
  src : Core.Program
  peers : List Peer
  typeNames : Std.HashMap String String
  names : Std.HashSet String

structure Frame where
  worker : CheckedProc
  pc : Nat
  body : Proc
  live : Check.Live
  held : IR.Grants
  slots : Array Slot
  available : List (String × Nat)
  labels : Std.HashMap String String
  places : Option Check.Places
  loans : Check.PlaceLoans
  logical? : Option Source.LogicalCall
  exits : Option Bool
  destinations : List Nat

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

private def Frame.finish (f : Frame) (live : Check.Live) (exit? : Option Bool) : Result Unit := do
  let some ok := exit? | return ()
  let expected := if ok then f.body.capabilities.yes else f.body.capabilities.no
  unless Standard.rules.fits f.held.model expected.model do throw "protocol grants do not match this exit"
  let mut live := live
  -- The logical return clears taken scalars on the edge that consumes them.
  if let some logical := f.logical? then
    for n in logical.consumed do
      let i ← Check.slotIndex f.body n
      let slot := f.body.slots[i]!
      if slot.ty.isScalar && !f.body.liveOnExit ok slot then live := live.set! i .vacant
  Check.checkReturn f.body live ok

private def Frame.transfer (f : Frame) (ctx : Context) (op : Op) : Result (Check.Live × Check.Live) := do
  let scope : Check.TransferScope := {program := ctx.src, decl := f.body, slot := fun i => f.slots[i]!}
  if let some ps := f.places then Check.checkPlaceAccess scope f.pc ps f.live f.loans op
  Check.transfer scope f.pc (SlotState.hasLoan f.live) f.live op

/-- The first literal supplies the default for a tuple component. -/
private def integerLiterals (lo hi : Int) : List Int :=
  if lo ≤ 0 && 1 ≤ hi then [0,1] else [max lo (min hi 0)]

private def scalarLiterals (dst : Nat) (ty : Ty) : List (String × Op) := Id.run do
  if let some d := ty.intDomain? then
    return (integerLiterals d.lo d.hi).map fun n =>
      let op := if ty == .word then Op.set dst (.lit (intWord n))
        else .scalar dst (.integer ⟨.set,d.rep,d⟩ (.lit (intWord n)) (.lit 0))
      (toString n,op)
  if let .fp p := ty then return [("0.0",.scalar dst (.fromBits p (.lit 0)))]
  if ty == .boolean then return [("false",.scalar dst (.boolSet false)),("true",.scalar dst (.boolSet true))]
  return []

private def Frame.write? (f : Frame) (ctx : Context) (dst : Nat) (op : Op) : Option Check.Live := do
  guard (!f.worker.decl.requiredReadOnly.contains dst)
  (f.transfer ctx op).toOption.map Prod.fst

private def literalTuple? (ctx : Context) (f : Frame) : Option Suggestion := do
  let mut live := f.live
  let mut values := #[]
  for dst in f.destinations do
    let (text,op) ← (scalarLiterals dst f.slots[dst]!.ty).head?
    live ← ({f with live} : Frame).write? ctx dst op
    values := values.push text
  let first ← values[0]?
  guard (f.finish live f.exits).isOk
  let text := if values.all (· == first) then ".." ++ first else String.intercalate ", " values.toList
  return {text}

/-- Check each transfer. Several ways of producing a scalar can
    leave the same frame, so their exit check has the same answer. -/
private def Frame.accept (f : Frame) (ctx : Context) (dst : Nat)
    (options : Array (String × Option Op)) : List Suggestion := Id.run do
  let mut previous : Option (Check.Live × Bool) := none
  let mut chosen := #[]
  for (text,op) in options do
    let some state := op.elim (some f.live) (f.write? ctx dst) | continue
    if f.exits.isSome then
      let accepted := if let some (_,ok) := previous.filter (·.1 == state) then ok
        else (f.finish state f.exits).isOk
      previous := some (state,accepted)
      unless accepted do continue
    chosen := chosen.push {text}
  return chosen.toList

private def simple (ctx : Context) (f : Frame) : List Suggestion := Id.run do
  let [dst] := f.destinations | return (literalTuple? ctx f).toList
  let target := f.slots[dst]!
  let mut options := #[]
  let mut members := #[]
  let project (name : String) (i : Nat) (path : PlacePath) : String × Option Op :=
    if target.ty.isScalar then (name,some (Op.readPlace dst i target.ty path))
    else ("&" ++ name,some (.borrow dst i path))
  let projects := target.ty.isScalar || (target.ty matches .ref _)
  let operands := Thunk.mk fun _ => Check.OperandScope.ofProc f.body
  let properties : PropertyScope := ⟨ctx.src.records,f.body.origin⟩
  for (n,i) in f.available do
    let s := f.slots[i]!
    if i == dst && f.exits.isSome then options := options.push (n,none)
    else if projects && target.ty.referent == s.ty.referent then
      options := options.push (project n i {indirect := s.ty matches .ref _})
    else if s.ty == target.ty && !s.ty.isBorrowed && !f.worker.decl.requiredReadOnly.contains i then
      options := options.push ("move " ++ n,some (.move i dst))
    if target.ty == .word then
      for property in properties.names s.ty do
        if let .ok op := Check.resolveOp ctx.src operands.get ["read.place",target.name,s.name,property] then
          members := members.push (n ++ "." ++ property,some op)
    if projects then
      let .named name args := s.ty.referent | continue
      let some record := ctx.src.records.find? (·.name == name) | continue
      for field in record.fieldsAt args do
        if field.ty != target.ty.referent then continue
        let .ok (path,_) := FieldProjection.resolve ctx.src.records f.body.layoutSite s.ty [field.name] | continue
        members := members.push (project (n ++ "." ++ field.name) i path)
  for (text,op) in scalarLiterals dst target.ty do
    options := options.push (text,some op)
  return f.accept ctx dst (options ++ members)

/-- Try the named input first. Without a named match, a second
    admissible input makes the selection ambiguous. -/
@[specialize] private def select (name : String) (choices : List (String × α))
    (bind? : α → Option β) : Option (String × β) := do
  if let some value := choices.findSome? (fun (key,a) => if key == name then bind? a else none) then
    return (name,value)
  let mut only := none
  for (key,a) in choices do
    if let some value := bind? a then
      if only.isSome then failure
      only := some (key,value)
  only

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
  let (yes,no) ← (f.transfer ctx op).toOption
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
  let text := peer.spelling ++ "(" ++ String.intercalate ", " args.toList ++ ")?"
  let details := Thunk.mk fun _ =>
    let bindings := indices.toList.map fun i => slots[i]!.name
    let call := JsonOutput.object <| callInfo ctx.program.checked ctx.effects q ts bindings
    [("call",toJson call),("requirements",toJson (obligations.map fun r => Declarations.requirement false r.use))]
  return {text,details}

private def payloads (ctx : Context) (f : Frame) :=
  simple ctx f ++ ctx.peers.filterMap (call? ctx f)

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
  let names ← match kind with
    | .exit ok => do
      let some frame := logical | throw "return payload requires a logical procedure"
      pure (if ok then frame.success else frame.failure)
    | .assign n _ => pure [(bindings.lookup n).getD n]
    | _ => pure []
  let dests ← names.mapM (Check.slotIndex body)
  let exit? := if let .exit ok := kind then some ok else none
  let mut options : List Suggestion := []
  if let some live := site.live then
    let slots := body.slots.toArray
    let available := body.slots.zipIdx.filterMap fun (s,i) => do
      guard (live[i]!.present == some true)
      if let some (name,_) := aliases.find? (·.2 == s.name) then return (name,i)
      let name := Surface.Frame.inputLabel labels s.name
      guard ((labels.contains s.name || ctx.names.contains s.name) && (aliases.lookup name).isNone)
      return (name,i)
    let places := Check.Places.ofSlots slots
    let f : Frame := {
      worker := q, pc := site.pc, body, live, held := site.held.getD {}, slots, available, labels, places
      loans := Check.PlaceLoans.ofState places slots live
      logical? := logical, exits := exit?, destinations := dests }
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

/-- Value expressions use the Surface solver's nominal types and shadowing.
    A machine word with a different domain is not a candidate. -/
def valueReply (ctx : Context) (visible : List (String × String)) (v : Edits.Value) : Reply := Id.run do
  let ty := v.fn.result
  let range? := v.domain?.map fun d => (d.lower,d.upper)
  let display := fun n => ctx.typeNames.getD n n
  let spelling := ty.spelling
  let vars := visible.mergeSort (·.1 < ·.1)
  let mut names := vars.filterMap fun (n,t) => if t == spelling then some n else none
  if spelling == "Bool" then names := names ++ ["false","true"]
  if let some (lo,hi) := range? then names := names ++ (integerLiterals lo hi).map toString
  let mut options : Array Suggestion := names.toArray.map fun text => {text}
  for c in ctx.peers do
    let some v := c.value? | continue
    let f := v.fn
    if f.result != ty || !f.effects.isEmpty then continue
    let .function decl := f.decl.value | continue
    unless decl.params.all (·.mode == .value) do continue
    let some args := f.params.toList.mapM (fun (name,t) =>
      (select name vars (fun actual => guard (actual == t.spelling))).map Prod.fst) | continue
    let text := c.spelling ++ "(" ++ String.intercalate ", " args ++ ")"
    let details := Thunk.mk fun _ =>
      let call := Json.mkObj [("procedure",toJson c.spelling),
        ("parameters",toJson (f.params.map fun (name,t) => (name,display t.spelling))),
        ("effects",toJson (ctx.effects.report c.worker []))]
      [("call",call)]
    options := options.push {text,details}
  let fields := Thunk.mk fun _ =>
    let bounds := range?.map fun (lo,hi) => [Surface.Driver.integerJson lo,Surface.Driver.integerJson hi]
    let expected := Json.mkObj [("type",toJson (display spelling)),("bounds",toJson bounds)]
    [("expected",toJson [expected]),("visible",Json.mkObj (vars.map fun (n,t) => (n,toJson (display t))))]
  return ⟨options.toList,fields⟩

end Vive.Editor.Holes
