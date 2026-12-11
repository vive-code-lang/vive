-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Surface.Concurrency.Dispatch
import Vive.Surface.Control
import Vive.Surface.Lowering.Expressions

namespace Vive.Surface
open Vive.Source (Line)
open Lowering Lowering.Expressions

private def assignTo (s : Site) (place : String) (v : Value) : Emit Unit := do
  if place != v.operand then emit s ["set",place,v.operand]

private partial def statements (xs : Array Stmt) : Emit Bool := do
  let mut falls := true
  for st in xs do
    unless falls do problem st.site "S_UNSUPPORTED" "unreachable statement"
    if (← get).observed.isSome then
      modify fun b => {b with observed := b.observed.map fun o => {o with starts := o.starts.push (st.site.key,b.lines.size)}}
    if (← read).hasOwners then
      if let some alive ← Ownership.emitStatement? value statements publish st then
        falls := alive
        continue
    match st with
    | .assignField .. | .unpack .. | .patternBind .. | .matchValue .. =>
      let some alive ← Aggregate.statement? value statements st | problem st.site "S_UNSUPPORTED" "statement requires a declared aggregate, owner, provider or task"
      falls := alive
    | .capture name expr => hostCapture value name expr
    | .taskScope group block =>
      falls ← Concurrency.concurrencyStatement value statements group block
    | .ret s none => jump s (← refusal); falls := false
    | .ret s (some expr) =>
      let dest ← match expr with
        | .call n _ => returnPlaces? n
        | _ => pure none
      publish s (← valueInto expr dest)
      falls := false
    | .bind t _ e =>
      let v ← value e
      bindResult t v
      unless (← read).assigned.contains t.text do forwardFacts (← findVar t).name v.operand
    | .assign t e =>
      let prior ← findVar t
      if prior.immutable then problem t.toSite "S_CONTROL" "count iteration indices cannot be assigned"
      let v ← typed t.toSite (← value e) prior.kind
      Aggregate.assignWords t.toSite prior.operands v.operands
      modify fun b => {b with bounds := b.bounds.afterWrite}
    | .store t idx rhs =>
      let root ← findVar t
      unless root.kind == .mutableBytes do problem t.toSite "S_VIEW" "byte store requires an edit root"
      let i ← typed idx.site (← value idx) .word
      let v ← typed rhs.site (← Observe.hold i (value rhs)) .word
      if let some n := v.literal then
        if n > 255 then problem rhs.site "S_CONSTANT" "byte literal must be within 0..255"
      emit t.toSite ["bytes.store",root.name,i.operand,v.operand,"else",← refusal]
    | .transfer t =>
      let some (stop,next) := (← read).loops | problem t.toSite "S_CONTROL" s!"{t.text} outside a loop"
      jump t.toSite (if t.text == "break" then stop else next); falls := false
    | .branch cond yes no =>
      if let #[.ret _ none] := yes then
        let good ← fresh
        let (_,onNext) ← condition cond (← refusal) good
        mark cond.site good; modify fun b => {b with bounds := onNext}
        falls ← withScope (statements no)
        continue
      let y ← fresh; let n ← fresh
      let before := (← get).bounds
      let (good,bad) ← condition cond y n
      mark cond.site y; modify fun b => {b with bounds := good}
      let initial := (← get).toCleanup
      let fy ← withScope (statements yes)
      let afterYes := (← get).bounds
      if no.isEmpty then
        mark cond.site n; modify fun b => {b with bounds := if fy then before.afterWrite else bad}
      else
        let join_ ← fresh
        if fy then jump cond.site join_
        let yesCleanup := (← get).toCleanup
        mark cond.site n; modify fun b => {b with bounds := bad,toCleanup := initial}
        let fn_ ← withScope (statements no)
        falls := fy || fn_
        if fy then
          mark cond.site join_
          modify fun b => {b with toCleanup := yesCleanup}
        modify fun b => {b with bounds := if fy && fn_ then before.afterWrite else if fy then afterYes else b.bounds}
    | .loop cond body =>
      let test ← fresh; let execute ← fresh; let stop ← fresh
      let before := (← get).bounds.afterWrite
      modify fun b => {b with bounds := before}
      mark cond.site test; let (entered,_) ← condition cond execute stop
      mark cond.site execute; modify fun b => {b with bounds := entered}
      let alive ← withReader (fun c => {c with loops := some (stop,test)}) (withScope (statements body))
      if alive then jump cond.site test
      mark cond.site stop; modify fun b => {b with bounds := before}
    | .count t endpoint body =>
      let s := t.toSite
      let v ← typed endpoint.site (← value endpoint) .word
      let bound ← slot; assignTo s bound v
      let i ← slot; emit s ["set",i,"0"]
      let test ← fresh; let execute ← fresh; let step ← fresh; let stop ← fresh
      mark s test
      if (← get).observed.isSome then
        Observe.predicate "<" i bound (.condition (.result execute stop))
        modify fun st => {st with observed := st.observed.map fun o =>
          {o with counts := o.counts.push ⟨t,"0",bound,i,test,some execute,step,stop,none,none⟩}}
      emit s ["lt",i,bound,"->",execute,stop]; mark s execute
      let before := (← get).bounds.afterWrite
      modify fun b => {b with bounds := before}
      let _ ← withReader (fun c => {c with loops := some (stop,step)}) <| withScope do
        bind t {name := i, kind := .word, immutable := true}; statements body
      mark s step; emit s ["add",i,i,"1"]; jump s test; mark s stop
      modify fun b => {b with bounds := before}
    | _ => problem st.site "S_UNSUPPORTED" "statement requires a declared aggregate, owner, provider or task"
  return falls

/-- The entry check range excludes ownership setup and mutable parameter copies.
    It names only the guards required by callers with raw physical frames. -/
structure ProcedureGroup where
  declarations : Array Source.Declaration
  entryChecks : Std.Range

structure CompiledBody where
  lines : Array Source.Line
  helpers : Array Source.Declaration
  entryChecks : Std.Range
  observed : Option Frame.Observed := none

/-- A module declaration, or a package implementation of a shared declaration, supplies
    a typed body and its physical frame. Calls, refusals and publication use this layout. -/
def compileBody (path : String) (types : TypeEnv) (fn : CheckedFunction) (layout : ProcedureLayout)
    (links : Std.HashMap String ProcedureLayout) (providers : Std.HashMap String Provider.CallPlan := {})
    (procedureNames : Option (Std.HashSet String) := none)
    (ownerOperands : SiteMap (Array (Option Ownership.OperandTemp)) := {}) (observe := false) :
    Except String CompiledBody := do
  let start := fn.decl.name.toSite
  let body ← match fn.decl.value with
    | .function {body := .statements body,..} | .implements _ body => pure body
    | _ => failAt path start "S_SIGNATURE" "expected a function implementation"
  let assigned := writes body
  let reserved := Std.HashSet.ofList (layout.frame.formals.map (·.name))
  let compile : Emit Std.Range := do
    if (← read).hasOwners then Ownership.enter start fn layout
    let first := (← get).lines.size
    unless layout.checkedInputs do
      for ((_,ty),places) in fn.params.zip layout.inputs do
        if (kindOf types ty).isWordValue then
          Aggregate.guardValue guardScalar start ty places
    let past := (← get).lines.size
    for ((name,ty),places) in fn.params.zip layout.inputs do
      let kind := kindOf types ty
      let mut homes := places
      if assigned.contains name && kind.isWordValue then
        homes ← places.mapM fun old => do
          let home ← slot
          moveTo start home old
          return home
      let upper := match types.domain ty with
        | some d => if d.lower >= 0 then d.upper.toNat else limit
        | none => if kind == .boolean then 1 else limit
      bind (start.token name) {name := homes[0]!, tail := homes.extract 1 homes.size, type := some ty, kind, upper}
    if ← statements body then problem start "S_RETURN" "a value procedure must return on every path"
    emitReleases
    if (← get).refusalUsed then
      mark start "_refused"
      emit start (if layout.exits.isSome then ["fault"] else ["return","err"])
    return [first:past]
  let c : Context := {
    path, name := fn.decl.name.text, peers := {}, reserved, result := layout.outputs[0]?.getD ""
    assigned, types, fn := some fn, layout, links, providers, procedureNames, ownerOperands
    hasOwners := !types.resources.isEmpty || !types.ownerTypes.isEmpty || !types.privateCarriers.isEmpty
    hasHosts := fn.params.any fun (_,t) => t matches .host _ | .hostSlice _
  }
  let (entryChecks,b) ← Pass.finish (compile.run c) {observed := if observe then some {} else none}
  let locals := if b.locals.isEmpty then #[] else #[{number := start.line,column := start.column,file := some path,content := "locals"::b.locals.toList : Line}]
  return ⟨locals ++ fallthrough b.lines,b.helpers,entryChecks,b.observed⟩

def compileProcedure (path : String) (types : TypeEnv) (fn : CheckedFunction) (layout : ProcedureLayout)
    (links : Std.HashMap String ProcedureLayout) (providers : Std.HashMap String Provider.CallPlan := {})
    (procedureNames : Option (Std.HashSet String) := none)
    (ownerOperands : SiteMap (Array (Option Ownership.OperandTemp)) := {}) :
    Except String ProcedureGroup := do
  if let .function {body := .framed p lines,..} := fn.decl.value then
    let lines ← lines.mapM fun ln => do
      let content ← Source.Targets.mapInstruction ln.content fun n => pure ((links[n]?).map (·.name) |>.getD n)
      return {ln with content}
    let d := layout.declaration path fn.decl.name.toSite lines
    let d := if p.cold then {d with header := {d.header with content := (d.header.words.takeWhile (· != "in")) ++ "cold" :: (d.header.words.dropWhile (· != "in"))},
                                     procedure := some {d.procedure.get! with cold := true}} else d
    return ⟨#[d],[0:0]⟩
  let body ← compileBody path types fn layout links providers procedureNames ownerOperands
  let decl := layout.declaration path fn.decl.name.toSite body.lines
  return ⟨#[{decl with sourceSlots := layout.sourceSlots fn}] ++ body.helpers,body.entryChecks⟩

def lowerProcedureGroup (path : String) (types : TypeEnv) (fn : CheckedFunction) (layout : ProcedureLayout)
    (links : Std.HashMap String ProcedureLayout) (providers : Std.HashMap String Provider.CallPlan := {})
    (ownerOperands : SiteMap (Array (Option Ownership.OperandTemp)) := {}) :
    Except String (Array Source.Declaration) := do
  return (← compileProcedure path types fn layout links providers none ownerOperands).declarations

def lowerProcedure (path : String) (types : TypeEnv) (fn : CheckedFunction) (layout : ProcedureLayout)
    (links : Std.HashMap String ProcedureLayout) (providers : Std.HashMap String Provider.CallPlan := {}) :
    Except String Source.Declaration := do
  return (← lowerProcedureGroup path types fn layout links providers)[0]!

end Vive.Surface
