-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Closures
import Vive.Compiler.Correspondence.Framed.BlockValues
import Vive.Compiler.Correspondence.Framed.Owners
import Vive.Compiler.Correspondence.Framed.Script
import Vive.Compiler.Correspondence.Framed.Statements
import Vive.Compiler.Correspondence.Framed.Loops
import Vive.Compiler.Correspondence.Framed.Tasks

/-! Control syntax after layout. A statement keeps its complete operand
    phrase until lexical bindings are available. Branch alternatives are
    attached to their owning condition before interpreting a block. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)

private structure Tail where
  alternative : Option (List Flow)
  rest : List Flow

private def Tail.complete (tail : Tail) : Core.Result (List Flow) :=
  if tail.alternative.isNone then .ok tail.rest else .error "unexpected else"

private def Tail.insert (tail : Tail) (form : Flow) : Core.Result Tail := do
  return ⟨none, form :: (← tail.complete)⟩

private def recovery (site : Site) (instruction : Phrase) : Flow :=
  match instruction with
  | [head, name] =>
    if head.val.text == "goto" then .recover (Surface.Frame.symbolText name.val)
    else .handler site [.atom instruction]
  | _ => .handler site [.atom instruction]

/-- Splice scoped groups of match arms, preserving the lexical body of
    each alternative. Only the match's immediate groups are transparent. -/
private def flattenArms : List Flow → List Flow → List Flow
  | [], rest => rest
  | .scope body :: tail, rest => flattenArms body (flattenArms tail rest)
  | arm :: tail, rest => arm :: flattenArms tail rest
termination_by rows _ => sizeOf rows

private def form (head : Phrase) (body : List Flow) (after : Tail) : Core.Result Tail := do
  match head with
  | [] => after.insert (.scope body)
  | token :: value =>
    let site := token.val.toSite
    let choice := fun test => Flow.choose site test body (after.alternative.getD [])
    if Surface.Frame.Logical.Layout.Line.valueHeader head.tokens.toArray then
      return ← after.insert (.dispatch site head (flattenArms body []))
    if value.head?.any (fun t => [":",":="].contains t.val.text) then return ← after.insert (.letFn head body)
    match token.val.text, value with
    | "scope", [] =>
      let (jobs,tail) := Tasks.jobs body
      if jobs.isEmpty then return ← after.insert (.scope body)
      return ⟨none, .tasks token jobs tail (after.alternative.getD []) :: after.rest⟩
    | "if", test => return ⟨none, choice test :: after.rest⟩
    | "else", [] => return ⟨some body, ← after.complete⟩
    | "else", next :: test =>
      unless next.val.text == "if" do throw "unexpected conditional alternative"
      return ⟨some [choice test], after.rest⟩
    | "while", test => after.insert (.loop site test body)
    | "edit", _ | "using", _ => after.insert (.letFn head body)
    | "match", subject => after.insert (.dispatch site subject (flattenArms body []))
    | "case", pattern =>
      unless pattern.getLast?.any (·.val.text == "=>") do throw "expected case arrow"
      after.insert (.arm pattern.dropLast body)
    | "with", header =>
      if header.map (·.val.text) == ["ambient"] then return ← after.insert (.ambient body)
      after.insert (.openRecord site header body)
    | "for", header => after.insert (.each site header body)
    | "repeat", [] =>
      let .atom (k :: test) :: rest ← after.complete | throw "missing repeat condition"
      unless k.val.text == "until" do throw "missing repeat condition"
      return ⟨none, .repeatBody site (.post test) body :: rest⟩
    | "repeat", count => after.insert (.repeatBody site (.times count) body)
    | "retry", [] => after.insert (.retry site body)
    | "or", [] =>
      let [.atom miss,.atom evaluation] := body | throw "expected one evaluation with a fallback"
      after.insert (.fallback site miss evaluation)
    | "on", [word] =>
      unless word.val.text == "fail" do throw "expected a refusal handler"
      after.insert (.handler site body)
    | kind, _ =>
      if head.getLast?.any (·.val.text == "=>") then return ← after.insert (.arm head.dropLast body)
      throw s!"line {site.line}: unsupported '{kind}' block"

/-- A lexical expression body returns its expression once. -/
private def returning? (value : Phrase) : Option Flow := do
  let first ← value.head?
  let result : Part := ⟨first.val.toSite.token "return", by simp [Surface.Site.token]⟩
  return .atom (result :: value)

/-- Keep the marker in the header because `=>` declares an anonymous result. -/
private def valueFunction? (words : Phrase) : Option Flow := do
  let ts := words.tokens.toArray
  let eq ← ts.findIdx? (·.text == ":=")
  guard (Surface.Frame.Logical.Layout.Line.functionBody ts (eq+1))
  let marker ← Surface.Frame.Logical.bodyMarker? (ts.extract (eq+1) ts.size)
  let split := eq+1+marker+1
  return .letFn (words.take split) [← returning? (words.drop split)]

private def statement (words : Phrase) : Flow :=
  match words with
  | a :: b :: rest =>
    if b.val.text == ":" && rest.isEmpty then .label a
    else if a.val.text == "using" || [":",":="].contains b.val.text then (valueFunction? words).getD (.atom words)
    else if a.val.text == "on" && b.val.text == "fail" then recovery a.val.toSite rest else .atom words
  | _ => .atom words

private def collect : List Row → Core.Result Tail
  | [] => .ok ⟨none, []⟩
  | row :: rest => do
    let after ← collect rest
    match row with
    | .statement words _ => after.insert (statement words)
    | .block header _ body _ => form header (← (← collect body).complete) after

def shape (rows : List Row) : Core.Result (List Flow) := collect rows >>= Tail.complete

private def alternative (site : Site) (test : Phrase) (yes : Read Unit) (no : Option (Read Unit)) : Read Unit := do
  let pass ← label
  let fail ← label
  condition test pass fail
  mark site pass
  scopedBody yes
  match no with
  | none => mark site fail
  | some body =>
    let done_ ← label
    let joins ← fallsThrough
    if joins then goto site done_
    mark site fail
    scopedBody body
    if joins then mark site done_

private def repeating (site : Site) (test : Phrase) (body : Read Unit) : Read Unit := do
  let again ← label
  let next ← label
  let done_ ← label
  mark site again
  iteration again done_ do
    condition test next done_
    mark site next
    scopedBody body
  if ← fallsThrough then goto site again
  mark site done_

private def retry (site : Site) (body : Read Unit) : Read Unit := do
  let again ← label
  mark site again
  scopedBody do
    modify fun s => {s with scope := {s.scope with retry := some (Rescue.install again)}}
    body

private def openInputs : Read Unit := do
  (← read).source.body.logical.openings.forM namePlace

/-- An expression body has one synthetic return. Read its value with
    the lexical inputs, captures and earlier local functions in scope. -/
private def expressionType (body : List Flow) : Read String := do
  let [.atom (_ :: words)] := body | throw "expected a local expression body"
  openInputs
  let expr ← liftM (Phrase.read (← syntaxContext) words Surface.Frame.valueExpression)
  let ty ← initialHint expr true
  let ctx ← read
  ctx.calls.expressionResult (← get).scope.names.place ty expr (Surface.Frame.LocalCall.lender? ctx.localCalls) fun t args => do
    let args := args.toList.map fun v => (term v).toInput
    let some callee ← callee? t (args.head?.map Input.term) | return none
    let bound ← liftM (callee.arguments args)
    return some (callee.target.text,bound.actuals.map Input.term)

private def interpretAtom (words : Phrase) (resume : Read Unit := pure ()) : Read Unit := do
  let token :: tail := words | return ← resume
  if token.val.text == "yield" && !tail.any (fun t => t.val.text == "=" || t.val.text == ":=") then
    yieldValue token.val.toSite tail
    resume
  else atom words resume

def interpret (flow : List Flow) : Read Unit :=
  match flow with
  | [] => pure ()
  | head :: rest => do
    match head with
    | .letFn header body =>
      let owned := header.head?.any (·.val.text == "using") &&
        !header[1]?.any (fun t => [":",":="].contains t.val.text)
      let key := if owned then Surface.Frame.Logical.Layout.Line.usingName header.tokens.toArray 0 else 0
      let ctx ← defineLocal (header.drop key) (expressionType body) (openInputs *> interpret body)
      return ← withReader (fun _ => ctx) do
        if owned then atom (header.take (key+1))
        interpret rest
    | .atom words => interpretAtom words
    | .label token =>
      modify fun s => {s with pastLabel := true}
      mark token.val.toSite (Surface.Frame.symbolText token.val)
    | .scope body => scopedBody (interpret body)
    | .tasks head jobs yes no =>
      Tasks.group head.val.toSite jobs (interpret yes) (if no.isEmpty then none else some (interpret no))
    | .ambient body => scopedBody do
      modify fun st => {st with scope := {st.scope with ambient := true}}
      interpret body
    | .dispatch site subject body =>
      let ctx ← syntaxContext
      let mut arms := #[]
      for h : arm in body do
        match arm with
        | .arm pattern commands =>
          have lt : sizeOf commands < sizeOf body := by
            have h := List.sizeOf_lt_of_mem h
            simp at h
            omega
          let result := match commands with
            | [.atom word] => Surface.Frame.literalResults? ctx.exits (word.cursor ctx)
            | _ => none
          arms := arms.push (Arm.mk pattern (interpret commands) result)
        | _ => throw "expected a case arm"
      matched site subject arms.toList
    | .arm .. => throw "case outside a match"
    | .openRecord _ header body => openRecord header (interpret body)
    | .choose site test yes no =>
      alternative site test (interpret yes) (if no.isEmpty then none else some (interpret no))
    | .loop site test body => repeating site test (interpret body)
    | .each site header body => each site header fun src => do
      src.inputs.fields.forM namePlace
      if let some (site,test) := src.test then alternative site test (interpret body) none
      else interpret body
    | .repeatBody site ending body => repeatBody site ending (interpret body)
    | .retry site body => retry site (interpret body)
    | .handler site body => handler site (scopedBody (interpret body))
    | .fallback site miss evaluation =>
      let rescue := (← get).scope.rescue
      handler site (scopedBody (atom miss))
      interpretAtom evaluation (modify fun s => {s with scope.rescue := rescue})
    | .recover target => install target
    interpret rest

def readFlow (source : Frame.Source) : Core.Result (List Flow) := do
  let some rows := block source.body.tokens | throw "expected a retained framed block"
  shape rows

/-- Only a projected child needs a closed invocation to recover a sibling
    window. Other lexical bodies resolve calls when building the script. -/
def enclosing (s : Frame.Source) : Frame.Source :=
  let frame := s.enclosing.getD (s.declaration,s.signature)
  let projected := s.slice?.isSome
  {s with declaration := frame.1, signature := frame.2, enclosing := none
          params := if projected then s.params else []
          inst := if projected then s.inst else []
          inheritedProgress := projected && s.inheritedProgress
          resolve := if projected then s.resolve else some}

structure Family where
  parent : Program
  workers : Array (String × Program)

def interpretFamily (s : Frame.Source) (origin : String) (flow : List Flow) : Core.Result Family := do
  let (ctx, state) := initial s origin
  let site := s.body.tokens[0]!.toSite
  let (_, out) ← ((openInputs *> interpret flow *> endBody site).run ctx).run state
  return ⟨out.program,out.workers⟩

def Family.select (s : Frame.Source) (family : Family) : Core.Result Program := do
  if s.enclosing.isNone then return family.parent
  let key := s.declaration.procedure.get!.name
  let some (_, worker) := family.workers.find? (·.1 == key) | throw s!"missing lexical closure '{key}'"
  return worker

def meaning (s : Frame.Source) (origin : String) (flow : List Flow) : Core.Result Program := do
  (← interpretFamily (enclosing s) origin flow).select s

def readFamily (s : Frame.Source) (origin : String) : Core.Result (List Flow × Family) := do
  let flow ← readFlow s
  return (flow,← interpretFamily s origin flow)

def selectProgram (s : Frame.Source) (family : Core.Result (List Flow × Family)) : Core.Result Program := do
  let (flow,family) ← family
  let program ← family.select s
  if CompleteSites flow program then return program
  throw "the ordered traversals or exits differ from their lexical scope"

def readProgram (s : Frame.Source) (origin : String) : Core.Result Program :=
  selectProgram s (readFamily (enclosing s) origin)

theorem readProgram_specialize {s : Frame.Source} (plain : s.slice? = none) (types : List Core.Ty) :
    readProgram (s.specialize []) origin = readProgram (s.specialize types) origin := by
  have same : enclosing (s.specialize []) = enclosing (s.specialize types) := by
    simp only [enclosing,Frame.Source.specialize,plain]
    rfl
  rw [readProgram,readProgram,same]
  rfl

theorem readProgram_lexical (run : readProgram s origin = .ok p) :
    ∃ flow, readFlow s = .ok flow ∧ meaning s origin flow = .ok p ∧ CompleteSites flow p := by
  unfold readProgram selectProgram at run
  obtain ⟨pair,loaded,ran⟩ := Core.Result.bind_ok run
  obtain ⟨flow,body,loaded⟩ := Core.Result.bind_ok loaded
  obtain ⟨family,made,paired⟩ := Core.Result.bind_ok loaded
  cases paired
  obtain ⟨p',plan,done_⟩ := Core.Result.bind_ok ran
  split at done_
  · rename_i complete
    cases done_
    exact ⟨flow,body,by rw [meaning,made]; exact plan,complete⟩
  · contradiction

def script (s : Frame.Source) (input : Core.Checked) (name origin : String) : Core.Result Frame.Script := do
  (← readProgram s origin).script s input name origin

theorem script_eq {name origin : String} (plan : readProgram s origin = .ok p) :
    script s input name origin = p.script s input name origin := by
  unfold script
  rw [plan]
  rfl

theorem script_read {s : Frame.Source} {input : Core.Checked} {target origin : String} {built : Frame.Script}
    (run : script s input target origin = .ok built) :
    ∃ flow p, readFlow s = .ok flow ∧ meaning s origin flow = .ok p ∧ CompleteSites flow p ∧
      p.script s input target origin = .ok built := by
  obtain ⟨p, plan, done_⟩ := Core.Result.bind_ok run
  obtain ⟨flow, loaded, interpreted, complete⟩ := readProgram_lexical plan
  exact ⟨flow,p,loaded,interpreted,complete,done_⟩

/-- A resident editor selected from this program has an original
    assignment at its enclosing lexical path. Its address recovers
    the written selectors and the right-hand expression is retained. -/
theorem readProgram_resident (made : readProgram s origin = .ok p)
    (generated : p.origin = .resident source rowTy valueTy) :
    ∃ flow scope, readFlow s = .ok flow ∧ meaning s origin flow = .ok p ∧
      scopeAt flow p.scopePath = some scope ∧ source.header ∈ (sites scope).statements.toList ∧
      Statement.parse source.parser source.header = .ok (.write source.target source.value source.update) ∧
      source.path.rebuild = requested source.target ∧
      (term (requested source.target)).coordinates.toList.map Input.term = source.path.coordinates := by
  obtain ⟨outer,body,prog,complete⟩ := readProgram_lexical made
  obtain ⟨scope,loc,_⟩ := complete.atScope
  have member := complete.2
  simp only [HasOrigin,generated,loc,Option.map_some,Option.getD_some] at member
  exact ⟨outer,scope,body,prog,loc,member,source.parsed,source.targetAt,source.located.elim fun _ hit => path_coordinates hit⟩

/-- Each projected formal comes from an indexed edit in the expanded
    invocation. Its handler belongs to the enclosing lexical scope. -/
theorem readProgram_relay (made : readProgram s origin = .ok p)
    (generated : p.origin = .relay call) (part : (field,path) ∈ EditCall.paths call.inputs) :
    ∃ flow scope slot marker, readFlow s = .ok flow ∧ meaning s origin flow = .ok p ∧
      scopeAt flow p.scopePath = some scope ∧
      (sites scope).mentions call.written.toSite ∧
      slot.formal = field ∧ marker.text = "edit" ∧
      (slot,Surface.Expr.unary marker path.written) ∈ call.inputs.inputs.zip call.inputs.expanded := by
  obtain ⟨outer,body,prog,complete⟩ := readProgram_lexical made
  obtain ⟨scope,loc,_⟩ := complete.atScope
  have member := complete.2
  simp only [HasOrigin,generated,loc,Option.map_some,Option.getD_some] at member
  obtain ⟨slot,op,named,edit,at_⟩ := EditCall.paths_written part
  exact ⟨outer,scope,slot,op,body,prog,loc,member,named,edit,at_⟩

end Vive.Compiler.Correspondence.Framed
