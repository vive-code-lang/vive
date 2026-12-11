-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Closures
import Vive.Compiler.Correspondence.Framed.Cases
import Vive.Compiler.Correspondence.Framed.Owners
import Vive.Compiler.Correspondence.Framed.Script
import Vive.Compiler.Correspondence.Framed.Statements
import Vive.Compiler.Correspondence.Framed.Loops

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
    if value.head?.any (fun t => [":",":="].contains t.val.text) then return ← after.insert (.letFn head body)
    match token.val.text, value with
    | "if", test => return ⟨none, choice test :: after.rest⟩
    | "else", [] => return ⟨some body, ← after.complete⟩
    | "else", next :: test =>
      unless next.val.text == "if" do throw "unexpected conditional alternative"
      return ⟨some [choice test], after.rest⟩
    | "while", test => after.insert (.loop site test body)
    | "let", _ | "edit", _ | "using", _ => after.insert (.letFn head body)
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
    | "on", [word] =>
      unless word.val.text == "fail" do throw "expected a refusal handler"
      after.insert (.handler site body)
    | kind, _ =>
      if head.getLast?.any (·.val.text == "=>") then return ← after.insert (.arm head.dropLast body)
      throw s!"line {site.line}: unsupported '{kind}' block"

/-- A bare conditional returns from either arm. A parenthesized
    conditional is one expression and shares a single exit. -/
private def returning? (value : Phrase) : Option Flow := do
  let first ← value.head?
  let site := first.val.toSite
  let result : Part := ⟨site.token "return", by simp [Surface.Site.token]⟩
  let finish := fun v => Flow.atom (result :: v)
  unless first.val.text == "if" do return finish value
  let ts := value.tokens.toArray
  let yes ← Surface.Frame.Logical.Conditional.boundary ts ["then"]
  let no ← Surface.Frame.Logical.Conditional.boundary ts ["else"]
  guard (yes < no && no+1 < ts.size)
  return .choose site ((value.take yes).drop 1)
    [finish ((value.take no).drop (yes+1))] [finish (value.drop (no+1))]

/-- Keep the marker in the header because `=>` declares an anonymous result. -/
private def valueFunction? (words : Phrase) : Option Flow := do
  let ts := words.tokens.toArray
  let eq ← ts.findIdx? (fun t => t.text == "=" || t.text == ":=")
  guard (Surface.Frame.Logical.Layout.Line.functionBody ts (eq+1))
  let marker ← Surface.Frame.Logical.bodyMarker? (ts.extract (eq+1) ts.size) true
  let split := eq+1+marker+1
  return .letFn (words.take split) [← returning? (words.drop split)]

private def statement (words : Phrase) : Flow :=
  match words with
  | a :: b :: rest =>
    if ["let","using"].contains a.val.text || [":",":="].contains b.val.text then (valueFunction? words).getD (.atom words)
    else if a.val.text == "on" && b.val.text == "fail" then recovery a.val.toSite rest else .atom words
  | _ => .atom words

private def collect : List Row → Core.Result Tail
  | [] => .ok ⟨none, []⟩
  | row :: rest => do
    let after ← collect rest
    match row with
    | .label name _ => after.insert (.label name)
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
    goto site done_
    mark site fail
    scopedBody body
    mark site done_

private def repeating (site : Site) (test : Phrase) (body : Read Unit) : Read Unit := do
  let again ← label
  let next ← label
  let done_ ← label
  mark site again
  iteration again done_ do
    condition test next done_
    mark site next
    body
  goto site again
  mark site done_

private def retry (site : Site) (body : Read Unit) : Read Unit := do
  let again ← label
  mark site again
  scopedBody do
    modify fun s => {s with scope := {s.scope with retry := some (Rescue.install again)}}
    body

def Statement.assigned : Statement → List String
  | .assign n false _ | .usingPlace ⟨n,_,some _⟩ _ false => [n.text]
  | .chain ns _ | .tuple ns false _ => ns.map (·.text)
  | .fields _ _ items => items.filterMap fun (_, field) =>
    match field with | .read n => some n.text | .write _ => none
  | .operation op _ => op.operands.take (Surface.Frame.wordResults op.target)
  | _ => []

/-- An implicit output mentioned in an assignment belongs to the
    procedure. A fresh result confined to one arm stays in that arm. -/
def assignments (ctx : SyntaxContext) : List Flow → List String
  | [] => []
  | head :: rest =>
    let assigned := match head with
      | .atom p => ((Statement.parse ctx p).toOption.map Statement.assigned).getD []
      | .choose _ _ yes no => assignments ctx yes ++ assignments ctx no
      | .each _ header body =>
        let inside := assignments ctx body
        match rangeHead ctx header with
        | .ok (_,src) =>
          src.inputs.binders.filterMap (fun b => if b.mode == .assign then some b.item.text else none) ++ inside
        | _ => inside
      | .scope body | .ambient body | .openRecord _ _ body | .arm _ body | .dispatch _ _ body
      | .repeatBody _ _ body | .loop _ _ body | .retry _ body
      | .handler _ body => assignments ctx body
      | _ => []
    assigned ++ assignments ctx rest

private def assigning (flow : List Flow) (act : Read α) : Read α := do
  let parser ← syntaxContext
  let shared := Thunk.mk fun _ => Std.HashSet.ofList (assignments parser flow)
  if let some l := (← read).source.body.logical then l.openings.forM namePlace
  withReader (fun ctx => {ctx with shared}) act

def interpret (flow : List Flow) (outer := false) : Read Unit :=
  match flow with
  | [] => pure ()
  | head :: rest => do
    match head with
    | .letFn header body =>
      let owned := header.head?.any (·.val.text == "using") &&
        !header[1]?.any (fun t => [":",":="].contains t.val.text)
      let key := if owned then Surface.Frame.Logical.Layout.Line.usingName header.tokens.toArray 0 else 0
      let ctx ← defineLocal (header.drop key) (assigning body (interpret body))
      return ← withReader (fun _ => ctx) do
        if owned then atom (header.take (key+1))
        interpret rest outer
    | .atom [] => pure ()
    | .atom words => atom words (outer && rest.isEmpty)
    | .label token =>
      modify fun s => {s with pastLabel := true}
      mark token.val.toSite (Surface.Frame.symbolText token.val)
    | .scope body => scopedBody (interpret body)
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
            | [.atom word] => Surface.Frame.literalResults? ctx.exits? (word.cursor ctx)
            | _ => none
          arms := arms.push (Arm.mk pattern (interpret commands) result)
        | _ => throw "expected a case arm"
      dispatch site subject arms.toList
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
    | .recover target => install target
    interpret rest outer

def readFlow (source : Frame.Source) : Core.Result (List Flow) := do
  let some rows := block source.body.tokens | throw "expected a retained framed block"
  shape rows

def meaning (source : Frame.Source) (origin : String) (flow : List Flow) : Core.Result Program := do
  let enclosing := match source.enclosing with
    | none => source
    | some (declaration, signature) => {source with declaration, signature, enclosing := none}
  let (ctx, state) := initial enclosing origin
  let site := source.body.tokens[0]!.toSite
  let (_, out) ← ((assigning flow (interpret flow true) *> endBody site).run ctx).run state
  if source.enclosing.isNone then return out.program
  let key := source.declaration.procedure.get!.name
  let some (_, worker) := out.workers.find? (·.1 == key) | throw s!"missing lexical closure '{key}'"
  return worker

def readProgram (s : Frame.Source) (origin : String) : Core.Result Program := do
  let flow ← readFlow s
  let program ← meaning s origin flow
  if CompleteSites flow program then return program
  throw "the ordered traversals or exits differ from their lexical scope"

theorem readProgram_lexical (run : readProgram s origin = .ok p) :
    ∃ flow, readFlow s = .ok flow ∧ meaning s origin flow = .ok p ∧ CompleteSites flow p := by
  unfold readProgram at run
  obtain ⟨flow, loaded, ran⟩ := Core.Result.bind_ok run
  obtain ⟨p', plan, done_⟩ := Core.Result.bind_ok ran
  split at done_
  · rename_i complete
    cases done_
    exact ⟨flow, loaded, plan, complete⟩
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
  exact ⟨outer,scope,body,prog,loc,member,source.parsed,source.targetAt,path_coordinates source.located⟩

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
