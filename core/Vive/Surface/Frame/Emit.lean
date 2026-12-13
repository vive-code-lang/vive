-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call
import Vive.Surface.Frame.State

/-! Build a located procedure. Scopes restore lexical names, retain new
    slots and emit pending cleanup on each control-flow exit. -/
namespace Vive.Surface.Frame

/-- Repeated uses share a private declaration. A module key covers only
    workers independent of the enclosing type parameters. Retain the
    lexical name so source replay can recover the first parent. -/
def internWorker (kind : WorkerKind) (suffix : String)
    (make : WorkerName → State → Except String Source.Declaration) (identity := suffix)
    (moduleKey? : Option String := none) : Compile WorkerName := do
  let s ← get
  let key := (kind,identity)
  if let some worker := s.generated[key]? then return worker
  let worker := s.workerName kind suffix moduleKey?
  let decl ← liftM <| make worker s
  let decl := if moduleKey?.isSome && s.calls.parameters.isEmpty then
      {decl with sourceName? := some (s.workerName kind suffix).stem}
    else decl
  modify fun st => {st with helpers := st.helpers.push decl, generated := st.generated.insert key worker}
  return worker

private def fresh : Compile String := do
  let st ← get
  let mut i := st.serial
  while st.reserved.contains s!"_frame{i}" do i := i+1
  modify fun s => {s with serial := i+1}
  return s!"_frame{i}"

def freshLabel := fresh

def State.mark (s : State) := s.closing.head?.map (·.id) |>.getD 0

def closeOnExit (site : Site) (words : List String) (onSuccess := true) : Compile Unit :=
  modify fun s =>
    let id := s.lastClose + 1
    {s with lastClose := id, closing := ⟨id,words,onSuccess,site⟩ :: s.closing}

/-- Fall through new actions in unwind order, stopping at the first
    previously emitted tail or the handler's lexical boundary. -/
def recoveryTarget (target : Recovery) : Compile String := do
  let mut chain := #[]
  let mut resume := target.label
  for step in (← get).closing do
    if step.id == target.keep then break
    let key := (step.id, target)
    if let some label := (← get).cleanups[key]? then
      resume := label
      break
    let label ← freshLabel
    modify fun s => {s with cleanups := s.cleanups.insert key label}
    chain := chain.push (label,step)
  let some (entry,_) := chain[0]? | return resume
  modify fun s => {s with cleanupBodies := s.cleanupBodies.push (chain,resume)}
  return entry

private def failureTarget : Compile (Option String) := do
  let st ← get
  let target ← recoveryTarget (st.recoveryLabel.getD ⟨st.failureLabel,0⟩)
  return if target.isEmpty then none else some target

def State.refusal? (s : State) : Option String :=
  ((Pass.finish failureTarget s).toOption.bind (·.1))

/-- Select a fault only for the operation on already evaluated operands.
    Leave the enclosing refusal handler in force for calls and bounds checks. -/
@[inline] def numericChecks (site : Site) (checked : Bool) (action : Compile α) : Compile α := do
  unless checked && (← get).logical.any (·.arithmetic.word == .trap) do return ← action
  let saved := (← get).recoveryLabel
  let label ← freshLabel
  modify fun s => {s with recoveryLabel := some ⟨label,0⟩, faults := s.faults.push (site,label)}
  let result ← action
  modify fun s => {s with recoveryLabel := saved}
  return result

/-- Repeated uses can strengthen a shared capture to exclusive access or
    ownership. Only places resolved in the enclosing lexical scope participate. -/
def captureUse (n : String) (mode : CallMode) : Compile Unit := do
  let st ← get
  unless st.outer.contains n do return
  let previous := st.captures[n]?
  let mode := if mode == .take || previous == some .take then CallMode.take
    else if mode == .edit || previous == some .edit then .edit else .read
  if previous != some mode then
    modify fun s => {s with captures := s.captures.insert n mode}

private def lexicalCall (target : String) (binding : Source.Call) : Compile (Option (String × Source.Call)) := do
  let st ← get
  let closure := st.localCalls[target]?
  let args := binding.operands.getD []
  unless st.outer.isEmpty do
    if let some c := st.calls.find? (Source.Targets.name target) then
      if args.contains "=>" then
        let inputs ← liftM (Source.Call.resultArguments args)
        for (f,(n,dst)) in c.frame.formals.zip inputs do
          if let some out := dst then
            captureUse n .read
            captureUse out .edit
          else captureUse n (c.captureMode f)
      else
        for (f,n) in c.frame.formals.zip args do captureUse n (c.captureMode f)
    if let some fn := closure then
      for (n,mode) in fn.actuals do captureUse n mode
  return closure.map fun fn =>
    (fn.target, {binding with operands := some (args ++ fn.actuals.map Prod.fst)})

/-- Every call spelling resolves the same lexical worker. Preserve the
    policy and both continuations when the call still has textual operands. -/
private def lexicalInstruction (ins : Source.Instruction) : Compile Source.Instruction := do
  match ins with
  | .invoke call =>
    if let some (target,binding) ← lexicalCall call.target call.binding then
      return .invoke {call with target,binding}
  | .text ("drop" :: n :: _) | .text ("clear" :: n :: _) | .text ("move" :: n :: _) =>
    captureUse n .take
  | .text ("pack" :: _ :: args) | .text ("inject" :: _ :: _ :: args) =>
    for n in args do captureUse n .take
  | .text (op :: name :: rest) =>
    if Source.Call.direct op then
      let (args,edge) := rest.span fun s => s != "?" && s != "else" && s != "->"
      if let some (target,binding) ← lexicalCall name (Source.Call.parse args) then
        return .text (op :: target :: (binding.words ++ edge))
  | _ => pure ()
  return ins

private def append (site : Site) (content : Source.Instruction) : Compile Unit := do
  let st ← get
  let content ← if st.outer.isEmpty && st.localCalls.isEmpty then pure content else lexicalInstruction content
  modify fun s => {s with newlyDeclared := [], lines := s.lines.push ⟨site.line,content,s.file,site.column⟩}

def emitCall (site : Site) (target : String) (args : List String) (edge : Core.Check.Continuation) : Compile Unit := do
  let mut continuation := edge
  if edge matches .propagate then
    if let some label ← failureTarget then continuation := .otherwise label
  append site (.invoke ⟨target,Source.Call.parse args,continuation⟩)

def emit (site : Site) (words : List String) : Compile Unit := do
  if words.getLast? == some "?" then
    if let some label ← failureTarget then return ← append site (.ofWords (words.dropLast ++ ["else",label]))
  append site (.ofWords words)

/-- The binary form groups joined refusals and untouched launch refusal.
    Core still checks the complete incoming frame on each of these edges. -/
def emitBranch (site : Site) (words : List String) (yes no : String) : Compile Unit :=
  emit site (words ++ ["->",yes,no] ++ (if words.head? == some "parallel" then [no,no,no] else []))

/-- A fresh slot created for a call result begins vacant each time
    control reaches that declaration. A refusal has the callee's usual
    occupancy, including when a loop revisits the call. -/
def beginResult (site : Site) (slot ty : String) (scratch := false) : Compile Unit := do
  let st ← get
  if st.calls.clearOnReentry st.shapes ty (st.logical.bind (·.floatParam)) st.singleVisit scratch then
    emit site ["clear",slot]

def emitFailure (site : Site) : Compile Unit := do
  let st ← get
  let target := st.recoveryLabel.getD ⟨st.failureLabel,0⟩
  for step in st.closing.takeWhile (·.id != target.keep) do emit site step.words
  if target.label.isEmpty then emit site ["return","err"] else emit site ["jump",target.label]

def closeTo (mark : Nat) (failing := false) : Compile Unit := do
  for step in (← get).closing do
    if step.id == mark then break
    if failing || step.onSuccess then emit step.site step.words

private def localSlot (name ty : String) (source : Option String := none) : Compile Unit := do
  let word := if ty.isEmpty then name else name ++ ":" ++ ty
  let word := source.elim word (fun symbol => word ++ "=" ++ symbol)
  modify fun st => {st with locals := st.locals.push word, types := st.types.insert name ty}

def freshSlot (ty : String) : Compile String := do
  let n ← fresh
  localSlot n ty
  return n

def integerInto (site : Site) (promotion : Option Core.IntDomain) (dst src : String) : Compile Unit := do
  if promotion.any (·.unrestricted) then emit site ["int.bits",dst,src]
  else emit site ["int.cast",dst,src,"?"]

def promoteInteger (site : Site) (src ty : String) (domain : Core.IntDomain) : Compile String := do
  let out ← freshSlot ty
  integerInto site (some domain) out src
  return out

def freshWord := freshSlot "word"

/-- A nonzero test consumes this word before either continuation runs.
    The final operator runs after both operands finish. No loan or cleanup
    names this word, and concurrent workers have their own frames. -/
def conditionWord : Compile String := do
  if let some dst := (← get).conditionSlot then return dst
  let dst ← freshWord
  modify fun s => {s with conditionSlot := some dst}
  return dst

/-- Introduce a lexical name after its backing slot has been selected. -/
def nameLocal (name : Token) (n : String) (localOnly := true) : Compile Unit := do
  if (← get).scope.contains name.text then problem name s!"duplicate local '{name.text}'"
  modify fun s => {s with
    newlyDeclared := if localOnly then n :: s.newlyDeclared else s.newlyDeclared
    -- An implicit destination need not occur among the reserved source tokens.
    reserved := s.reserved.insert name.text
    bindings := s.bindings.insert name.text n
    scope := s.scope.insert name.text
    cursor := {s.cursor with placeNames := s.cursor.placeNames.insert name.text, fieldNames := s.cursor.fieldNames.erase name.text}}

def localStorage (name : Token) (ty : String) (source : Option String := none) : Compile String := do
  let st ← get
  let n ← if st.nested || st.types.contains name.text || privateName name.text then fresh else pure name.text
  localSlot n ty source
  if source.isNone then modify fun s => {s with newlyDeclared := n :: s.newlyDeclared}
  return n

def declare (name : Token) (ty : String) (source : Option String := none) : Compile String := do
  let n ← localStorage name ty source
  nameLocal name n false
  return n

/-- A first assignment introduces a procedure-wide name. A generated
    private name receives fresh storage, like a block-local shadow. -/
def implicitLocal (n : Token) (dst ty : String) : Compile String := do
  let place ← if privateName n.text then fresh else pure dst
  localSlot place ty
  modify fun s => {s with
    newlyDeclared := place :: s.newlyDeclared
    scope := if s.nested then s.scope else s.scope.insert n.text
    cursor := {s.cursor with procedureNames := s.cursor.procedureNames.insert n.text place}}
  return place

def fallsThrough : Compile Bool := do
  let some line := (← get).lines.back? | return true
  return match line.words.head? with
    | some "return" | some "jump" | some "fault" | some "tail" => false
    | _ => true

def withScope (action : Compile α) : Compile α := do
  let {bindings,scope,nested,closing,recoveryLabel,calls,localCalls,cursor := {placeNames, fieldNames,values?,..},..} ← get
  modify fun s => {s with scope := {},nested := true}
  let result ← action
  modify fun s => {s with
    bindings, scope, nested, closing, recoveryLabel, calls, localCalls
    cursor := {s.cursor with placeNames, fieldNames,values?}}
  return result

def scopedBody (body : Compile Unit) : Compile Unit := withScope do
  -- Retain the mark alone. Keeping the state alive copies the output on each block.
  let keep ← State.mark <$> get
  body
  if (← get).mark != keep && (← fallsThrough) then closeTo keep

/-- The frame reader has reserved the body's token spellings for fresh
    names. Only matching type families need a provider query. A short
    procedure chosen from an open family can also become a constructor. -/
private def State.typeQueries (s : State) (header : Option (List String)) : Option (List String) := Id.run do
  let types := s.calls.nominals
  let mut seen := s.missingTypes.insertMany (header.getD [])
  if !types.prefixes.isEmpty then
    for name in s.reserved do
      unless Lexer.letter (Lexer.byteAt name 0) do continue
      let call := s.missingCalls.contains name || s.missingTypes.contains name
      seen := types.queries name seen call
  return if seen.isEmpty then none else some seen.toList

def State.procedureBody (s : State) (declaration : Source.Declaration) : Source.Declaration := Id.run do
  let start := s.cursor.tokens[0]!.toSite
  let file := s.file
  let mut lines := #[]
  if !s.locals.isEmpty then lines := lines.push ⟨start.line,"locals" :: s.locals.toList,file,start.column⟩
  if s.matchGuards.isEmpty then lines := lines ++ s.lines
  else
    for h : i in [:s.lines.size] do
      if let some guardLines := s.matchGuards[i]? then lines := lines ++ guardLines
      lines := lines.push s.lines[i]
  return {declaration with
    body := lines
    labelPlaces := s.labelPlaces
    labelCleanup? := if s.labelCleanup.isEmpty then none else some s.labelCleanup
    wordArithmetic := s.logical.map (·.arithmetic)
    missingCalls? := if s.missingCalls.isEmpty then none else some s.missingCalls.toList
    missingTypes? := s.typeQueries declaration.missingTypes?
    memberLookups? := if s.memberLookups.isEmpty then none else some s.memberLookups.toList}

end Vive.Surface.Frame
