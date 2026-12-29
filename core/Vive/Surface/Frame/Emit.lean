-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call
import Vive.Source.StorageOps
import Vive.Source.Selectors
import Vive.Source.Procedure
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.State

/-! Build a located procedure. Scopes restore lexical names, retain new
    slots and emit pending cleanup on each control-flow exit. -/
namespace Vive.Surface.Frame

/-- Repeated uses share a private declaration. A module key covers only
    workers independent of the enclosing type parameters. Retain the
    lexical name so source replay can recover the first parent. -/
def internWorker (kind : WorkerKind) (suffix : String)
    (make : WorkerName → State → Except String Source.Declaration) (identity := suffix)
    (shared := kind == .exchange) : Compile WorkerName := do
  let s ← get
  let key := (kind,identity)
  if let some worker := s.generated[key]? then return worker
  let moduleKey? := if shared then some identity else none
  let worker := s.workerName kind suffix moduleKey?
  let decl ← liftM <| make worker s
  let decl := if shared && s.calls.parameters.isEmpty then
      {decl with sourceName? := some (s.workerName kind suffix).stem}
    else decl
  modify fun st => {st with helpers := st.helpers.push decl, generated := st.generated.insert key worker}
  return worker

private def fresh : Compile String := modifyGet fun s => Id.run do
  let taken := s.reserved
  let format := fun i : Nat => "_frame" ++ toString i
  let mut i := s.serial
  let mut name := format i
  while taken.contains name do
    i := i+1
    name := format i
  return (name,{s with serial := i+1})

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

def refusalTarget : Compile (Option String) := do
  let st ← get
  let target ← recoveryTarget (st.recoveryLabel.getD ⟨st.failureLabel,0⟩)
  return if target.isEmpty then none else some target

def State.refusal? (s : State) : Option String :=
  ((Pass.finish refusalTarget s).toOption.bind (·.1))

/-- Select a fault only for the operation on already evaluated operands.
    Leave the enclosing refusal handler in force for calls and bounds checks. -/
@[inline] def numericChecks (site : Site) (checked : Bool) (action : Compile α) : Compile α := do
  unless checked && (← get).logical.arithmetic.word == .trap do return ← action
  let saved := (← get).recoveryLabel
  let label ← freshLabel
  -- A trap unwinds live slots. Refusal would first reassemble a consuming opening.
  modify fun s => {s with recoveryLabel := some ⟨label,s.mark⟩,
                          faults := s.faults.push (site,label,s.closing)}
  let result ← action
  modify fun s => {s with recoveryLabel := saved}
  return result

/-- A storage primitive normally writes its first place. Tests only
    read, and transfers and exchanges can affect other operands.
    Resolve the places before applying these capture modes. -/
def CallMode.updates (op dst : String) (args : List String) : List (String × CallMode) :=
  if !Source.StorageOp.isVerb op then [] else
  match op, args with
  | "eq", _ | "lt", _ | "le", _ | "bool-eq", _ | "str-eq", _ | "value.eq", _ | "slots.has", _ => []
  | "unpack", fields | "case", _ :: fields =>
    (fields.takeWhile Source.Call.argument).map (·,.edit)
  | "pack", fields | "inject", _ :: fields => (dst,.edit) :: fields.map (·,.take)
  | "slots.fill", ticket :: item :: _ => [(ticket,.take),(item,.take)]
  | "slots.cancel", ticket :: _ => [(ticket,.take)]
  | "drop", _ | "clear", _ | "release", _ | "slots.release_empty", _ | "buffer.release_empty", _ => [(dst,.take)]
  | "move", x :: _ | "cell.take", x :: _ => [(dst,.take),(x,.edit)]
  | "cell.new", x :: _ | "cell.from_buffer", x :: _ | "array.open", x :: _ | "array.close", x :: _
  | "prefix.put", x :: _ | "compact.open", x :: _ | "compact.close", x :: _ | "compact.keep", x :: _
  | "buffer.put", x :: _ | "buffer.from_cell", x :: _ | "slots.finish", x :: _
  | "slots.put", _ :: x :: _ => [(dst,.edit),(x,.take)]
  | "divmod", x :: _ | "prefix.take", x :: _ | "compact.next", x :: _ | "compact.next_back", x :: _
  | "buffer.take", x :: _ | "slots.take", _ :: x :: _ | "slots.move", _ :: x :: _
  | "array.exchange", _ :: x :: _ | "prefix.exchange", _ :: x :: _ | "slice.exchange", _ :: x :: _
  | "buffer.exchange", _ :: x :: _ | "slots.exchange_field", _ :: _ :: x :: _ => [(dst,.edit),(x,.edit)]
  | _, _ => [(dst,.edit)]

/-- Inspect only operands of this instruction. Classify a textual operand
    once its physical slot names a detached parent. -/
def reservation? (calls : Callables) (opened : Openings) (ins : Source.Instruction) : Option String :=
  let operands := match ins with
    | .invoke c => c.binding.operands.getD []
    | .supplied c => c.args
    | .text words => words.tail
  operands.findSome? fun owner => do
    let (site,consume) ← opened[owner]?
    if let .text words@(op :: dst :: args) := ins then
      let targets := Source.Targets.indices words
      -- Each match arm can publish places past the preceding arm's edge.
      let arms := op == "match"
      guard <| if targets.isEmpty && !arms then
        (CallMode.updates op dst args).any fun (n,mode) => n == owner && mode == .edit
      else
        let actuals := if arms then words.tail else words.tail.takeWhile Source.Call.argument
        (actuals.zipIdx 1).any fun (n,i) =>
          n == owner && !targets.contains i && Source.operandRole words i == .place
    let line := (calls.bodySites[site-1]?.map (·.number)).getD site
    let label := if owner.startsWith "_frame" || privateName owner then "" else s!" ('{SourceSlots.operandLabel owner}')"
    let hint := if consume then "Keep the new value in a separate place" else "Update its fields here"
    return s!"this place is open at line {line}{label}. {hint} or replace the whole value after the scope closes."

/-- An edit through a record path borrows the enclosing place exclusively. -/
def CallMode.capturePlace (mode : CallMode) (place : String) :=
  SourceSlots.operandLabel (if mode == .edit then place.takeWhile (· != '.') else place)

/-- Repeated uses can strengthen a shared capture to exclusive access or
    ownership. Only places resolved in the enclosing lexical scope participate. -/
def captureAs (n : String) (mode : CallMode) (exiting : Bool) : Compile Unit := do
  let st ← get
  if st.outer.isEmpty then return
  let n := mode.capturePlace n
  unless st.outer.contains n do return
  let editor? := if mode == .take && !exiting then st.editor?.map (·.take n) else st.editor?
  let previous := st.captures[n]?
  let mode := CallMode.merged previous mode
  let captures := if previous != some mode then st.captures.insert n mode else st.captures
  set {st with captures,editor?}

abbrev captureUse (n : String) (mode : CallMode) := captureAs n mode false

def State.captureCall (st : State) (c : Callable) (skip : Nat) (args : List String) : Compile Unit := do
  for (n,mode) in ← liftM (c.captureArguments st.calls st.file st.outer skip args) do captureUse n mode

def lexicalWorker? (target : String) : Compile (Option LocalCall) := do
  let st ← get
  let some fn := st.localCalls[target]? | return none
  if !st.outer.isEmpty then
    for (n,mode) in fn.actuals do captureUse n mode
  return some fn

def lexicalCall (target : String) (binding : Source.Call) : Compile (Option (String × Source.Call)) := do
  let st ← get
  let args := binding.operands.getD []
  if !st.outer.isEmpty then
    if let some c := st.calls.find? (Source.Targets.name target) then
      st.captureCall c 0 args
  return (← lexicalWorker? target).map fun fn =>
    (fn.target, {binding with operands := some (args ++ fn.actuals.map Prod.fst)})

/-- Every call spelling resolves the same lexical worker. Preserve the
    policy and both continuations when the call still has textual operands. -/
private def lexicalInstruction (ins : Source.Instruction) : Compile Source.Instruction := do
  match ins with
  | .invoke call =>
    if let some (target,binding) ← lexicalCall call.target call.binding then
      return .invoke {call with target,binding}
  | .text (op :: name :: rest) =>
    if Source.Call.direct op then
      let (args,edge) := rest.span Source.Call.argument
      if let some (target,binding) ← lexicalCall name (Source.Call.parse args) then
        return .text (op :: target :: (binding.words ++ edge))
    else if !(← get).outer.isEmpty then
      for (n,mode) in CallMode.updates op name rest do captureUse n mode
  | _ => pure ()
  return ins

/-- A close ID identifies an immutable tail, as in recoveryTarget.
    New drops in slot order extend a previously matching tail. -/
private def extendsOrder (tailId : Nat) : List String → List Close → Bool
  | [], c :: _ => c.id == tailId
  | n :: ns, c :: cs => c.words == ["drop",n] && extendsOrder tailId ns cs
  | _, [] => false

/-- An earlier registration can name a subplace of the opened owner.
    Its original path now leads through one of the explicit field slots. -/
private def State.openedField? (st : State) (root : String) (parts : List String) (home : String) : Option String := do
  guard (home.startsWith (root ++ "."))
  let field :: path := (home.drop (root.length + 1)).splitOn "." | none
  let fields ← (st.shapes.fields (← st.types[root]?) none).toOption
  let slot ← parts[fields.findIdx (·.1 == field)]?
  return ".".intercalate (slot :: path)

/-- Faults skip both lexical return paths. Preserve registered drops
    when the frame's descending homes need reordering. -/
private def State.unwind (st : State) (site : Site) (ins : Source.Instruction) : State := Id.run do
  if st.closing.isEmpty || !Source.Targets.unwindSite ins then return st
  -- A source operand can lend a reference while its owner remains in
  -- the caller. Only the physical call identifies transferred slots.
  let owned := fun n =>
    ((st.types[n]?.bind st.calls.storageType?).map Core.Ty.owns).getD true
  let order := st.unwindOrder
  -- Only individual formals after the last splice have a known position.
  -- Lexical workers can append captured owners after their declared arguments.
  let prior := if order.seen > 0 || !order.owners.isEmpty || !st.outer.isEmpty then order.owners else
    st.signature.entry.foldl (fun xs field => match field with
      | .slot f => if owned f.name then f.name :: xs else xs
      | _ => []) []
  let added := st.localSlots.foldl (fun xs (n,_) => if owned n then n :: xs else xs) [] (start := order.seen)
  -- Each append clears newlyDeclared. Only recent slots can be fresh outputs.
  let recent := added.filter fun n => !st.newlyDeclared.contains n
  let owners := added ++ prior
  -- A jump can first reach a label with later-declared owners already live.
  let matched := !st.pastLabel && order.matched?.any fun (id,outputs) =>
    extendsOrder id (recent ++ outputs) st.closing
  let opened := !matched && st.closing.any (fun c => c.onSuccess && (c.words matches "pack" :: _ | "inject" :: _))
  -- Keep an unregistered opening at its original place. The Core
  -- reader has the complete layout, including later declarations.
  let fallback : List (Option String × List String) := Id.run do
    unless opened do return []
    let mut parents := []
    let mut covered : Std.HashSet String := {}
    for c in st.closing do
      match c.words with
      | ["drop", n] => covered := covered.insert n
      | "pack" :: n :: fields | "inject" :: n :: _ :: fields =>
        if c.onSuccess then
          parents := n :: parents
          covered := fields.foldl (fun seen f => seen.insert f) covered
      | _ => pure ()
    return (parents.filter fun n => !covered.contains n).map fun n => (some n,[n])
  let groups := if matched then [] else st.closing.foldr (init := fallback) fun c groups =>
    match c.words with
    | ["drop",n] => if owned n then (none,[n]) :: groups else groups
    | "pack" :: n :: fields | "inject" :: n :: _ :: fields =>
      -- Surviving fields of an opened owner share a control scope
      -- even if their release order already matches the slot order.
      if !c.onSuccess then groups else
        groups.map fun (parent,xs) => (parent,xs.flatMap fun home =>
          if home == n then fields.reverse.filter owned
          else [(st.openedField? n fields home).getD home])
    | _ => groups
  let priorities :=
    if groups.any (fun (parent,xs) => (parent.isSome && !xs.isEmpty) || xs.length > 1) then
      groups.flatMap fun
        | (_,[]) => []
        | (some n,xs) => ["{",n,"="] ++ xs ++ ["}"]
        | (none,xs) => if xs.length > 1 then "{" :: xs ++ ["}"] else xs
    else
      let homes := groups.flatMap Prod.snd
      if !st.pastLabel && homes.isPrefixOf (recent ++ prior) then [] else homes
  -- Cache a match against prior slots alone, with fresh outputs all above them.
  -- The fallback for an edit can depend on later declarations.
  let matched? := if !opened && priorities.isEmpty && recent.isEmpty then some (st.mark,added) else none
  let st := {st with unwindOrder := ⟨st.localSlots.size, owners, matched?⟩}
  if priorities.isEmpty then return st
  return {st with lines := st.lines.push ⟨site.line,.text ("unwind" :: priorities),st.file,site.column⟩}

private def append (site : Site) (content : Source.Instruction) (closing := false) : Compile Unit := do
  let st ← get
  let content ← if st.outer.isEmpty && st.localCalls.isEmpty then pure content else lexicalInstruction content
  unless closing || st.openings.isEmpty do
    if let some why := reservation? st.calls st.openings content then
      syntaxP <| Surface.parseError (site.token "") "S_EFFECT" why
  modify fun s =>
    let s := s.unwind site content
    {s with newlyDeclared := [], lines := s.lines.push ⟨site.line,content,s.file,site.column⟩}

def emitCall (site : Site) (target : String) (args : List String) (edge : Core.Check.Continuation) : Compile Unit := do
  let mut continuation := edge
  if edge matches .propagate then
    if let some label ← refusalTarget then continuation := .otherwise label
  append site (.invoke ⟨target,Source.Call.parse (Source.Call.given args),continuation⟩)

def emit (site : Site) (words : List String) : Compile Unit := do
  if words.getLast? == some "?" then
    if let some label ← refusalTarget then return ← append site (.ofWords (words.dropLast ++ ["else",label]))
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
  if st.calls.clearOnReentry st.shapes ty st.singleVisit scratch then
    emit site ["clear",slot]

def emitClose (site : Site) (step : Close) : Compile Unit :=
  append site (.ofWords step.words) true

def emitFailure (site : Site) : Compile Unit := do
  let st ← get
  let target := st.recoveryLabel.getD ⟨st.failureLabel,0⟩
  for step in st.closing.takeWhile (·.id != target.keep) do emitClose site step
  if target.label.isEmpty then emit site ["return","err"] else emit site ["jump",target.label]

def closeTo (mark : Nat) (failing := false) : Compile Unit := do
  for step in (← get).closing do
    if step.id == mark then break
    if failing || step.onSuccess then emitClose step.site step

private def localSlot (name ty : String) (source : Option String := none) (temporary := false) : Compile String :=
  modifyGet fun st =>
    let ty := TypeNames.storageName st.calls.parameters ty
    -- Preserve lexical evidence in `types`. A nominal scalar may be
    -- private to its provider, so its visible alias still names the slot.
    let scalar : Option Core.Ty := if temporary && ty.back == '>' then st.shapes.scalarSlots[ty]? else none
    let stored := match scalar with
      | some (.integer i) => if i.name?.isSome then ty else i.spelling
      | some t => t.spelling
      | none => ty
    let word := if stored.isEmpty then name else name ++ ":" ++ stored
    let word := source.elim word (fun symbol => word ++ "=" ++ symbol)
    let newlyDeclared := if source.isNone then name :: st.newlyDeclared else st.newlyDeclared
    let shapes := if scalar.isSome || st.calls.aliases.isEmpty then st.shapes else st.shapes.withSlotType ty
    (name, {st with localSlots := st.localSlots.push (name,word), types := st.types.insert name ty, newlyDeclared,shapes})

def freshSlot (ty : String) : Compile String := do
  localSlot (← fresh) ty (temporary := true)

def boolWord (site : Site) (pred : String) : Compile String := do
  let bits ← freshSlot "word"
  emit site ["bool-word",bits,pred]
  return bits

def integerInto (site : Site) (promotion : Option Core.IntDomain) (dst src : String) : Compile Unit := do
  let s ← get
  let typeOf := s.shapes.placeType? s.types
  let boolean := (typeOf src).any s.shapes.boolean
  let target := if boolean then typeOf dst else none
  if target.any s.shapes.isWord then return ← emit site ["bool-word",dst,src]
  let literals := target.bind s.shapes.predicateForm? matches some .literals
  let src ← if boolean then boolWord site src else pure src
  if literals then
    let done_ ← freshLabel
    emit site ["int.set",dst,"0"]
    emit site ["eq",src,"1","else",done_]
    emit site ["int.set",dst,"1"]
    return ← emit site [done_ ++ ":"]
  if promotion.any (·.unrestricted) then emit site ["int.bits",dst,src]
  else emit site ["int.cast",dst,src,"?"]

def promoteInteger (site : Site) (src ty : String) (domain : Core.IntDomain) : Compile String := do
  let out ← freshSlot ty
  integerInto site (some domain) out src
  return out

def freshWord := freshSlot "word"

/-- Both division results are words. Reserve one final slot for the
    result that no expression reads. -/
def discardedWord : Compile String := do
  if let some name := (← get).discardedWord? then return name
  let name ← fresh
  modify fun s => {s with discardedWord? := some name}
  return name

-- Statement and block ends can point to the beginning of
-- the row. Use the last authored token for both scope boundaries.
private def lexicalEnd (cursor : Cursor) : Nat × Nat := Id.run do
  for i in [:cursor.pos] do
    let t := cursor.tokens[cursor.pos - i - 1]!
    unless t.text == "<dedent>" || t.text == ";" || t.text == "<eof>" do
      return (t.line,t.sourceColumn + t.width)
  let first := cursor.tokens[0]!
  return (first.line,first.sourceColumn)

@[inline] def State.scopedName (s : State) (name : Token) (slot : String) (projectionType? : Option String := none)
    (call? : Option Source.WorkerSite := none) : List Source.ScopedPlace :=
  let start := lexicalEnd s.cursor
  ⟨name.text,slot,(name.line,name.sourceColumn),start,start,projectionType?,call?⟩ :: s.scopeNames

def nameProjection (name : Token) (path : NamedPlace) : Compile Unit :=
  modify fun s =>
    let s := s.bindPlace name.text path
    {s with scope := s.scope.insert name.text, scopeNames := s.scopedName name path.root (some path.ty)}

/-- Give a slot a lexical name without changing its occupancy.
    At a match join it already holds the selected value. -/
def nameLocal (name : Token) (n : String) (physical := n) : Compile Unit := do
  if name.text == "_" then return
  (← get).checkLocal name
  modify fun s => {s with
    -- An implicit destination need not occur among the reserved source tokens.
    reserved := s.reserved.insert name.text
    bindings := if name.text == n then s.bindings.erase n else s.bindings.insert name.text n
    scope := s.scope.insert name.text
    producers := {}
    scopeNames := if name.text == n && (s.calls.workerOwner? name.toSite).isNone then s.scopeNames else s.scopedName name physical
    cursor := {s.cursor with placeNames := s.cursor.placeNames.insert name.text, fieldNames := s.cursor.fieldNames.erase name.text}}

private def authoredName (n : String) := n != "_" && !privateName n

/-- Label fresh storage with its source name, including the result slots of tuple initializers. -/
def nameStorage (name : Token) (slot : String) : Compile Unit := do
  nameLocal name slot
  if name.text != slot && authoredName name.text then
    modify fun s => {s with slotLabels := (slot,name.text) :: s.slotLabels}

def localStorage (name : Token) (ty : String) (source : Option String := none) : Compile String := do
  let st ← get
  -- A previously selected generic bound such as T.max keeps its
  -- type identity even if this local has a field named max.
  let label := SourceSlots.operandName name.text
  let hidden := !authoredName name.text || st.nested || st.types.contains label || st.calls.parameters.contains name.text
  let n ← if hidden then fresh else pure label
  localSlot n ty source

def declare (name : Token) (ty : String) (source : Option String := none) : Compile String := do
  let n ← localStorage name ty source
  nameStorage name n
  return n

def fallsThrough : Compile Bool := do
  let some line := (← get).lines.back? | return true
  return match line.words.head? with
    | some "return" | some "jump" | some "fault" | some "tail" => false
    | _ => true

def State.resumeEditor (s : State) (outer : Option EditTarget) :=
  EditTarget.afterScope outer s.editor? fun place => match s.lines.back?.map (·.words) with
    | some ("return" :: dst :: _) => dst == place
    | _ => false

private def State.closeNames (s : State) : List Source.ScopedPlace :=
  if s.scopeNames.isEmpty then s.scopedPlaces else
  let stop := lexicalEnd s.cursor
  s.scopeNames.foldl (fun places p => {p with stop} :: places) s.scopedPlaces

def withScope (action : Compile α) : Compile α := do
  let {toScope,editor?,cursor := {toLexical,placeVisible,..},..} ← get
  modify fun s => {s with scope := {},scopeNames := [],nested := true}
  let result ← action
  modify fun s => {s with
    toScope
    editor? := s.resumeEditor editor?
    scopedPlaces := s.closeNames
    cursor := {s.cursor with toLexical,placeVisible}}
  return result

def scopedBody (body : Compile Unit) : Compile Unit := withScope do
  -- Retain the mark alone. Keeping the state alive copies the output on each block.
  let keep ← State.mark <$> get
  body
  if (← get).mark != keep && (← fallsThrough) then closeTo keep

/-- The lexical key stays visible for shadowing and capture. -/
def State.physicalBindings (s : State) : State :=
  let aliases := SourceSlots.protectedNames.filter fun (n,_) => s.scope.contains n || s.types.contains n
  if aliases.isEmpty then s else
    {s with signature := s.signature.relabel SourceSlots.operandName
            logical := s.logical.operandNames, types := Source.operandTypes s.types
            newlyDeclared := s.newlyDeclared.map SourceSlots.operandName
            importedPlaces := s.importedPlaces.fold (fun m n origin => m.insert (SourceSlots.operandName n) origin) {}
            bindings := s.bindings.insertMany (aliases.filter fun a => !s.cursor.fieldNames.contains a.1)
            slotLabels := aliases.map Prod.swap ++ s.slotLabels}

def State.procedureBody (s : State) (declaration : Source.Declaration) (lifted := false) :
    Source.Declaration := Id.run do
  let start := s.cursor.tokens[0]!.toSite
  let file := s.file
  let mut lines := #[]
  let locals := s.locals
  if !locals.isEmpty then lines := lines.push ⟨start.line,"locals" :: locals.toList,file,start.column⟩
  if s.matchGuards.isEmpty then lines := lines ++ s.lines
  else
    for h : i in [:s.lines.size] do
      if let some guardLines := s.matchGuards[i]? then lines := lines ++ guardLines
      lines := lines.push s.lines[i]
  let bindings := s.closeNames
  let frame := declaration.procedure.get!.frame
  let aliases := frame.protectedSlots
  let declaration := if aliases.isEmpty then declaration else
    if !lifted then declaration.withFrame s.signature else
      -- Lifted closures add captures after the body has bound its roles.
      let d := declaration.withFrame (frame.relabel SourceSlots.operandName)
      {d with sourceSlots := aliases.map Prod.swap ++ d.sourceSlots}
  -- A protected operand can name an implementation input with a different public label.
  let names := declaration.sourceSlots
  let labels := if aliases.isEmpty || names.isEmpty then s.slotLabels else
    s.slotLabels.map fun (slot,n) => (slot,if aliases.lookup n == some slot then (names.lookup n).getD n else n)
  return {declaration with
    body := lines, sourceSlots := labels ++ names
    scopedPlaces? := if bindings.isEmpty then none else some bindings
    labelPlaces := s.labelPlaces
    labelDuties? := if s.labelDuties.isEmpty then none else some s.labelDuties
    wordArithmetic := some s.logical.arithmetic}

end Vive.Surface.Frame
