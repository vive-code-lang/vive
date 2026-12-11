-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Surface.Frame.Arguments
import Vive.Compiler.Correspondence.Framed.Rows
import Vive.Surface.Frame.Logical.Parameters
import Vive.Surface.Frame.Logical.Terminal
import Vive.Surface.Frame.Logical.Updates
import Vive.Surface.Frame.TupleColumns
import Vive.Surface.Syntax.Lists
import Vive.Source.Instruction

/-! Statement syntax for a physical proc or a logical fn. The expression
    parser reads operands in the source place scope. Its results here
    contain the operands and lexical successors before any instruction,
    temporary or recovery label has been emitted. -/
namespace Vive.Compiler.Correspondence.Framed
open Vive.Surface

inductive Suffix where
  | edge (route : Core.Check.Continuation)
  | either
  | retry

inductive Policy where
  | infer
  | invoke
  | isolated
  | permit (items : List String)

structure Operation where
  policy : Policy
  target : String
  operands : List String
  selections? : Option (List Frame.CallOperand)

def Operation.windows? (op : Operation) := op.selections?.filter fun args =>
  !args.any (· matches .resident ..)

inductive LocalInitial where
  | value (expr : Expr)
  | list (items : List Expr)

structure Local where
  token : Token
  ty? : Option String
  initial : Option LocalInitial

inductive Value where
  | scalar (expr : Expr)
  | moved (place : String)

structure Output where
  target : Option String
  value : Value

inductive JoinExit where
  | group (exit : Suffix)
  | distinct (labels : List String)

inductive Field where
  | read (destination : Token)
  | write (value : Expr)

inductive Statement where
  | fields (base : Token) (start : Expr) (items : List (Token × Field))
  | locals (items : List Local)
  | fieldLocals (target : Token)
  | tuple (names : List Token) (introduced : Bool) (exprs : List Expr)
  | chain (names : List Token) (rhs : Expr)
  | write (to_ : Expr) (value : Expr) (update : Option Token)
  | openedLocal (place : Token) (fields : List Frame.PlaceBinding) (expr : Expr)
  | assign (place : Token) (introduced : Bool) (expr : Expr)
  | exit (success : Bool) (items : List Output)
  | returnValues (success : Bool) (values : List Expr)
  | operation (op : Operation) (suffix : Suffix)
  | join (left right : Operation) (exit : JoinExit)
  | invoke (call : Expr)
  | cleanup (op : String) (places : List String)
  | goto (label : String)
  | guard (conditions : List Expr) (suffix : Suffix)
  | transfer (leave : Bool)
  | usingPlace (item : Local) (failureOnly fresh : Bool)
  | aliases (spans : List (Nat × Nat))

structure SyntaxContext where
  values? : Option ValueNames := none
  path : String
  logical : Bool
  places : Std.HashSet String
  fieldNames : Surface.NamedPlaces := {}
  exits? : Option Frame.LogicalExits := none
  scalarEndpoint? : String → NumericMember → Option ScalarEndpoint := fun _ _ => none
  callable? : String → Option Frame.Callable := fun _ => none
  buffers : Frame.Callables.BufferWindows := {}

def Phrase.cursor (ctx : SyntaxContext) (words : Phrase) : Cursor :=
  let tokens := words.tokens.toArray
  let eof := (tokens.back?.getD default).toSite.token "<eof>"
  {values? := ctx.values?,path := ctx.path, tokens := tokens.push eof, placeNames := ctx.places, logicalFrame := ctx.logical,
   fieldNames := ctx.fieldNames,scalarEndpoint? := ctx.scalarEndpoint?}

def Phrase.read (ctx : SyntaxContext) (words : Phrase) (reader : Parse α) : Except String α := do
  let (value, rest) ← Pass.finish reader (words.cursor ctx)
  if rest.pos = words.length then return value
  let token := rest.tokens[rest.pos]?.getD rest.tokens.back!
  failAt ctx.path token.toSite "S_SYNTAX" s!"unconsumed token '{token.text}'"

/-- The operand reader starts at the recorded phrase and must consume
    all of it before the surrounding statement can be interpreted. -/
theorem Phrase.read_iff (reader : Parse α) (words : Phrase) :
    words.read ctx reader = .ok value ↔
      ∃ rest, reader (words.cursor ctx) = .ok value rest ∧ rest.pos = words.length := by
  unfold Phrase.read
  cases h : reader (words.cursor ctx) with
  | error => simp [Pass.finish, h, bind, Except.bind]
  | ok x rest =>
    by_cases full : rest.pos = words.length <;>
      simp [Pass.finish, h, full, failAt, and_assoc, EStateM.Result.ok.injEq, bind, Except.bind, pure, Except.pure]

private abbrev named := Frame.parseName

structure Opening where
  site : Site
  consume : Bool
  path : String
  tag : Option String := none
  labels : Option (List String) := none

def Opening.parse : Parse Opening := do
  let consume ← accept "move"
  unless consume do expect "edit"
  let first ← named
  let mut path := first.text
  while ← accept "." do path := path ++ "." ++ (← named).text
  path := Frame.selectedPath (← get).values? path
  let base : Opening := {site := first.toSite,consume,path}
  unless ← accept "as" do return base
  let label := do
    if ← accept ".." then return ".."
    return (← named).text
  if (← peekAt 1).text == "(" then
    let tag ← named
    let args ← Parser.parens label
    expect "?"
    return {base with tag := some tag.text, labels := some args.toList}
  let mut names := #[]
  while (← peek).text != "<eof>" do names := names.push (← label)
  return {base with labels := some names.toList}

private def commaList (p : Parse α) : Parse (List α) := do
  let mut xs := #[← p]
  while ← accept "," do xs := xs.push (← p)
  return xs.toList

private def locals (logical : Bool) : Parse Statement := do
  let compact := Frame.Logical.Layout.insertedBefore (← take) (← peek)
  if logical && (← accept "..") then return .fieldLocals (← named)
  let group := do
    let mut places := #[← named]
    discard <| accept "?"
    if logical then
      while ![":", ",", "<eof>", "="].contains (← peek).text do places := places.push (← named)
    let ty? ← if ← accept ":" then some <$> Frame.parseWord [",", "="] else pure none
    let initial ← if ← accept "=" then do
      if (← peek).text == "[" then pure (some (LocalInitial.list (← Frame.listLiteral)))
      else pure (some (LocalInitial.value (← Frame.valueExpression)))
    else pure none
    return places.toList.zipIdx.map fun (n,i) =>
      let value := if i == 0 then initial else initial.map fun _ => .value (.name places[0]!)
      Local.mk n ty? value
  if compact then return .locals (← group)
  return .locals (← commaList group).flatten

private def output : Parse Output := do
  let target ← if (← peekAt 1).text == "=" then do
    let dst ← named
    expect "="
    pure (some dst.text)
  else pure none
  let value ← if (← peek).text == "move" && (← peekAt 1).text == "(" then do
    discard take
    expect "("
    let src ← named
    expect ")"
    pure (Value.moved src.text)
  else Value.scalar <$> Frame.valueExpression
  return ⟨target, value⟩

private def exit : Parse Statement := do
  let arm ← take
  unless ["ok", "err"].contains arm.text do syntaxError arm "expected a frame exit"
  let items ← if (← accept "(") && !(← accept ")") then do
    let xs ← commaList output
    expect ")"
    pure xs
  else pure []
  return .exit (arm.text == "ok") items

private def suffix (propagate := false) : Parse Suffix := do
  if ← accept "either" then return .either
  if ← accept "or" then
    expect "retry"
    return .retry
  if ← accept "?" then return .edge .propagate
  if ← accept "else" then return .edge (.otherwise (← named).text)
  if ← accept "->" then
    let yes ← named
    if ← accept "," then return .edge (.branch yes.text (← named).text)
    return .edge (.target yes.text)
  return .edge (if propagate then .propagate else .next)

private def root : Frame.CallOperand → String
  | .place n | .window n .. => n
  | .resident _ => ""

/-- Preserve the parsed expressions of an explicit window. The raw
    operand spellings also serve primitives in physical frames. -/
private def callArguments (ctx : SyntaxContext) (site : Token) (target : String) : Parse (List String × Option (List Frame.CallOperand)) := fun cursor =>
  let operand := Frame.readOperand cursor (fun _ => false)
  let words := Frame.parseOperands id (operand [",",")"])
  match Frame.scopedCallOperands operand cursor with
  | .ok written rest =>
    let labels := written.any (·.label?.isSome)
    let selected? := (ctx.callable? target).filter fun c =>
      labels || Frame.hasResidentName cursor.fieldNames written || Frame.hasBufferInputs ctx.buffers c
    if let some c := selected? then
      match Pass.finish (Frame.frameResidents site written c ctx.buffers) {cursor,signature := default, file := none} with
      | .error why => .error why rest
      | .ok (actual,_) =>
        let args := actual.map (·.value)
        .ok (args.map root, if args.all (· matches .place ..) then none else some args) rest
    else if labels then .error "expected a visible signature" rest
    else
      let args := written.map (·.value)
      if args.all (· matches .place ..) then .ok (args.map root, none) rest
      else
        let names := match words cursor with
          | .ok ns _ => ns
          | _ => args.map root
        .ok (names, some args) rest
  | .error .. => match words cursor with
    | .ok names rest => .ok (names, none) rest
    | .error e rest => .error e rest

private def operation (ctx : SyntaxContext) : Parse Operation := do
  let site ← peek
  let policy ← if (← peek).text == "permit" && (← peekAt 1).text == "[" then do
    discard take
    expect "["
    let items ← if (← peek).text == "]" then pure [] else (·.splitOn ",") <$> Frame.parseWord ["]"]
    expect "]"
    discard <| accept "invoke"
    pure (Policy.permit items)
  else if (← peek).text == "isolated" && Frame.placeName (← peekAt 1).text then do
    discard take
    discard <| accept "invoke"
    pure Policy.isolated
  else if ← accept "invoke" then pure Policy.invoke else pure Policy.infer
  let target ← Frame.parseWord ["("]
  let (args, selections?) ← callArguments ctx site target
  return ⟨policy, target, args, selections?⟩

private def parallelCall (ctx : SyntaxContext) : Parse Statement := do
  expect "parallel"
  let left ← operation ctx
  expect "|"
  let right ← operation ctx
  let edge ← if ← accept "->" then do
      let labels := (← commaList named).map Token.text
      match labels with
      | [yes, no] => pure (JoinExit.group (.edge (.branch yes no)))
      | _ => pure (.distinct labels)
    else do pure (.group (← suffix))
  return .join left right edge

private def results (names : List String) : Parse (List Expr) := do
  let es ← commaList Frame.resultOperand
  let some supply := Frame.resultRange? es names.length | return es
  liftM (forwarded es (names.map supply) (fun x => if Frame.rangeArgument x then ".." else ""))

def invocation : Expr → Option (Token × Array Expr)
  | .call t args => some (t, args)
  | .propagate _ e => invocation e
  | _ => none

private def values (ctx : SyntaxContext) (ok : Bool) : Parse Statement := do
  if (← peek).text == "<eof>" then return .returnValues ok []
  let names := ctx.exits?.elim [""] (fun e => if ok then e.success else e.failure)
  let es ← results names
  -- A lone invocation can forward its whole result. Resolve its
  -- width when interpreting the call, before supplying defaults.
  if let [e] := es then
    if (invocation e).isSome then return .returnValues ok es
  return .returnValues ok (ctx.exits?.elim es (·.complete ok es))

private def sequence (reading : Bool) : Parse Statement := do
  discard take
  let base ← named
  expect "["
  let start ← Frame.valueExpression
  expect "]"
  let field := if reading then Field.read <$> named else Field.write <$> Frame.valueExpression
  let mut fields := #[]
  repeat
    let layout ← named
    expect "("
    for x in (← commaList field) do fields := fields.push (layout, x)
    expect ")"
    if (← peek).text == "<eof>" then break
  return .fields base start fields.toList

private def statement (ctx : SyntaxContext) : Parse Statement := do
  let logical := ctx.logical
  let first := (← peek).text
  let next := (← peekAt 1).text
  if logical && ["read", "write"].contains first && Frame.placeName next && (← peekAt 2).text == "[" then
    return ← sequence (first == "read")
  if logical && (← Frame.roleAssignment next) then
    let (targets,fresh) ← Frame.tupleHead
    let keys := targets.toList
    if let some es ← Frame.eachOperands? keys.length then return .tuple keys fresh es.toList
    return .tuple keys fresh (← results (keys.map Frame.tupleRole))
  if logical && first == "place" && (next == ".." || Frame.placeName next) then
    discard take
    -- Each sibling sees the places introduced so far. Locate its
    -- syntax here and resolve its coordinates in that lexical scope.
    let span := do
      let start := (← get).pos
      discard <| Frame.Logical.placeBinding Surface.expression
      return (start,(← get).pos - start)
    return .aliases (← commaList span)
  if logical && next == "=" && (← get).fieldNames[first]?.any (·.projected) then
    let dst ← Frame.valueExpression 12
    expect "="
    return .write dst (← Frame.valueExpression) none
  if logical then
    if let some (root,fields) ← Frame.Logical.openingBefore? ":=" then
      expect ":="
      return .openedLocal root fields (← Frame.valueExpression)
  if next == "=" || next == ":=" then
    let dst ← named
    discard take
    if logical && next == "=" && (← peekAt 1).text == "=" then
      let mut names := #[dst]
      while (← peekAt 1).text == "=" do
        names := names.push (← named)
        expect "="
      return .chain names.toList (← Frame.valueExpression)
    return .assign dst (next == ":=") (← Frame.valueExpression)
  if (next == "[" || next == ".") && (← get).tokens.any (·.text == "=") then
    let target ← Frame.valueExpression 12
    let op ← if logical && Frame.Logical.Layout.Line.updates.contains (← peek).text
      then some <$> take else pure none
    expect "="
    return .write target (← Frame.Logical.Updates.initializer) op
  if logical && first == "using" && next != "(" then
    discard take
    let failureOnly := (← peek).text == "on" && (← peekAt 1).text == "fail"
    if failureOnly then discard take; discard take
    let place ← named
    if ← accept ":" then
      let ty ← Frame.parseWord ["="]
      expect "="
      return .usingPlace ⟨place,some ty,some (.value (← Frame.valueExpression))⟩ failureOnly true
    let op := (← peek).text
    let initial ← if op == ":=" || op == "="
      then take *> (some <$> Frame.valueExpression) else pure none
    return .usingPlace ⟨place,none,initial.map LocalInitial.value⟩ failureOnly (op == ":=")
  if first == "let" && next != "(" then return ← locals logical
  if first == "goto" && next != "(" then discard take; return .goto (← named).text
  if logical && Frame.Logical.Terminal.exitHead first then
    let t ← Frame.Logical.Terminal.readExit (first == Frame.Logical.Terminal.contextual && (ctx.callable? next).isSome)
    return ← values ctx (t.text == "return")
  if first == "return" && next != "(" then discard take; return ← exit
  if first == "guard" then
    discard take
    return .guard (← commaList Frame.valueExpression) (← suffix true)
  if logical && ["drop", "clear"].contains first && next != "(" then
    discard take
    return .cleanup first ((← commaList named).map Token.text)
  if first == "break" || first == "continue" then discard take; return .transfer (first == "break")
  if logical && next == "<eof>" then return ← values ctx true
  if first == "parallel" && next != "(" then return ← parallelCall ctx
  return .operation (← operation ctx) (← suffix)

def Statement.parse (ctx : SyntaxContext) (words : Phrase) : Except String Statement := do
  match words.read ctx (statement ctx) with
  | .ok stmt => return stmt
  | .error reason =>
    -- A comparison within expression arguments has the same opening
    -- token as type arguments in an explicit place operation.
    if ctx.logical then
      if let .ok e := words.read ctx Frame.valueExpression then
        match e with
        | .binary .. => return .returnValues true [e]
        | .call .. | .propagate _ (.call ..) => return .invoke e
        | _ => pure ()
    throw reason

end Vive.Compiler.Correspondence.Framed
