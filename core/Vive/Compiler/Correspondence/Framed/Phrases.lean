-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Surface.Frame.Arguments
import Vive.Surface.Frame.LocalSyntax
import Vive.Surface.Frame.ConstructorShape
import Vive.Surface.Frame.OperationSyntax
import Vive.Surface.Frame.Logical.Exits
import Vive.Compiler.Correspondence.Framed.Rows
import Vive.Surface.Frame.Logical.Parameters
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

/-- The marker can have a different owner from the primitive name. -/
abbrev RangeScope := String → String

private def rangeScope? (cursor : Cursor) (calls : Frame.Callables) (op : String) (tokens : List Token) : Option RangeScope := do
  let site ← tokens.find? (·.text == "..")
  let record := op == "pack" || op == "unpack"
  let inputs? := calls.fragment? site.toSite
  guard (record || inputs?.isSome)
  return fun key =>
    let label := {site with text := key}
    let role := (inputs?.bind (calls.inputRole? · label)).elim label (·.place)
    if record then (calls.recordKey cursor role).text else role.text

def rangeFields (scope? : Option RangeScope) (fields : List String) :=
  scope?.elim fields fields.map

/-- An omitted field can name only a role in the marker's lexical scope. -/
def fieldName? (calls : Frame.Callables) (site : Token) (key : String) : Option String :=
  if let some inputs := (calls.owner? site.toSite).bind (·.inputs?) then
    (calls.inputRole? inputs {site with text := key}).map (·.place.text)
  else some key

def fieldNames (calls : Frame.Callables) (labels : List Token) (fields : List String) :
    Core.Result (List (Option String)) :=
  let marker := labels.find? (·.text == "..")
  let keys := fields.map fun key => marker.elim (some key) fun gap => fieldName? calls gap key
  forwarded (labels.map fun t => some t.text) keys (·.getD "")

structure Operation where
  policy : Frame.CallPrefix
  callee : Token
  operands : List String
  actuals? : Option (List Frame.CallOperand ⊕ Frame.StorageInputs)
  range? : Option RangeScope := none
  first? : Option Token := none
  writebacks : List (Option Token) := []

def Operation.selections? (op : Operation) : Option (List Frame.CallOperand) :=
  match op.actuals? with
  | some (.inl xs) => some xs
  | _ => none

def Operation.target (op : Operation) := op.callee.text

def Operation.windows? (op : Operation) := op.selections?.filter fun args =>
  !args.any (· matches .resident ..)

inductive JoinExit where
  | group (exit : Suffix)
  | distinct (labels : List String)

inductive Field where
  | read (destination : Token)
  | write (value : Expr)

inductive Statement where
  | fields (base : Token) (start : Expr) (items : List (Token × Field))
  | locals (items : List Frame.LocalGroup)
  | fieldLocals (selector target : Token)
  | tuple (names : List Token) (introduced : Bool) (exprs : List Expr)
  | chain (names : List Token) (rhs : Expr)
  | write (to_ : Expr) (value : Expr) (update : Option Token)
  | openedLocal (place : Token) (fields : List Frame.PlaceBinding) (expr : Expr)
  | assign (place : Token) (introduced : Bool) (expr : Expr)
  | returnValues (success : Bool) (values : List Expr)
  | leave (success : Bool) (values : List Expr)
  | operation (op : Operation) (suffix : Suffix)
  | join (left right : Operation) (exit : JoinExit)
  | invoke (call : Expr)
  | cleanup (op : String) (places : List String)
  | goto (label : String)
  | guard (conditions : List Expr) (suffix : Suffix)
  | transfer (leave : Bool)
  | usingPlace (item : Frame.LocalGroup) (failureOnly fresh : Bool)
  | aliases (marker : Token) (spans : List (Nat × Nat))

structure SyntaxContext where
  values? : Option ValueNames := none
  path : String
  places : Std.HashSet String
  fieldNames : Surface.NamedPlaces := {}
  exits : Frame.LogicalExits
  scalarEndpoint? : Option Token → String → NumericMember → Option ScalarEndpoint := fun _ _ _ => none
  callable? : Token → Option Frame.Callable := fun _ => none
  views : Frame.Callables.InputViews := {}
  enclosingExit? : Option Frame.LogicalExits := none
  typeName? : Option Surface.TypeLookup := views.calls.typeName?
  codes : Frame.Codes := {}

def Phrase.cursor (ctx : SyntaxContext) (words : Phrase) : Cursor :=
  let calls := ctx.views.calls
  let tokens := calls.workerTokens ctx.places words.tokens.toArray
  let groups := ctx.exits.inputGroups
  let tokens := if groups.widths.isEmpty then tokens else
    tokens.mapIdx fun i t =>
      match Frame.Logical.InputGroup.qualifier? groups calls.placeVisible tokens i with
      | none => t
      | some root =>
        let name := Frame.Logical.InputGroup.named t root
        if (Frame.Logical.InputGroup.member? groups tokens (i+1) root).isSome then
          if Identifier.privateName root then {name with text := root} else name
        else if Identifier.privateName t.placeKey.text then {name with role := .ordinary}
        else t
  -- The phrase retains its path tokens. Only a selected input masks a type query.
  let endpoint := fun (origin : Option Token) ty member =>
    if origin.any (fun t => t.role matches .groupInput _) then none
    else ctx.scalarEndpoint? origin ty member
  let eof := (tokens.back?.getD default).toSite.token "<eof>"
  {values? := ctx.values?,path := ctx.path, tokens := tokens.push eof, placeNames := ctx.places,
   placeVisible := ctx.views.calls.placeVisible, encoding? := ctx.views.shapes.encoding? ctx.views.calls,
   typeName? := ctx.typeName?, fieldNames := ctx.fieldNames,
   scalarEndpoint? := endpoint}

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
  labels : Option (List Token) := none

def patternLabel : Parse Token := do
  if (← peek).text == ".." then take else named

private def placeName : Parse Token := do
  let first ← named
  return {first with text := ← dottedFields named first.text}

def Opening.parse : Parse Opening := do
  let consume ← accept "move"
  unless consume do expect "edit"
  let first ← placeName
  let path := Frame.selectedPath (← get).values? first.text
  let base : Opening := {site := first.toSite,consume,path}
  unless ← accept "as" do return base
  if (← peekAt 1).text == "(" then
    let tag ← named
    let args ← Parser.parens patternLabel
    expect "?"
    return {base with tag := some tag.text, labels := some args.toList}
  let mut names := #[]
  while (← peek).text != "<eof>" do names := names.push (← patternLabel)
  return {base with labels := some names.toList}

private def commaList (p : Parse α) : Parse (List α) := do
  let mut xs := #[← p]
  while ← accept "," do xs := xs.push (← p)
  return xs.toList

private def locals (compact : Bool) : Parse Statement := do
  unless compact do expect "let"
  if (← peek).text == ".." then return .fieldLocals (← take) (← named)
  if compact then return .locals [← Frame.localGroup true]
  return .locals (← commaList (Frame.localGroup false))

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

/-- Preserve the parsed expressions of an explicit window. -/
private def callArguments (ctx : SyntaxContext) (site : Token) (known : Option Frame.Callable) : Parse (List String × Option (List Frame.CallOperand) × List (Option Token)) := fun cursor =>
  let operand := Frame.readOperand ctx.views.calls cursor (fun _ => false)
  let words := Frame.parseOperands id (operand [",",")"])
  match Frame.readCallOperands operand ctx.views.projectedOperand cursor with
  | .ok written rest =>
    if let some layout := known.map Frame.Callable.layout then
      let state : Frame.State := {cursor, calls := ctx.views.calls, codes := ctx.codes,
                                    signature := default, file := none, logical := ctx.exits}
      match Pass.finish (Frame.suppliedFrame site written layout ctx.views) state with
      | .error why => .error why rest
      | .ok ((actual,layout),_) =>
        let inputs := Frame.frameResidents site actual layout.callee ctx.views cursor
        let args := inputs.map (·.value)
        let writes := Frame.writebacks actual
        if args.all (· matches .place ..) then .ok (Frame.frameNames inputs,none,writes) rest
        else .ok (Frame.frameNames actual,some args,writes) rest
    else if written.any (·.label?.isSome) then .error "expected a visible signature" rest
    else
      let args := written.map (·.value)
      if args.all (· matches .place ..) then .ok (Frame.frameNames written, none, Frame.writebacks written) rest
      else
        let names := match words cursor with
          | .ok ns _ => ns
          | _ => Frame.frameNames written
        .ok (names, some args, Frame.writebacks written) rest
  | .error .. => match words cursor with
    | .ok names rest => .ok (names, none, []) rest
    | .error e rest => .error e rest

private def operation (ctx : SyntaxContext) (worker := false) : Parse Operation := do
  let ⟨site,policy,target⟩ ← Frame.CallHead.read worker
  if policy matches .primitive then
    let operand := Frame.readOperand ctx.views.calls (← get) (fun _ => false) [",",")"]
    match ← Frame.readPrimitive ctx.views target.text operand with
    | .inr inputs => return ⟨policy,target,[],some (.inr inputs),none,inputs.tokens[0]?,[]⟩
    | .inl (args,tokens) => return ⟨policy,target,args,none,rangeScope? (← get) ctx.views.calls target.text tokens,tokens.head?,[]⟩
  let (args,selections?,writes) ← callArguments ctx site (ctx.callable? target)
  return ⟨policy,target,args,selections?.map Sum.inl,none,none,writes⟩

private def parallelCall (ctx : SyntaxContext) : Parse Statement := do
  let left ← operation ctx true
  expect "|"
  let right ← operation ctx true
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

def tupleOperands (keys : List Surface.Token) : Parse (List Expr) := do
  if let some es ← Frame.eachOperands? keys.length then return es.toList
  results (keys.map Frame.tupleRole)

def Phrase.callOpening (tokens : Phrase) :=
  Frame.callOpening fun i => (tokens[i]?.map (·.val.text)).getD ""

def invocation : Expr → Option (Token × Array Expr)
  | .call t args => some (t, args)
  | .propagate _ e => invocation e
  | _ => none

private def values (ctx : SyntaxContext) (ok : Bool) : Parse Statement := do
  let transfer := if ctx.enclosingExit?.isSome then Statement.leave ok else Statement.returnValues ok
  if (← peek).text == "<eof>" then return transfer []
  let exits := ctx.enclosingExit?.getD ctx.exits
  let names := if ok then exits.success else exits.failure
  let es ← results names
  -- A lone invocation can forward its whole result. Resolve its
  -- width when interpreting the call, before supplying defaults.
  if let [e] := es then
    if (invocation e).isSome then return transfer es
  return transfer (exits.complete ok es)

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

private def placeWrite : Parse Statement := do
  let target ← Frame.valueExpression 12
  if target.indexedMethodCall then return .invoke target
  -- In an assignment head the opening token denotes the value supplied by the arms.
  if (← peek).text == "=" && (← peekAt 1).text == "match" && (← peekAt 2).text == "<eof>" then
    discard take
    return .write target (.name (← take)) none
  let (op,rhs) ← Frame.Logical.Updates.writeValue
  if let .name key := target then
    return .assign key false (Surface.Parser.updated op target rhs)
  return .write target rhs op

private def statement (ctx : SyntaxContext) : Parse Statement := do
  let target ← peek
  let first := target.text
  let next := (← peekAt 1).text
  let binding := Frame.localHead (← get) next
  if binding matches .typed _ then return ← locals true
  if ["read", "write"].contains first && Frame.placeWord next && (← peekAt 2).text == "[" then
    return ← sequence (first == "read")
  if binding matches .tuple then
    let (targets,fresh) ← Frame.tupleHead
    let keys := targets.toList
    return .tuple keys fresh (← tupleOperands keys)
  if first == "place" && (next == ".." || Frame.placeWord next) then
    let marker ← take
    -- Each sibling sees the places introduced so far. Locate its
    -- syntax here and resolve its coordinates in that lexical scope.
    let span := do
      let start := (← get).pos
      discard <| Frame.Logical.placeBinding Surface.expression
      return (start,(← get).pos - start)
    return .aliases marker (← commaList span)
  if (binding matches .store) || Frame.Logical.Updates.writesPlace (← get) target next then
    return ← placeWrite
  if let some (root,fields) ← Frame.Logical.openingBefore? ":=" then
    expect ":="
    return .openedLocal root fields (← Frame.valueExpression)
  if next == "=" || next == ":=" then
    let dst ← named
    discard take
    if next == "=" && (← peekAt 1).text == "=" then
      let mut names := #[dst]
      while (← peekAt 1).text == "=" do
        names := names.push (← named)
        expect "="
      return .chain names.toList (← Frame.valueExpression)
    return .assign dst (next == ":=") (← Frame.valueExpression)
  if first == "using" && next != "(" then
    discard take
    let failureOnly := (← peek).text == "on" && (← peekAt 1).text == "fail"
    if failureOnly then discard take; discard take
    let place ← placeName
    if let some ty ← Frame.localAnnotation then
      expect ":="
      return .usingPlace ⟨place,[],some ty,some (← Frame.valueExpression),false⟩ failureOnly true
    let op := (← peek).text
    let initial ← if op == ":=" || op == "="
      then take *> (some <$> Frame.valueExpression) else pure none
    return .usingPlace ⟨place,[],none,initial,false⟩ failureOnly (op == ":=")
  if first == "let" && next != "(" then return ← locals false
  if first == "goto" && next != "(" then discard take; return .goto (← named).text
  if Frame.Logical.Layout.Line.exitWord first then
    let t ← take
    return ← values ctx (t.text == "return")
  if first == "guard" then
    discard take
    return .guard (← commaList Frame.valueExpression) (← suffix true)
  if ["drop", "clear"].contains first && next != "(" then
    discard take
    return .cleanup first ((← commaList placeName).map Token.text)
  if first == "break" || first == "continue" then discard take; return .transfer (first == "break")
  if (← Frame.parallelHead).isSome then return ← parallelCall ctx
  return .operation (← operation ctx) (← suffix)

def Statement.parse (ctx : SyntaxContext) (words : Phrase) : Except String Statement := do
  match words.read ctx (statement ctx) with
  | .ok stmt => return stmt
  | .error reason =>
    -- A comparison within expression arguments has the same opening
    -- token as type arguments in an explicit place operation.
    unless words.callOpening do throw reason
    if let .ok e := words.read ctx Frame.valueExpression then
      match e with
      | .call .. | .propagate _ (.call ..) => return .invoke e
      | _ => pure ()
    throw reason

end Vive.Compiler.Correspondence.Framed
