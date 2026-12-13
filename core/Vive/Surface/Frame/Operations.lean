-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Parser
import Vive.Surface.Frame.OperationSyntax
import Vive.Surface.IntegerOp

/-! Elaborate physical calls, worker launches and primitive operations.
    A logical caller can use a fresh destination of the inferred type. -/
namespace Vive.Surface.Frame

/-- A nested physical call can initialize a place assigned later on a
    different edge. Index assignment targets once on the first such call.
    Only the normalized statement heads matter, never RHS expressions. -/
private def assignmentTargets (tokens : Array Token) : Std.HashSet String := Id.run do
  let mut names := {}
  let token := fun (i : Nat) => (tokens[i]?.map Token.text).getD ""
  for i in [1:tokens.size] do
    let head := token i
    if head == "=" then
      let mut j := if (IntegerOp.parse? (token (i-1))).isSome then i-2 else i-1
      repeat
        let annotation := token (j-1) == ":" && tokens[j-1]!.line == tokens[j]!.line
        if !placeName (token j) || [".","let"].contains (token (j-1)) || annotation then break
        names := names.insert (token j)
        if j < 2 || token (j-1) != "," then break
        j := j-2
    if !["{","}",";",":"].contains (token (i-1)) then continue
    if head == "for" then
      let j := if token (i+2) == "," then i+3 else i+1
      if token j == "set" && token (j+1) != "in" && token (j+2) == "in" then
        names := names.insert (symbolText tokens[j+1]!)
    if head == "read" && token (i+2) == "[" then
      let mut j := i+3
      let mut depth := 1
      while j < tokens.size && token j != ";" do
        if token j == "[" then depth := depth+1
        if token j == "]" then depth := depth-1
        if depth == 0 && ["(",","].contains (token (j-1)) then names := names.insert (token j)
        j := j+1
    let dotted := token (i+1) == "."
    let pos := if dotted then i+3 else i+1
    if token pos == "(" then
      let op := if dotted then head ++ "." ++ token (i+2) else head
      for j in [:wordResults op] do names := names.insert (token (pos+1+2*j))
  return names

private def bindOutput (name : Token) (ty : String) (callResult := false) : Compile String := do
  if !(← get).nested then return ← declare name ty
  let targets ← match (← get).assignmentTargets with
    | some names => pure names
    | none => do
      let names := assignmentTargets (← get).cursor.tokens
      modify fun s => {s with assignmentTargets := some names}
      pure names
  let before := (← get).locals.size
  let slot ← if targets.contains name.text then bindLocal name ty else declare name ty
  if callResult && (← get).locals.size != before then beginResult name.toSite slot ty
  return slot

private def needsPlace (key : String) : Compile Bool := do
  unless simpleDestination key do return false
  let some dst ← visiblePlace? key | return true
  return (← placeType dst).isNone

private def needsDeclaration (f : Source.Formal) (n : String) : Compile Bool := do
  if f.live || n == "_" then return false
  needsPlace n

/-- Core infers the concrete call once the caller's slots are known. Surface
    only needs a substitution to declare a missing generic destination. -/
private def inferOutputStorage (c : Callable) (formals : List Source.Formal)
    (actuals : List String) (store : Option String) : Compile Callable := do
  if c.typeParams.isEmpty then return c
  let args := formals.zip actuals
  let needed ← args.anyM fun (f,n) => do
    unless ← needsDeclaration f n do return false
    let ty := (f.type <|> c.frame.resultType f.name).getD "word"
    return needsTypeArgument c.typeParams (unanchored ty)
  unless needed do return c
  let mut evidence := (← get).calls.residentEvidence c (← store.mapM nameType).join
  for (f,n) in args do
    if let some ty := (← nameType n) <|> (← get).placeTypes.named[n]? then
      evidence := evidence.push (f,ty)
  liftM ((← get).calls.inferStorage c evidence)

def widenFrameInputs (site : Site) (c : Callable) (args : List String) : Compile (List String) := do
  c.widenInputs (← get).shapes args nameType fun x ty d => do
    promoteInteger site (← resolve x) ty d

private def originIndex (row : List (Source.Formal × String)) : Thunk (Std.HashMap String String) :=
  ⟨fun _ => row.foldl (fun m (f,n) => m.insert f.name n) {}⟩

/-- Use the instantiated layout for a named result on either edge. -/
def declareCallOutputs (start : Token) (c : Callable) (formals : List Source.Formal)
    (actuals : List String) : Compile Unit := do
  let row := formals.zip actuals
  let operands := originIndex row
  for (f,n) in row do
    if ← needsDeclaration f n then
      let spelling := f.type <|> c.frame.resultType f.name
      let ty := spelling.getD "word"
      let ty ← if needsTypeArgument c.typeParams (unanchored ty) then
        ((← get).placeTypes.named[n]?).elim
          (problem start s!"declare '{n}' or supply the call's type arguments") pure
        else pure ty
      -- Only scoped records need substitution. Earlier destinations
      -- can introduce bindings, so resolve a root in the current scope.
      let s ← get
      let place := s.calls.resultPlace ty fun root =>
        let receiver? := (row.head?.filter (·.1.name == root)).map Prod.snd
        match receiver? <|> operands.get[root]? with
        | some arg => Id.run (mapArgument (pure ∘ s.path) arg)
        | none => root
      discard <| bindOutput (start.toSite.token n) place.ty true

/-- An editor's first formal comes from the indexed store. The remaining
    places use the same forwarding and output inference as an ordinary call. -/
private def callPlaces (start : Token) (target : String) (args : List String)
    (store : Option String := none) : Compile (List String) := do
  let named := args.contains ".."
  let logical := (← get).logical.isSome
  unless named || logical do return args
  let some c ← lookupCall (start.toSite.token target)
    | if named then problem start s!"unknown signature for {target}" else pure args
  let skip := if store.isSome then 1 else 0
  let expanded := c.frame.entry.length == c.frame.formals.length
  let formals := c.frame.formals.drop skip
  if named && !expanded then problem start "forward named places from an expanded frame"
  let actuals ← if named then forwardActuals start args formals (·.name) (·.live) else pure args
  if expanded && logical then
    let layout ← inferOutputStorage c formals actuals store
    let values ← if store.isNone then widenFrameInputs start.toSite c actuals else pure actuals
    declareCallOutputs start layout (layout.frame.formals.drop skip) actuals
    return values
  return actuals

inductive CallArguments where
  | places (args : List String)
  | editor (operation : List String)

private def invocation (start : Token) (target : String) (policy : CallPrefix)
    (worker : Bool) (callArgs : Token → Compile CallArguments) : Compile (List String) := do
  let binding ← if (← get).logical.isSome then callArgs (start.toSite.token target)
    else CallArguments.places <$> arguments
  match binding with
  | .editor operation =>
    if worker || (policy matches .isolated | .permit _) then
      problem start "an indexed edit requires an ordinary call"
    return operation
  | .places args =>
    let raw ← callPlaces start target args
    let kind ← match policy.opcode raw with
      | .ok name => pure name
      | .error why => problem start why
    resolveOperands (kind :: target :: raw)

private def declarePrimitiveOutputs (site : Site) (op : String) (args : List String) : Compile Unit := do
  if let some (shape,dsts,src) := ResultShape.operands? op args then
    if ← dsts.anyM needsPlace then
      if let some types := shape.types? (← get).calls (← get).shapes (← nameType src) then
        for (dst,ty) in dsts.zip types do
          if ← needsPlace dst then discard <| bindOutput (site.token dst) ((← get).placeTypes.named.getD dst ty)
  for dst in args.take (wordResults op) do
    if simpleDestination dst && !(← get).cursor.hasPlace dst then
      discard <| bindLocal (site.token dst) "word"

private def recordOperands (start : Token) (args : List String) (unpack : Bool) : Compile (List String) := do
  let declareFields := unpack && (← get).logical.isSome
  unless declareFields || args.contains ".." do return args
  let record :: parts := args | problem start "expected a record place"
  let shapes := (← get).shapes
  let ty ← nameType record
  let fields? ←
    if parts.contains ".." then do
      let some ty := ty | problem start "forwarding requires a typed record place"
      some <$> liftM (shapes.fields ty)
    else pure (ty.bind fun t => (shapes.fields t).toOption)
  let some fields := fields? | return args
  let names ← forwardActuals start parts fields Prod.fst (fun _ => !unpack)
  if declareFields then
    for (n,(_,ty)) in names.zip fields do
      if ← needsPlace n then discard <| bindOutput (start.toSite.token n) ty
  return record :: names

private def primitiveOperands (start : Token) (op : String) (args : List String) : Compile (List String) := do
  if (← get).logical.isSome then declarePrimitiveOutputs start.toSite op args
  if (Source.LayoutQuery.fromOp? op).isSome then return (← get).calls.nominals.layoutOperands args
  if op == "edit.call" then
    let handler :: store :: index :: rest := args
      | problem start "edit.call requires a handler, store and index"
    let places ← callPlaces start (← callTarget handler) rest (some store)
    return handler :: store :: index :: places
  if op == "pack" || op == "unpack" then return ← recordOperands start args (op == "unpack")
  return args

private def singleOperation (callArgs : Token → Compile CallArguments) (worker := false) : Compile (Site × List String) := do
  let ⟨start,policy,target⟩ ← syntaxP (CallHead.read worker)
  let op ← callTarget target
  if worker || !(policy matches .infer) || ((← get).logical.isSome && (← hasCall (Source.Targets.name op))) then
    return (start.toSite, ← invocation start op policy worker callArgs)
  let raw ← primitiveOperands start op (← arguments)
  let hasScope := !(← get).calls.localTargets.isEmpty || (← get).logical.any (!·.qualifier.isEmpty)
  let words ← if hasScope then Source.Targets.mapM (op :: raw) callTarget else pure (op :: raw)
  return (start.toSite, ← resolveOperands words)

/-- Read inputs are snapshots. Core sees the original storage of every
    edited or consumed place, including implicit closure arguments. -/
private def workerArgument (site : Site) (mode : CallMode) (x : String)
    (declared : Option String := none) : Compile String := do
  captureUse x mode
  unless mode == .read || mode == .value do return x
  let some ty := (← get).types[x]? <|> declared | return x
  let some scalar := (← get).shapes.scalar? ty | return x
  let tmp ← freshSlot ty
  emit site [if scalar == .word then "set" else "dup",tmp,x]
  return tmp

/-- The dispatcher receives the written frame followed by the lexical
    captures. Hidden roles are named for their enclosing places. -/
def workerFrame (site : Site) (target : String) (c : Callable) (args : List String) :
    Compile (String × List (Source.Formal × String)) := do
  let actuals ← (c.frame.formals.zip args).mapM fun (f,x) => do
    return (f, ← workerArgument site (c.mode f) x f.type)
  let some closure := (← get).localCalls[target]? | return (target, actuals)
  let hidden ← closure.actuals.mapM fun (x,mode) => do
    let f : Source.Formal := {
      name := x, type := ← placeType x, live := true
      mode := if mode == .read then .read else if mode == .edit then .edit else .place}
    return (f, ← workerArgument site mode x f.type)
  return (closure.target, actuals ++ hidden)

def workerWords (row : String × List (Source.Formal × String)) := row.1 :: row.2.map Prod.snd

private def workerCall (callArgs : Token → Compile CallArguments) : Compile (List String) := do
  let (site,words) ← singleOperation callArgs true
  let _ :: target :: args := words | return words.drop 1
  let some c ← lookupCall (site.token target) | return target :: args
  unless c.frame.formals.length == args.length do return target :: args
  return workerWords (← workerFrame site target c args)

def operationHead (callArgs : Token → Compile CallArguments := fun _ => CallArguments.places <$> arguments) : Compile (Site × List String) := do
  if (← peek).text != "parallel" || (← peekAt 1).text == "(" then return ← singleOperation callArgs
  let site := (← take).toSite
  let left ← workerCall callArgs
  expect "|"
  let right ← workerCall callArgs
  return (site,"parallel" :: left ++ ["|"] ++ right)

end Vive.Surface.Frame
