-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Expressions.Emit
import Vive.Surface.Frame.OperationSyntax

/-! Elaborate physical calls, worker launches and primitive operations.
    A logical caller can use a fresh destination of the inferred type. -/
namespace Vive.Surface.Frame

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
    (actuals : List String) (store : Option String) : Compile (Callable × List Source.Formal) := do
  if c.typeParams.isEmpty then return (c,formals)
  let args := formals.zip actuals
  let needed ← args.anyM fun (f,n) => do
    unless ← needsDeclaration f n do return false
    let ty := (f.type <|> c.frame.resultType f.name).getD "word"
    return needsTypeArgument c.typeParams (unanchored ty)
  unless needed do return (c,formals)
  let mut evidence := (← get).calls.residentEvidence c (← store.mapM nameType).join
  for (f,n) in args do
    if let some ty := (← nameType n) <|> (← get).placeTypes.named[n]? then
      evidence := evidence.push (f,ty)
  let c ← liftM ((← get).calls.inferStorage c evidence)
  return (c,c.frame.formals.drop (if store.isSome then 1 else 0))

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
      let dst ← declare (start.toSite.token n) place.ty
      beginResult start.toSite dst place.ty

def State.checkDestination (s : State) (t : Token) : Parse Unit := do
  if let some why := s.missingInput? t true then Surface.parseError t "S_NAME" why

private def editorActuals (site : Token) (tokens : List Token) (fields : List Source.Formal) :
    Compile (List String) := do
  let s ← get
  let args ← expandRangeM site tokens fields (·.text == "..") fun gap omitted =>
    omitted.mapM fun f => s.forwardRole gap f.name f.live id
  for t in args, f in fields do
    if !f.live then syntaxP (s.checkDestination t)
  return args.map Token.text

/-- An editor's first formal comes from the indexed store. The remaining
    places use the same forwarding and output inference as an ordinary call. -/
def callPlaces (start : Token) (known : Option CallLayout) (args : List String)
    (store : Option String := none) (written : List Token := []) : Compile (List String) := do
  let named := args.contains ".."
  let some ⟨c,slots?⟩ := known
    | if named then problem start s!"unknown signature for {start.text}" else pure args
  let skip := if store.isSome then 1 else 0
  let some slots := slots? | do
    unless named do return args
    match forwardPlaces args ((c.frameOperands (·.name)).drop skip) id with
    | .ok places => return places
    | .error why => problem start why
  let formals := slots.drop skip
  let actuals ← if !written.isEmpty then editorActuals start written formals
    else if named then forwardActuals start args formals (·.name) (·.live)
    else pure args
  let (callee,fields) ← inferOutputStorage c formals actuals store
  let values ← if store.isSome then pure actuals else
    c.widenInputs (← get).shapes formals actuals nameType fun x ty d => do
      promoteInteger start.toSite (← resolve x) ty d
  declareCallOutputs start callee fields actuals
  return values

private def declarePrimitiveOutputs (site : Site) (op : String) (args : List String) : Compile Unit := do
  if let some (shape,dsts,src) := ResultShape.operands? op args id then
    if ← dsts.anyM needsPlace then
      if let some types := shape.types? (← get).calls (← get).shapes (← nameType src) then
        for (dst,ty) in dsts.zip types do
          if ← needsPlace dst then discard <| declare (site.token dst) ((← get).placeTypes.named.getD dst ty)
  for dst in args.take (wordResults op) do
    if simpleDestination dst && !(← get).cursor.hasPlace dst then
      discard <| declare (site.token dst) "word"

private def recordOperands (start : Token) (args : List String) (unpack : Bool) : Compile (List String) := do
  unless unpack || args.contains ".." do return args
  let record :: parts := args | problem start "expected a record place"
  if unpack then captureUse (← resolveArgument record) .take
  let shapes := (← get).shapes
  let ty ← nameType record
  let fields? ←
    if parts.contains ".." then do
      let some ty := ty | problem start "forwarding requires a typed record place"
      some <$> liftM (shapes.fields ty)
    else pure (ty.bind fun t => (shapes.fields t).toOption)
  let some fields := fields? | return args
  let names ← forwardActuals start parts fields Prod.fst (fun _ => !unpack)
  unless unpack && names.length == fields.length do return record :: names
  let places ← (names.zip fields).mapM fun (n,(_,ty)) => do
    if n == "_" then return ← freshSlot ty
    if ← needsPlace n then discard <| declare (start.toSite.token n) ty
    return n
  return record :: places

private def primitiveOperands (start : Token) (op : String) (args : List String) (tokens : List Token) :
    Compile (List String) := do
  declarePrimitiveOutputs start.toSite op args
  if (Source.LayoutQuery.fromOp? op).isSome then return (← get).calls.nominals.layoutOperands args
  if op == "edit.call" then
    let handler :: store :: index :: rest := args
      | problem start "edit.call requires a handler, store and index"
    let t := start.toSite.token handler
    let places ← callPlaces t ((← lookupCall t).map Callable.layout) rest (some store) (tokens.drop 3)
    return handler :: store :: index :: places
  if op == "pack" || op == "unpack" then
    let gap := (tokens.find? (·.text == "..")).getD start
    return ← recordOperands gap args (op == "unpack")
  return args

private def workerArgument (site : Site) (mode : CallMode) (x : String)
    (declared : Option String := none) : Compile String := do
  captureUse x mode
  let s ← get
  let some ty := s.types[x]? <|> declared | return x
  let some op := mode.workerCopy? s.calls s.shapes ty | return x
  let tmp ← freshSlot ty
  emit site [op,tmp,x]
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

def workerWords (row : String × List (Source.Formal × String)) := workerCut row.1 (row.2.map Prod.snd)

/-- A primitive can introduce storage. A written destination has its
    own scope even when the operator came from a different file. -/
private def primitiveDestinations (s : State) (op : String) (tokens : List Token) : Parse Unit := do
  if tokens.isEmpty then return
  let outputs := match ResultShape.operands? op tokens Token.text with
    | some (_,destinations,_) => destinations
    | none => if op == "unpack" then tokens.drop 1 else tokens.take (wordResults op)
  for t in outputs do s.checkDestination t

def primitiveOperation (start : Token) (op : String) : Compile (List String) := do
  if op == "call" || op.startsWith "call." then
    problem start "use 'invoke' for a physical call"
  let st ← get
  -- A private procedure can share a primitive's spelling. Mention
  -- it only when the operands cannot form the primitive.
  let words ← try
    -- A literal handler belongs to the template. A substituted one
    -- belongs to the caller, even on the same operation line.
    let handler? ← if op == "edit.call" || op == "split.call" || op == "ranges.call" then
        some <$> syntaxP (Surface.peekAt 1)
      else pure none
    let (args,tokens) ← syntaxP (st.calls.primitiveArguments op (st.operand [",",")"]))
    let args ← match handler?,args with
      | some t, name :: rest => pure ((← callAt {t with text := name}) :: rest)
      | _,_ => pure args
    syntaxP (primitiveDestinations st op tokens)
    let raw ← primitiveOperands start op args tokens
    let words ← if handler?.isSome || st.logical.qualifier.isEmpty then pure (op :: raw)
      else Source.Targets.mapM (op :: raw) callTarget
    resolveOperands words
  catch error =>
    requireVisibleCall (start.toSite.token op)
    throw error
  if op == "tabulate" then return words.map (← get).codes.extent
  return words

open Expressions (mark jump)

inductive Operation where
  | single (site : Site) (words : List String) (enclosing? : Option (List Close) := none)
  | joined (site : Site) (jobs : List String) (left right : WorkerRelease)

/-- A test observes the callee's exits. Before the test, propagation
    still unwinds every input that has already been evaluated. -/
def branchInputs (site : Site) (enclosing : List Close) (enter : String → String → Compile Unit)
    (yes no : String) : Compile Unit := do
  let keep := (enclosing.head?.map (·.id)).getD 0
  if keep == (← get).mark then return ← enter yes no
  let refused ← recoveryTarget ⟨no,keep⟩
  if ((← get).closing.takeWhile (·.id != keep)).any (·.onSuccess) then
    let ready ← freshLabel
    enter ready refused
    mark site ready
    closeTo keep
    jump site yes
  else enter yes refused
  modify fun s => {s with closing := enclosing}

def Operation.site : Operation → Site
  | .single site .. | .joined site .. => site

def Operation.refusal (op : Operation) (label : String) : Compile String :=
  match op with
  | .single _ _ (some enclosing) => recoveryTarget ⟨label,(enclosing.head?.map (·.id)).getD 0⟩
  | _ => pure label

private def emitJoin (site : Site) (jobs : List String) (left right : WorkerRelease)
    (targets : List String) : Compile Unit := do
  let (labels,tails) ← left.routes right targets freshLabel
  emit site ("parallel" :: jobs ++ "->" :: labels)
  for ((target,slots),label) in tails do
    mark site label
    for slot in slots do emit site ["drop",slot]
    jump site target

def Operation.branch (op : Operation) (yes no : String) : Compile Unit :=
  match op with
  | .single site words none => emitBranch site words yes no
  | .single site words (some enclosing) => branchInputs site enclosing (emitBranch site words) yes no
  | .joined site jobs left right => emitJoin site jobs left right [yes,no,no,no,no]

def Operation.dispatch (op : Operation) (suffix : List String) : Compile Unit := do
  match op with
  | .single site words none => emit site (words ++ suffix)
  | .single site words (some enclosing) =>
    match suffix with
    | ["->",yes,no] => op.branch yes no
    | ["->",both] => op.branch both both
    | _ =>
      emit site (words ++ suffix)
      closeTo ((enclosing.head?.map (·.id)).getD 0)
      modify fun s => {s with closing := enclosing}
  | .joined site jobs left right =>
    match suffix with
    | ["?"] =>
      let yes ← freshLabel
      let no ← freshLabel
      op.branch yes no
      mark site no
      emitFailure site
      mark site yes
    | ["else",no] =>
      let yes ← freshLabel
      op.branch yes no
      mark site yes
    | ["->",yes,no] => op.branch yes no
    | "->" :: labels => emitJoin site jobs left right labels
    | _ => emit site ("parallel" :: jobs ++ suffix)

end Vive.Surface.Frame
