-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.OperandHints
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Expressions.Emit
import Vive.Surface.Frame.OperationSyntax

/-! Elaborate physical calls, worker launches and primitive operations.
    A logical caller can use a fresh destination of the inferred type. -/
namespace Vive.Surface.Frame
open Source.Targets (HandlerKind handlerVerbs)

def captureWord (site : Site) (src : String) (reuse? : Option Nat := none) : Compile String := do
  let dst ← handlerSlot (← get).wordTemps reuse? freshWord fun slot =>
    modify fun s => {s with wordTemps := s.wordTemps.push slot}
  emit site ["set",dst,src]
  return dst

/-- A storage call may follow a host reply that touched the shared
    word used by an earlier ordinary call. Supply its literals afresh. -/
def handlerCall (site : Site) (verb target owner : String) (args : List String)
    (reads : Nat → Bool := fun _ => true) : Compile (List String) := do
  let values ← handlerWords (@captureWord site) reads args
  return verb :: target :: owner :: values

private def needsPlace (key : String) : Compile Bool := do
  unless simpleDestination key do return false
  let some dst ← visiblePlace? key | return true
  return (← placeType dst).isNone

private def needsDeclaration (f : Source.Formal) (n : String) : Compile Bool := do
  if f.live || n == "_" then return false
  needsPlace n

def State.resultHint? (s : State) := s.placeTypes.hint? s.calls.nominals

/-- Determine any type arguments hidden from Core and declare missing results. -/
private def inferOutputStorage (c : Callable) (formals : List Source.Formal)
    (actuals : List String) (store : Option (HandlerKind × String)) : Compile (Callable × List Source.Formal) := do
  if c.typeParams.isEmpty then return (c,formals)
  let args := formals.zip actuals
  let needed ← c.frame.withTypes fun typeOf => args.anyM fun (f,n) => do
    unless ← needsDeclaration f n do return false
    let ty := (typeOf f).getD "word"
    return needsTypeArgument c.typeParams (unanchored ty)
  let st ← get
  unless needed || c.erasedPrefix st.calls.aliasScope != 0 || (store.isSome && actuals.any numeral) do return (c,formals)
  let c ← liftM (← st.calls.inferPlaces c store args nameType st.resultHint?)
  return (c,c.frame.formals.drop (store.elim 0 (·.1.roles)))

private def originIndex (row : List (Source.Formal × String)) : Thunk (Std.HashMap String String) :=
  ⟨fun _ => row.foldl (fun m (f,n) => m.insert f.name n) {}⟩

/-- Use the instantiated layout for a named result on either edge. -/
def declareCallOutputs (start : Token) (c : Callable) (formals : List Source.Formal)
    (actuals : List String) (declared : Array Token := #[]) : Compile Unit := c.frame.withTypes fun typeOf => do
  let row := formals.zip actuals
  let operands := originIndex row
  for (f,n) in row do
    if ← needsDeclaration f n then
      let ty := (typeOf f).getD "word"
      let ty ← if needsTypeArgument c.typeParams (unanchored ty) then
        ((← get).resultHint? n).elim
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
      -- The call reader checked its actuals before selecting these slots.
      -- An indexed edit introduces its names at the written result roles.
      let token := (declared.find? (·.text == n)).getD (start.toSite.forwarded n)
      let dst ← declare token place.ty
      beginResult start.toSite dst place.ty

private def callActuals (site : Token) (layout : CallLayout) (skip : Nat)
    (row : List String) (tokens : List Token) : Compile (CallLayout × List String) := do
  let s ← get
  if tokens.isEmpty then return (if skip == 0 then layout else layout.atCut s.calls skip row,row)
  let c := layout.callee
  let fields := c.argumentFields skip
  let args ← expandRangeM site tokens fields (·.text == "..") fun gap omitted => do
    let defaults := c.handlerDefaults
    omitted.mapM fun
      | .group marker | .capability marker => s.forwardRole gap marker false id
      | .slot f => match defaults[f.name]? with
        | some value => pure (gap.toSite.token value)
        | none => s.forwardRole gap f.name f.live id
  let actuals := args.map Token.text
  let layout := layout.atCut s.calls skip actuals
  for t in args, field in layout.callee.argumentFields skip do
    if let .slot f := field then
      if !f.live then syntaxP (s.checkDestination t)
  return (layout,actuals)

/-- Forward the places following any roles supplied by a store. -/
def callPlaces (start : Token) (known : Option CallLayout) (args : List String)
    (store : Option (HandlerKind × String) := none) (written : List Token := []) : Compile (String × List String) := do
  let named := args.contains ".."
  let some layout := known
    | if named then problem start s!"unknown signature for {start.text}" else pure (start.text,args)
  let skip := store.elim 0 (·.1.roles)
  let operands := if named && written.isEmpty then args.map start.toSite.token else written
  let (layout,actuals) ← callActuals start layout skip args operands
  let c := layout.callee
  let values ← c.widenInputs (← get).calls (← get).shapes (c.argumentFields skip) actuals nameType fun x ty d => do
    promoteInteger start.toSite (← resolve x) ty d
  let (fields,places) := layout.individuals skip values
  let (callee,fields) ← inferOutputStorage c fields places store
  let values ← callee.handlerNumerals store (← get).shapes values fun ty op vs => do
    let n ← freshSlot ty
    emit start.toSite (op :: n :: vs)
    return n
  if fields.any (!·.live) then declareCallOutputs start callee fields places
  return (callee.applied start.text,values)

private def declarePrimitiveOutputs (site : Site) (op : String) (args : List String) : Compile Unit := do
  if let some (shape,dsts,src) := ResultShape.operands? op args id then
    if ← dsts.anyM needsPlace then
      let st ← get
      if let some types := shape.types? st.calls st.shapes (← nameType src) st.path then
        for (dst,ty) in dsts.zip types do
          if ← needsPlace dst then
            let ty := (st.resultHint? dst).getD ty
            let place ← declare (site.forwarded dst) ty
            if shape matches .item then beginResult site place ty
  for dst in args.take (wordResults op) do
    if simpleDestination dst && !(← get).cursor.hasPlace dst then
      discard <| declare (site.forwarded dst) "word"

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
  let names ← expandRangeM start parts fields (· == "..") fun _ omitted => do
    let s ← get
    omitted.mapM fun (key,_) => do
      let t := s.calls.recordKey (← s.forwardRole start key false id)
      if !unpack && !s.cursor.hasPlace t.text &&
          !(selectorParts t).head?.any (fun root => s.cursor.hasPlaceAt root.placeKey.unquoted) then
        problem start (missingPlace key)
      return t.text
  unless unpack && names.length == fields.length do return record :: names
  let places ← (names.zip fields).mapM fun (n,(_,ty)) => do
    if n == "_" then return ← freshSlot ty
    if ← needsPlace n then discard <| declare (start.toSite.forwarded n) ty
    return n
  return record :: places

private def primitiveOperands (start : Token) (op : String) (args : List String) (tokens : List Token) :
    Compile (List String) := do
  declarePrimitiveOutputs start.toSite op args
  if (Source.LayoutQuery.fromOp? op).isSome then return (← get).calls.nominals.layoutOperands args
  if op == "pack" || op == "unpack" then
    let gap := (tokens.find? (·.text == "..")).getD start
    return ← recordOperands gap args (op == "unpack")
  return args

private def workerArgument (site : Site) (mode : CallMode) (x : String)
    (declared : Option String := none) : Compile String := do
  captureUse x mode
  let s ← get
  let some ty := s.types[x]? <|> immediateType? x <|> declared | return x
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
  let some closure := (← get).localCalls[target]? | return (c.applied target, actuals)
  let hidden ← closure.actuals.mapM fun (x,mode) => do
    let f : Source.Formal := {
      name := x, type := ← placeType x, live := true
      mode := if mode == .read then .read else if mode == .edit then .edit else .place}
    return (f, ← workerArgument site mode x f.type)
  return (closure.target, actuals ++ hidden)

/-- A primitive can introduce storage. A written destination has its
    own scope even when the operator came from a different file. -/
private def primitiveDestinations (s : State) (op : String) (tokens : List Token) : Parse Unit := do
  if tokens.isEmpty then return
  let outputs := match ResultShape.operands? op tokens Token.text with
    | some (_,destinations,_) => destinations
    | none => if op == "unpack" then tokens.drop 1 else tokens.take (wordResults op)
  for t in outputs do s.checkDestination t

def primitiveOperation (start : Token) (op : String) (prepare : Compile (List String × List Token)) : Compile (List String) := do
  if op == "call" || op.startsWith "call." then
    problem start "use 'invoke' for a physical call"
  let st ← get
  -- A private procedure can share a primitive's spelling. Mention
  -- it only when the operands cannot form the primitive.
  let words ← try
    let (args,tokens) ← prepare
    if let some kind := handlerVerbs.lookup op then
      let handler :: store :: index :: rest := args
        | problem start s!"{op} requires a handler, store and coordinates"
      -- A substituted handler can belong to a different file from the operator.
      let t := tokens.head?.getD (start.toSite.token handler)
      let t := {t with text := ← callAt t}
      let n := kind.extraBounds
      let callee ← lookupCall t
      let (grants,arguments) := (rest.drop n).partition (Source.hasMarker · '@')
      let written := (tokens.drop (3+n)).filter fun t => !Source.hasMarker t.text '@'
      let (symbol,places) ← callPlaces t (callee.map Callable.layout) arguments (some (kind,store)) written
      let owner ← resolveArgument store
      let inputs ← (index :: rest.take n ++ places).mapM resolveArgument
      unless st.outer.isEmpty do
        captureUse owner .edit
        if let some c := callee then
          for (x,mode) in ← liftM (c.captureArguments st.calls st.file st.signature kind.roles (inputs.drop (1+n))) do
            captureUse x mode
      let (target,inputs) := match ← lexicalWorker? t.text with
        | none => (symbol,inputs)
        | some fn => (fn.target,inputs ++ fn.actuals.map Prod.fst)
      return ← handlerCall start.toSite op target owner (inputs ++ grants) (handlerReads kind callee)
    syntaxP (primitiveDestinations st op tokens)
    let raw ← primitiveOperands start op args tokens
    let words ← if st.logical.qualifier.isEmpty then pure (op :: raw)
      else Source.Targets.mapM (op :: raw) callTarget
    resolveOperands words
  catch error =>
    requireVisibleCall (start.toSite.token op)
    throw error
  if let ["buffer.repeat",dst,n,seed] := words then
    let values ← handlerWords (@captureWord start.toSite) (fun _ => true) [n,seed]
    return "buffer.repeat" :: dst :: values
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
