-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Arguments
import Vive.Surface.Frame.CallRole
import Vive.Surface.Frame.PlaceBinding

/-! Elaborate physical calls, worker launches and primitive operations.
    A logical caller can use a fresh destination of the inferred type. -/
namespace Vive.Surface.Frame

/-- A joined operand may start with a private root and still name a field
    or index. Only the complete simple name can introduce a slot. -/
def simpleDestination (dst : String) : Bool :=
  Identifier.valid dst || (privateName dst &&
    (dst.toSubstring.drop privateStem.length).all (fun c => c.isAlphanum || c == '_'))

/-- Number of implicit word destinations in the logical operation spelling. -/
def wordResults : String → Nat
  | "divmod" => 2
  | "set" | "shl" | "shr" | "clz" | "ctz" | "sext" | "sar" | "mulhi"
  | "bytes.load" | "bytes.read" | "span.load"
  | "view.len" | "array.len" | "bytes.len" | "span.len" | "slots.len" | "buffer.len" | "slice.len" | "owner.len"
  | "slots.capacity" | "buffer.capacity" | "slice.equal" => 1
  | op => if (Source.LayoutQuery.fromOp? op).isSome || op.startsWith "select." || (Core.IR.LaneOp.parse? op).isSome then 1 else 0

/-- A nested physical call can initialize a place assigned later on a
    different edge. Index assignment targets once on the first such call.
    Only the normalized statement heads matter, never RHS expressions. -/
private def assignmentTargets (tokens : Array Token) : Std.HashSet String := Id.run do
  let mut names := {}
  let token := fun (i : Nat) => (tokens[i]?.map Token.text).getD ""
  for i in [1:tokens.size] do
    let head := token i
    if head == "=" then
      let mut j := i-1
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

/-- A fresh destination receives the shape selected by the operation.
    The checked operation still establishes permission and loan origin. -/
inductive ResultShape where
  | range | slice | copy | item | loan | cell | buffer | payload (tag : String)

def ResultShape.operands? (op : String) (args : List String) : Option (ResultShape × List String × String) :=
  match op, args with
  | "view.open", [dst,src,_,_] => some (.range,[dst],src)
  | "slice.open", [dst,src,_,_] => some (.slice,[dst],src)
  | "dup", [dst,src] => some (.copy,[dst],src)
  | "cell.from_buffer", [dst,src] => some (.cell,[dst],src)
  | "buffer.from_cell", [dst,src] => some (.buffer,[dst],src)
  | "slots.take", [src,_,dst] | "buffer.take", [src,dst] | "cell.take", [src,dst] => some (.item,[dst],src)
  | "slots.borrow", [dst,src,_] | "buffer.borrow", [dst,src,_]
  | "cell.borrow", [dst,src,_] | "cell.borrow", [dst,src] => some (.loan,[dst],src)
  | "case", src :: tag :: dst :: rest => some (.payload tag,dst :: rest,src)
  | _, _ => none

def ResultShape.types? (shape : ResultShape) (calls : Callables) (records : RecordShapes)
    (parent : Option String) : Option (List String) := do
  let spelling ← parent
  let ty ← calls.storageType? spelling
  match shape with
  | .range =>
    guard (ty matches .view ..)
    return [(spelling.splitOn "@").head!]
  | .slice => return [(Core.Ty.slice (← ty.sliceElement?)).spelling]
  | .copy => return [ty.referent.spelling]
  | .cell =>
    let .buf elem := ty | none
    return [(Core.Ty.cell elem).spelling]
  | .buffer =>
    let .cell elem := ty | none
    return [(Core.Ty.buf elem).spelling]
  | .item | .loan =>
    let elem ← match ty.referent with
      | .buf e | .slots e | .cell e => some e
      | _ => none
    return [(if shape matches .loan then .ref elem else elem : Core.Ty).spelling]
  | .payload tag =>
    let (value, shared) ← records.variant? spelling
    let fields ← (records.fields value (some tag)).toOption
    return fields.map fun (_,t) => records.caseType value shared t

/-- Core infers the concrete call once the caller's slots are known. Surface
    only needs a substitution to declare a missing generic destination. -/
private def inferOutputStorage (c : Callable) (formals : List Source.Formal)
    (actuals : List String) (store : Option String) : Compile Callable := do
  if c.typeParams.isEmpty then return c
  let args := formals.zip actuals
  let needed ← args.anyM fun (f,n) => do
    unless ← needsDeclaration f n do return false
    let ty := (f.type <|> c.frame.resultType f.name).getD "word"
    return needsTypeArgument c.typeParams (ty.splitOn "@").head!
  unless needed do return c
  let mut evidence := (← get).calls.residentEvidence c (← store.mapM nameType).join
  for (f,n) in args do
    if let some ty := (← nameType n) <|> (← get).placeTypes.named[n]? then
      evidence := evidence.push (f,ty)
  liftM ((← get).calls.inferStorage c evidence)

/-- A field passed as a whole input has its own formal position. Strip
    that actual's prefix before checking any deeper projection. -/
def permitActual (args : List String) (item : String) : Except String Core.Effects.Permit := do
  if let [label,path] := item.splitOn "@" then
    for (actual,i) in args.zipIdx do
      if actual.contains '.' && (path == actual || path.startsWith (actual ++ ".")) then
        return ← Core.Effects.parsePermit args (label ++ "@" ++ toString i ++ path.drop actual.length)
  Core.Effects.parsePermit args item

def integerInto (site : Site) (promotion : Option Core.IntDomain) (dst src : String) : Compile Unit := do
  if promotion.any (·.unrestricted) then emit site ["int.bits",dst,src]
  else emit site ["int.cast",dst,src,"?"]

def promoteInteger (site : Site) (src ty : String) (domain : Core.IntDomain) : Compile String := do
  let out ← freshSlot ty
  integerInto site (some domain) out src
  return out

def widenFrameInputs (site : Site) (c : Callable) (args : List String) : Compile (List String) := do
  c.widenInputs (← get).shapes args nameType fun x ty d => do
    promoteInteger site (← resolve x) ty d

/-- Use the instantiated layout for a named result on either edge. -/
def declareCallOutputs (start : Token) (c : Callable) (formals : List Source.Formal)
    (actuals : List String) : Compile Unit := do
  for (f,n) in formals.zip actuals do
    if ← needsDeclaration f n then
      let spelling := f.type <|> c.frame.resultType f.name
      let ty := spelling.getD "word"
      let ty ← if needsTypeArgument c.typeParams (ty.splitOn "@").head! then
        ((← get).placeTypes.named[n]?).elim
          (problem start s!"declare '{n}' or supply the call's type arguments") pure
        else pure ty
      let actual ← if ty.contains '@' then
          formals.zip actuals |>.mapM fun (formal,arg) => do return (formal.name,← resolveArgument arg)
        else pure []
      let place := (← get).calls.resultPlace ty fun root => (actual.lookup root).getD root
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
  let actuals ← if named then forwardActuals start args (formals.map fun f => (f.name,f.live)) id id else pure args
  if expanded && logical then
    let layout ← inferOutputStorage c formals actuals store
    let values ← if store.isNone then widenFrameInputs start.toSite c actuals else pure actuals
    declareCallOutputs start layout (layout.frame.formals.drop skip) actuals
    return values
  return actuals

inductive CallArguments where
  | places (args : List String)
  | editor (operation : List String)

private def singleOperation (callArgs : Token → Compile CallArguments) (worker := false) : Compile (Site × List String) := do
  let start ← peek
  let isolated ← if !worker && placeName (← peekAt 1).text then accept "isolated" else pure false
  let limit ← if !worker && start.text == "permit" && (← peekAt 1).text == "[" then do
      discard take
      expect "["
      let items ← if (← peek).text == "]" then pure "" else wordsUntil ["]"]
      expect "]"
      pure (some (if items.isEmpty then [] else items.splitOn ","))
    else pure none
  let explicit ← accept "invoke"
  let op ← callTarget (← wordsUntil ["("])
  let invoke := worker || isolated || limit.isSome || explicit || ((← get).logical.isSome && (← hasCall (Source.Targets.name op)))
  if invoke then
    let binding ← if (← get).logical.isSome then callArgs (start.toSite.token op)
      else CallArguments.places <$> arguments
    match binding with
    | .editor operation =>
      if worker || isolated || limit.isSome then
        problem start "an indexed edit requires an ordinary call"
      return (start.toSite,operation)
    | .places args =>
      let raw ← callPlaces start op args
      let kind ← if let some limit := limit then
          let permits ← match limit.mapM (permitActual raw) with
            | .ok ps => pure ps
            | .error why => problem start why
          pure (Core.Effects.callSpelling permits)
        else pure (if isolated then "call.isolated" else "call")
      return (start.toSite, ← resolveOperands (kind :: op :: raw))
  let args ← arguments
  if (← get).logical.isSome then
    if let some (shape,dsts,src) := ResultShape.operands? op args then
      if ← dsts.anyM needsPlace then
        if let some types := shape.types? (← get).calls (← get).shapes (← nameType src) then
          for (dst,ty) in dsts.zip types do
            if ← needsPlace dst then discard <| bindOutput (start.toSite.token dst) ((← get).placeTypes.named.getD dst ty)
    for dst in args.take (wordResults op) do
      if simpleDestination dst && !(← get).cursor.hasPlace dst then
        discard <| bindLocal (start.toSite.token dst) "word"
  let raw ← if (Source.LayoutQuery.fromOp? op).isSome then do
      pure ((← get).calls.nominals.layoutOperands args)
    else if op == "edit.call" then do
      let handler :: store :: index :: rest := args
        | problem start "edit.call requires a handler, store and index"
      let places ← callPlaces start (← callTarget handler) rest (some store)
      pure (handler :: store :: index :: places)
    else if ["pack","unpack"].contains op && (args.contains ".." ||
        (op == "unpack" && (← get).logical.isSome)) then do
      let record :: parts := args | problem start "expected a record place"
      let shapes := (← get).shapes
      let ty ← nameType record
      let fields ← if parts.contains ".." then do
        let some ty := ty | problem start "forwarding requires a typed record place"
        some <$> liftM (shapes.fields ty)
        else pure (ty.bind fun t => (shapes.fields t).toOption)
      if let some fields := fields then
        let names ← forwardActuals start parts (fields.map fun f => (f.1,op == "pack")) id id
        if op == "unpack" && (← get).logical.isSome then
          for (n,(_,ty)) in names.zip fields do
            if ← needsPlace n then discard <| bindOutput (start.toSite.token n) ty
        pure (record :: names)
      else pure args
    else pure args
  let hasScope := !(← get).calls.localTargets.isEmpty || (← get).logical.any (!·.qualifier.isEmpty)
  let words ← if hasScope then Source.Targets.mapM (op :: raw) callTarget
    else pure (op :: raw)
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

private def workerCall (callArgs : Token → Compile CallArguments) : Compile (List String) := do
  let (site,words) ← singleOperation callArgs true
  let _ :: target :: args := words | return words.drop 1
  let some c ← lookupCall (site.token target) | return target :: args
  let fs := c.frame.formals
  unless fs.length == args.length do return target :: args
  let actuals ← (fs.zip args).mapM fun (f,x) => workerArgument site (c.mode f) x f.type
  let some closure := (← get).localCalls[target]? | return target :: actuals
  let hidden ← closure.actuals.mapM fun (x,mode) => workerArgument site mode x
  return closure.target :: actuals ++ hidden

def operationHead (callArgs : Token → Compile CallArguments := fun _ => CallArguments.places <$> arguments) : Compile (Site × List String) := do
  if (← peek).text != "parallel" || (← peekAt 1).text == "(" then return ← singleOperation callArgs
  let site := (← take).toSite
  let left ← workerCall callArgs
  expect "|"
  let right ← workerCall callArgs
  return (site,"parallel" :: left ++ ["|"] ++ right)

/-- The binary form groups joined refusals and untouched launch refusal.
    Core still checks the complete incoming frame on each of these edges. -/
def emitBranch (site : Site) (words : List String) (yes no : String) : Compile Unit :=
  emit site (words ++ ["->",yes,no] ++ (if words.head? == some "parallel" then [no,no,no] else []))

end Vive.Surface.Frame
