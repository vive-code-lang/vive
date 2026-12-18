-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Lexer.Decimal
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Frame.Owners
import Vive.Source.Targets
import Vive.Source.LayoutQuery
import Vive.Source.StorageOps
import Vive.Std.Primitives
import Vive.Core.IR.Lanes.Syntax
import Vive.Core.IR.ResourceEffect
import Vive.Core.WordLiteral

/-! Call prefixes and primitive destination types shared by the source readers. -/
namespace Vive.Surface.Frame
open Source.Targets (HandlerKind handlerVerbs)

/-- Bounds and declared inputs are read-only. Leave literals in other
    positions for Core's check that the handler cannot write them back. -/
def handlerReads (kind : HandlerKind) (callee? : Option Callable) (i : Nat) : Bool :=
  let bounds := 1 + kind.extraBounds
  i < bounds || callee?.any fun c => input c c.frame.entry (kind.roles + (i - bounds))
where
  input (c : Callable) : List Source.Field → Nat → Bool
    | .capability _ :: fs, j => input c fs j
    | .slot f :: _, 0 => (c.mode f matches .read | .value)
    | .slot _ :: fs, j+1 => input c fs j
    | _, _ => false

def childReads (verb : String) (callee : Callable) :=
  handlerReads ((handlerVerbs.lookup verb).getD .window) (some callee)

/-- A coordinate denotes a word even if one of the handler's other
    operands lends its whole frame, or the enclosing slot is branded. -/
def Callables.groupCoordinate (s : Callables) (entry : List Source.Field) (outer : Std.HashSet String)
    (state : List String) (src : String) : Bool := Id.run do
  if s.frames.isEmpty then return false
  let label := SourceSlots.operandLabel src
  let member := fun name => Source.hasMarker name '%' &&
    (s.frame? name).any fun (g,_) => g.fields.any (·.name == label)
  return state.any member || entry.any (fun | .group n => member n | _ => false) || outer.any member

/-- Only dispatch literals share scratch. A named coordinate may need to
    remain live while evaluating another call and gets its own slot. -/
@[specialize] def handlerSlot [Monad m] (slots : Array String) (reuse? : Option Nat)
    (fresh : m String) (keep : String → m Unit) : m String := do
  let some i := reuse? | return ← fresh
  if let some dst := slots[i]? then return dst
  let dst ← fresh
  keep dst
  return dst

/-- Protocol grants have no storage position. Leave an unresolved
    frame group and its suffix to Core, which knows the group's width. -/
@[specialize] def handlerWords [Monad m] [MonadLiftT (Except String) m]
    (capture : String → Option Nat → m String) (reads : Nat → Bool) (args : List String) : m (List String) :=
  go 0 [] [] args
where
  @[specialize] go (i : Nat) (saved : List (UInt64 × String)) (rev : List String) : List String → m (List String)
    | [] => pure rev.reverse
    | src :: xs =>
      if Source.hasMarker src '%' then pure (rev.reverseAux (src :: xs))
      else if Source.hasMarker src '@' then go i saved (src::rev) xs
      else do
        let word? ← liftM (Core.wordLiteral? src)
        match word?.filter (fun _ => reads i) with
        | none => go (i+1) saved (src::rev) xs
        | some n =>
          match saved.lookup n with
          | some arg => go (i+1) saved (arg::rev) xs
          | none =>
            let arg ← capture src (some saved.length)
            go (i+1) ((n,arg)::saved) (arg::rev) xs

/-- Use the most specific supplied input as the root of a resource path.
    An explicit slot number always selects a physical input. -/
def permitActual (args : List (String × Nat)) (item : String) : Except String Core.Effects.Permit := do
  let [label,path] := item.splitOn "@" | return ← Core.Effects.parsePermit [] item
  if path.front.isDigit then return ← Core.Effects.parsePermit [] item
  let mut width := 0
  let mut slot := 0
  for (actual,i) in args do
    if actual.length > width && (path == actual || path.startsWith (actual ++ ".")) then
      width := actual.length
      slot := i
  if width == 0 then return ← Core.Effects.parsePermit [] item
  Core.Effects.parsePermit [] (label ++ "@" ++ toString slot ++ path.drop width)

/-- Omitted inputs and written numerals use the same specialized slots. -/
def Callable.handlerDefaults (c : Callable) : Std.HashMap String String :=
  .ofList (((c.frame.logical.bind (·.defaults?)).getD []).map fun (name,n) => (name,toString n))

/-- Infer from the resident type or from the two same-typed children. -/
private def Callables.handlerEvidence [Monad m] (calls : Callables) (callee : Callable)
    (store : Option (HandlerKind × String)) (typeOf : String → m (Option String)) :
    m (Array (Source.Formal × String)) := do
  let some (kind,key) := store | return #[]
  let some first := callee.frame.formals.head? | return #[]
  if (callee.inputHint first).isSome then return #[]
  let some elem := (← typeOf key).bind calls.residentType? | return #[]
  return #[(first,if kind matches .edit then elem else s!"mutslice<{elem}>")]

@[inline] def numeral (x : String) := x.front.isDigit || (x.front == '-' && (x.drop 1).front.isDigit)

/-- A resident and every typed place constrain a handler before its
    trailing numerals. A physical immediate already has word width. -/
def Callables.inferPlaces [Monad m] (s : Callables) (c : Callable) (store : Option (HandlerKind × String))
    (args : List (Source.Formal × String)) (typeOf : String → m (Option String))
    (declared : String → Option String) (allTypes := false) : m (Except String Callable) := do
  if c.typeParams.isEmpty then return .ok c
  let mut evidence ← s.handlerEvidence c store typeOf
  let mut floats := #[]
  let mut signed := #[]
  let mut words := #[]
  for (f,n) in args do
    if let some ty := (← typeOf n) <|> declared n then
      evidence := evidence.push (f,ty)
    else if store.isSome && numeral n && (c.mode f matches .read | .value) then
      let neg := n.front == '-'
      let value := (default : Site).token (if neg then n.drop 1 else n)
      if value.isDecimal then floats := floats.push (f,"f64")
      else if neg then signed := signed.push (f,"i64")
      else words := words.push (f,"word")
    else if let some ty := immediateType? n then
      evidence := evidence.push (f,ty)
  return s.inferStorage c evidence true (floats ++ signed ++ words) allTypes

/-- Keep word immediates. Other literals need a slot at the selected width or precision. -/
def Callable.handlerNumerals [Monad m] (c : Callable) (store : Option (HandlerKind × String))
    (shapes : RecordShapes) (args : List String) (prepare : String → String → List String → m String) : m (List String) := do
  let some (kind,_) := store | return args
  unless args.any numeral do return args
  let fields := c.argumentFields kind.roles
  unless fields.length == args.length do return args
  (fields.zip args).mapM fun (field,x) => do
    let .slot f := field | return x
    unless numeral x && (c.mode f matches .read | .value) do return x
    let some ty := c.inputHint f | return x
    if ty == "word" then return x
    if shapes.fixedInteger ty then
      let value := if x.front == '-' then "-" ++ number.decimal (x.drop 1) else number.decimal x
      return ← prepare ty "int.set" [value]
    let some ps := shapes.floatPrecisions? ty | return x
    let some bits := ps.mapM (fun p => (decimalBits? p x).map fun b => toString b.toNat) | return x
    prepare ty "fp.from_bits" bits

private def requests : Std.HashSet String :=
  .ofList (Frontend.bankNames ++ handlerVerbs.map Prod.fst ++ Vive.Std.Primitives.verbs)

/-- New storage instructions use spaced operands. Their introduction
    leaves matching module and receiver calls unchanged. -/
private def spacedOnly (name : String) := name == "buffer.fill" || name == "buffer.extend_to"

/-- A reserved spelling takes priority over an ordinary call. -/
def primitiveName (name : String) :=
  (Source.StorageOp.isVerb name && !spacedOnly name) ||
    requests.contains name || (Source.LayoutQuery.fromOp? name).isSome

/-- Short and qualified instructions keep their primitive meaning when
    the set of visible procedures grows. Quoted names escape that grammar. -/
@[inline] def callOpening (text : Nat → String) :=
  let next := text 1
  if next == "(" then !primitiveName (text 0)
  else if next == "." then text 3 != "(" || !primitiveName (text 0 ++ "." ++ text 2)
  else next == "<" || next == "["

def testedOperation (t : Token) (negated : Bool) :=
  placeWord t.text && !(negated && t.text == "in")

/-- A procedure’s physical frame is selected by invoke. -/
inductive CallPrefix where
  | primitive
  | invoke
  | isolated
  | permit (items : List String)

/-- A procedure called `isolated` or `permit` is still an ordinary
    target when immediately followed by its operands. -/
def CallPrefix.parse (worker := false) : Parse CallPrefix := do
  if worker then return .invoke
  let first := (← Surface.peek).text
  if first == "permit" && (← Surface.peekAt 1).text == "[" then
    Surface.takeKeyword
    Surface.expectKeyword "["
    let items ← if (← Surface.peek).text == "]" then pure [] else (·.splitOn ",") <$> namedWord ["]"]
    Surface.expectKeyword "]"
    Surface.expectKeyword "invoke"
    return .permit items
  if first == "isolated" && placeName (← Surface.peekAt 1).text then
    Surface.takeKeyword
    Surface.expectKeyword "invoke"
    return .isolated
  return if ← Surface.acceptKeyword "invoke" then .invoke else .primitive

/-- One invocation supplies both physical frames. Parentheses immediately
    after `parallel` instead belong to a procedure with that name. -/
def parallelHead : Parse (Option Site) := do
  let t ← Surface.peek
  if t.text == "parallel" && placeWord (← Surface.peekAt 1).text then
    Surface.syntaxError t "use 'match parallel' for exit patterns or 'invoke parallel' for physical frames"
  unless t.text == "invoke" && (← Surface.peekAt 1).text == "parallel" &&
      placeWord (← Surface.peekAt 2).text do return none
  Surface.takeKeyword
  let head ← Surface.take
  Surface.requireLexical head
  return some head.toSite

/-- Core treats a missing worker list as a positional caller prefix.
    Surface always selects the list, including an empty one. -/
def workerCut (target : String) (places : List String) :=
  target :: (if places.isEmpty then ["-"] else places)

/-- A caller disposes of its private inputs in reverse evaluation order.
    If launch fails, every offered transfer stays with the caller. -/
structure WorkerRelease where
  ok : List (List String) := []
  err : List (List String) := []
  unstarted : List (List String) := []

def WorkerRelease.prepare (c : Callable) (owners : List TemporaryOwner) : WorkerRelease :=
  if owners.isEmpty then {} else
  let exit := fun (fields : List Source.Formal) =>
    let returned := TemporaryOwner.returned (Std.HashSet.ofList (fields.map (·.name)))
    (owners.filter returned).map (·.words)
  ⟨exit c.successResults,exit c.failureResults,owners.map (·.words)⟩

/-- Grouped exits may share a destination after settling different slots. -/
def WorkerRelease.routes {m : Type → Type} [Monad m] (left right : WorkerRelease)
    (labels : List String) (fresh : m String) : m (List String × List ((String × List (List String)) × String)) := do
  if left.unstarted.isEmpty && right.unstarted.isEmpty then return (labels,[])
  let slots := [right.ok ++ left.ok, right.err ++ left.ok, right.ok ++ left.err,
                right.err ++ left.err, right.unstarted ++ left.unstarted]
  let paths := labels.mapIdx fun i label => (label, slots[i]?.getD [])
  let tails ← ((paths.filter (!·.2.isEmpty)).eraseDups).mapM fun p => do pure (p,← fresh)
  return (paths.map (fun p => (tails.lookup p).getD p.1),tails)

structure CallHead where
  start : Token
  policy : CallPrefix
  target : Token

def CallHead.read (worker := false) : Parse CallHead := do
  let start ← Surface.peek
  let policy ← CallPrefix.parse worker
  let t ← Surface.peek
  let c ← get
  let name ← typeWord ["("] true
  let stop := (← get).pos
  let picked? := Id.run do
    for input in c.tokens[c.pos:stop] do
      if !input.lexical then return some input
    return none
  if policy matches .primitive then
    let quoted := t.text.front == '`' || ((c.tokenAt (c.pos+1)).text == "." && (c.tokenAt (c.pos+2)).text.front == '`')
    if spacedOnly name then
      let first ← Surface.peek
      if first.text == "(" && !first.isDelimiter then
        Surface.parseError t "S_CALL" s!"No visible procedure matches '{name}'. The Core instruction takes spaced operands."
    if quoted && (primitiveName name || spacedOnly name) then
      Surface.parseError t "S_CALL" s!"No visible procedure matches '{name}'. Remove the backticks to use the Core instruction."
  -- A fragment's private worker can share its spelling with a file procedure.
  let target := if (worker || !(policy matches .primitive)) && t.privateSpelling? t.text == some name
    then t else {t with text := name}
  let target := picked?.elim target fun input => {target.through input with lexical := false}
  return ⟨start, policy, target⟩

/-- Index physical inputs before value staging. An explicit operand
    takes precedence over an identically named member of a marker. -/
private def permitInputs (calls : Callables) (file : Option String) (entry : List Source.Field)
    (args : List String) : Except String (List (String × Nat)) := do
  let mut listed := #[]
  let mut members := #[]
  for n in args do
    if Source.hasMarker n '@' then continue
    let index := listed.size + members.size
    if Source.hasMarker n '%' then
      let some (group,_) := calls.frame? n | throw s!"unknown frame '{n}'"
      let fields := calls.groupMembers file entry group SourceSlots.operandName
      members := members ++ (fields.zipIdx index).toArray
    else listed := listed.push (n,index)
  return (listed ++ members).toList

@[inline] def CallPrefix.opcode (policy : CallPrefix) (calls : Callables) (file : Option String)
    (entry : List Source.Field) (args : List String) : Except String String := do
  match policy with
  | .permit items =>
    let names ← permitInputs calls file entry args
    return Core.Effects.callSpelling (← items.mapM (permitActual names))
  | .isolated => return "call.isolated"
  | .invoke | .primitive => return "call"

/-- A joined operand may start with a private root and still name a field
    or index. Only the complete simple name can introduce a slot. -/
def simpleDestination (dst : String) : Bool :=
  Identifier.valid dst true || (privateName dst &&
    (dst.toSubstring.drop privateStem.length).all (fun c => c.isAlphanum || c == '_'))

def referenceQuery (op : String) := op == "ref.cmp" || op == "ref.eq" || op == "ref.hash"

def octetSearch (op : String) := op == "slice.find_byte" || op == "slice.rfind_byte"

def sliceQuery (op : String) :=
  octetSearch op || op == "slice.read" || op == "slice.len" || op == "slice.equal"

/-- Number of implicit word destinations in the logical operation spelling. -/
def wordResults : String → Nat
  | "divmod" => 2
  | "set" | "shl" | "shr" | "clz" | "ctz" | "sext" | "sar" | "mulhi"
  | "bytes.load" | "bytes.read" | "span.load"
  | "view.len" | "array.len" | "bytes.len" | "span.len" | "slots.len" | "buffer.len" | "owner.len"
  | "compact.len" | "slots.capacity" | "buffer.capacity" | "bytes.equal" => 1
  | op => if referenceQuery op || sliceQuery op || (Source.LayoutQuery.fromOp? op).isSome || op.startsWith "select." ||
      (Core.IR.LaneOp.parse? op).isSome then 1 else 0

/-- A fresh destination receives the shape selected by the operation.
    The checked operation still establishes permission and loan origin. -/
inductive ResultShape where
  | range | slice | copy | item | loan | cell | buffer | payload (tag : String)
  | ticket (view : String) | slots | compact | newCell

def ResultShape.operands? (op : String) (args : List α) (text : α → String) : Option (ResultShape × List α × α) :=
  match op, args with
  | "view.open", [dst,src,_,_] => some (.range,[dst],src)
  | "slice.open", [dst,src,_,_] => some (.slice,[dst],src)
  | "dup", [dst,src] => some (.copy,[dst],src)
  | "slots.claim", [dst,src,_] => some (.ticket (text src),[dst],src)
  | "slots.finish", [dst,src] => some (.slots,[dst],src)
  | "cell.new", [dst,src] => some (.newCell,[dst],src)
  | "cell.from_buffer", [dst,src] => some (.cell,[dst],src)
  | "compact.open", [dst,src] | "compact.open", [dst,src,_] => some (.compact,[dst],src)
  | "compact.close", [dst,src] | "buffer.from_cell", [dst,src] => some (.buffer,[dst],src)
  | "compact.next", [src,dst] | "compact.next_back", [src,dst]
  | "slots.take", [src,_,dst] | "buffer.take", [src,dst] | "cell.take", [src,dst] => some (.item,[dst],src)
  | "compact.last", [dst,src]
  | "slots.borrow", [dst,src,_] | "buffer.borrow", [dst,src,_]
  | "cell.borrow", [dst,src,_] | "cell.borrow", [dst,src] => some (.loan,[dst],src)
  | "case", src :: tag :: dst :: rest => some (.payload (text tag),dst :: rest,src)
  | _, _ => none

def ResultShape.types? (shape : ResultShape) (calls : Callables) (records : RecordShapes)
    (parent : Option String) (place : String → String) : Option (List String) := do
  let spelling ← parent
  let ty ← calls.projectionType? (match shape with
    | .newCell => fun _ _ value => value
    | .copy => AliasScope.asLoan
    | _ => AliasScope.parent) spelling
  match shape with
  | .range =>
    guard (ty matches .view ..)
    return [unanchored spelling]
  | .slice => return [calls.spelling (.slice (← ty.sliceElement?))]
  | .copy => return [calls.spelling ty.referent]
  | .ticket view =>
    let .ref (.destinations elem) := ty | none
    return [calls.spelling (.destination elem) ++ "@" ++ place view]
  | .slots =>
    let .destinations elem := ty | none
    return [calls.spelling (.slots elem)]
  | .newCell => return [calls.spelling (.cell ty)]
  | .cell =>
    let .buf elem := ty | none
    return [calls.spelling (.cell elem)]
  | .compact =>
    let .buf elem := ty | none
    return [calls.spelling (.compact elem)]
  | .buffer =>
    match ty with
    | .cell elem | .compact elem => return [calls.spelling (.buf elem)]
    | _ => none
  | .item => return [← calls.residentResult? .take ty]
  | .loan => return [← calls.residentResult? .loan ty]
  | .payload tag =>
    let v ← records.variant? spelling
    let fields ← (v.fields tag).toOption
    return fields.map fun (_,t) => records.caseType v.value v.shared t

/-- Copies made at dispatch can be forgotten. Private worker inputs
    that need explicit disposal are captured with their cleanup earlier. -/
@[inline] def CallMode.workerCopy? (mode : CallMode) (calls : Callables) (shapes : RecordShapes)
    (types : Std.HashMap String String) (actual : String) (declared : Option String) : Option (String × String) := do
  guard (mode == .read || mode == .value)
  let ty ← shapes.placeType? types actual <|> immediateType? actual <|> declared
  match shapes.scalar? ty with
  | some .word => return (ty,"set")
  | some _ => return (ty,"dup")
  | none =>
    guard (mode == .value && calls.canForget shapes ty)
    return (ty,"dup")

end Vive.Surface.Frame
