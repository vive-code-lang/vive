import Vive.Values.ByteLayout
import Vive.Values.TypeGrowth
import Vive.Values.Aliases
import Vive.Values.Check.ByteMap
import Vive.Values.Check.Arguments
import Vive.Values.FieldProjection
import Vive.Values.Check.BufferOps
import Vive.Values.Check.SparseOps
import Vive.Values.Check.Parameters
import Vive.Values.Check.WordOpcodes
import Vive.Values.LiteralTable
import Vive.Values.SourceScope
import Vive.Values.Foreign
import Vive.Values.Check.SlotDeclarations

/-! Check declarations and resolve source instructions into typed Core operations. -/
namespace Vive.Values

open Check

private partial def recordDeps : Ty → List String
  | .named n args => n :: args.flatMap recordDeps
  | .buf e | .slots e | .compact e | .ref e | .slice e => recordDeps e
  | _ => []

/-- Size dependencies of one field. An inline generic record needs the size
    only of the arguments it actually stores inline. -/
private partial def inlineParams (known : List (String × List Bool)) : Ty → Option (List String)
  | .var n => some [n]
  | .named name args => do
    let needed ← known.lookup name
    return (← (needed.zip args).mapM fun (uses,arg) => if uses then inlineParams known arg else some []).flatten
  | .ref e | .slice e => inlineParams known e
  | _ => some []

private def orderRecords {α} (records : List Record)
    (classify : List (String × α) → Record → Option α) : Result (List Record) := do
  let mut sorted : List Record := []
  let mut known := []
  let mut pending := records
  for _ in [:records.length] do
    if pending.isEmpty then break
    let candidates := pending.map fun r => (r,classify known r)
    let ready := candidates.filterMap fun (r,shape) => shape.map (r,·)
    if ready.isEmpty then throw s!"cyclic record layout: {String.intercalate ", " (pending.map (·.name))}"
    sorted := sorted ++ ready.map (·.1)
    known := (ready.map fun (r,shape) => (r.name,shape)) ++ known
    pending := candidates.filterMap fun (r,shape) => if shape.isNone then some r else none
  return sorted

private partial def fieldInstances (p : Program) (caller : String) (edges : List TypeGrowth.Edge) : Ty → List TypeGrowth.Edge
  | .named name args =>
    let params := (p.records.find? (·.name == name)).map Record.params
    let edges := TypeGrowth.add edges caller name (params.getD []) args
    args.foldl (fieldInstances p caller) edges
  | .buf e | .slots e | .compact e | .ref e | .slice e => fieldInstances p caller edges e
  | _ => edges

private def checkRecords (p : Program) : Result (List Record) := do
  unique "record name" (p.records.map (·.name))
  for r in p.records do
    if reservedTypeName r.name then throw s!"reserved record name '{r.name}'"
    checkParams r.params
    if r.isHostOwned && (r.isResource || !r.fields.isEmpty || !r.params.isEmpty) then
      throw s!"opaque host type '{r.name}' cannot have fields, parameters or a resource declaration"
    if let some root := r.anchor then
      unless r.isPrivate && !r.isResource && !r.isHostOwned do throw "an anchored record must be private"
      match root with
      | .slice elem => validTy p r.params false elem
      | .bytes | .mutbytes => pure ()
      | _ => validTy p r.params false root
    unique s!"field in '{r.name}'" (r.fields.map (·.name))
    if r.anchorField.isSome then
      let [inner] := r.fields | throw "a scoped projection requires one nested position"
      unless r.readableFields.isEmpty do throw "a nested position cannot be exposed as a borrowed field"
      let some (_, field) := r.rootProjection? p.records | throw "unknown or private scoped projection"
      unless inner.ty.scopeRoot? p.records == some field.ty do
        throw "nested position must be scoped to the declared field type"
    if r.pairedFields.isSome then
      unless r.isPrivate && !r.isResource && r.anchor.isNone && r.readableFields.isEmpty do
        throw "a paired position must be private with unexposed fields"
      unless (r.pairRoots? p.records (r.params.map Ty.var)).isSome do
        throw "a paired record requires two distinct fields with single scoped roots"
    for f in r.fields do
      let role := r.pairedFields.any (fun (a,b) => f.name == a || f.name == b)
      atSource (f.location.getD s!"{r.name}.{f.name}") (validTy p r.params (r.anchorField.isSome || role) f.ty)
  -- Keep ordinary declarations in their existing dependency order. Only an
  -- ownership cycle needs separate layout and specialization checks.
  let fullOrder := orderRecords p.records fun (known : List (String × Unit)) r =>
    if r.fields.all (fun f => (recordDeps f.ty).all (fun n => (known.lookup n).isSome)) then some () else none
  if let .ok sorted := fullOrder then return sorted
  let sorted ← orderRecords p.records fun known r => do
    let fields ← r.fields.mapM fun f => inlineParams known f.ty
    return r.params.map fields.flatten.contains
  let edges := p.records.foldl (fun acc r =>
    r.fields.foldl (fun acc f => fieldInstances p r.name acc f.ty) acc) []
  TypeGrowth.check edges
  return sorted

private def checkDecl (p : Program) (d : Proc) : Result Unit := do
  checkParams d.params
  unique "type constraint" (d.keyParams ++ d.orderParams)
  for n in d.keyParams ++ d.orderParams do
    unless d.params.contains n do throw s!"unknown constrained type parameter '{n}'"
  unique "slot name" (d.slots.map (·.name))
  checkSlotDeclarations p d
  for names in [d.yes, d.no] do
    unique "argument in return signature" names
    for name in names do
      unless d.args.any (·.name == name) do throw s!"unknown return argument '{name}'"
  unique "label" (d.labels.map Prod.fst)
  for (name, pc) in d.labels do
    unless pc < d.body.size do throw s!"label '{name}' has no instruction"
  if let some symbol := d.foreignSymbol then
    Foreign.checkDeclaration d symbol
  else if d.isMethod then
    if d.params.isEmpty || d.floatFamily then throw "a method needs a nominal policy type parameter"
  else if d.body.isEmpty then throw "empty procedure"

private def compactElem (d : Proc) (i : Nat) : Result Ty := do
  let .compact t := (slotAt d i).ty | throw "expected a compaction cursor"
  return t

private def refElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .ref elem := slot.ty | throw s!"'{slot.name}' is not a reference"
  return elem

private def fieldsFor (p : Program) (d : Proc) (record : Nat) (names : List String) : Result (List Nat) := do
  let slot := slotAt d record
  let .named name args := slot.ty | throw s!"'{slot.name}' is not a record"
  let r ← findRecord p name
  if r.isHostOwned then throw s!"opaque host type '{name}' cannot be packed or unpacked"
  unless r.canOpenFrom (some d.origin) do throw s!"record '{name}' is private to its module"
  unless names.length == r.fields.length do throw s!"'{name}' has {r.fields.length} fields"
  let fields ← names.mapM (slotIndex d)
  unique "slot in record transfer" (record :: fields)
  for (i, f) in fields.zip (r.fieldsAt args) do expectTy (slotAt d i) f.ty
  return fields

/-- Share the ordinary slot namespace, refusal targets and ownership checker. -/
private def resolveScalar (d : Proc) (name dst : String) (args : List String) : Result Op := do
  if name == "fp.bits" then
    let [a] := args | throw "fp.bits expects one floating operand"
    let (i,p) ← floatSlot d a
    return .scalar (← typedSlot d dst .word) (.bits p i)
  let (i,p) ← floatSlot d dst
  let r := fun n => typedSlot d n (.fp p)
  let instr ← match name, args with
    | "fp.from_bits", [a] => pure (.fromBits p (← wordArg d a))
    | "fp.of_word", [a] => pure (.ofWord p (← wordArg d a))
    | "fp.convert", [a] => do
      let (j,q) ← floatSlot d a
      if p == q then throw "fp.convert requires two different precisions"
      pure (.convert q p j)
    | "fp.neg", [a] => pure (.neg p (← r a))
    | "fp.sqrt", [a] => pure (.sqrt p (← r a))
    | "fp.add", [a,b] => pure (.binary p .add (← r a) (← r b))
    | "fp.sub", [a,b] => pure (.binary p .sub (← r a) (← r b))
    | "fp.mul", [a,b] => pure (.binary p .mul (← r a) (← r b))
    | "fp.div", [a,b] => pure (.binary p .div (← r a) (← r b))
    | "fp.fma", [a,b,c] => pure (.fma p (← r a) (← r b) (← r c))
    | _, _ => throw s!"unknown or malformed scalar instruction '{name}'"
  return .scalar i instr

private def resolveStorageOp (d : Proc) (words : List String) : Result Op :=
  if (words.headD "").startsWith "slots." then resolveSparseOp d words else resolveBufferOp d words

private def resolveOp (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d : Proc) (words : List String) (callTypes : Option (List Ty)) : Result Op := do
  let i := slotIndex d
  let w := wordArg d
  let dst := fun n => typedSlot d n .word
  let byteView := fun n => do
    let j ← i n
    unless (slotAt d j).ty.isByteView do throw s!"'{n}' is not a byte view"
    pure j
  let buffer := bufferSlot d
  if let name :: target :: args := words then
    if name.startsWith "fp." then return ← resolveScalar d name target args
  match words with
  | ["parallel dispatch"] => return .joinStart
  | ["set", x, a] => return .set (← dst x) (← w a)
  | ["clz", x, a] => return .countZeros .high (← dst x) (← w a)
  | ["ctz", x, a] => return .countZeros .low (← dst x) (← w a)
  | ["sext", x, a, bits] => return .bin (.ashr (← WordWidth.parseBits bits)) (← dst x) (← w a) (.lit 0)
  | ["sar", x, a, count, bits] => return .bin (.ashr (← WordWidth.parseBits bits)) (← dst x) (← w a) (← w count)
  | ["divmod", q, r, a, b] =>
    if q == r then throw "divmod requires two distinct result slots"
    return .divmod (← dst q) (← dst r) (← w a) (← w b)
  | ["move", a, b] =>
    let src ← i a; let target ← i b
    if src == target then throw "a move needs distinct slots"
    if (slotAt d src).ty.isBorrowed then throw "borrowed values cannot be moved"
    expectTy (slotAt d target) (slotAt d src).ty
    return .move src target
  | ["drop", name] =>
    let src ← i name
    if (slotAt d src).ty.isBorrowed && src < d.args.length && (slotAt d src).loanFrom.isNone then
      throw "a borrowed parameter cannot be dropped"
    return .drop src
  | "pack" :: name :: names => let r ← i name; return .pack r (← fieldsFor p d r names)
  | "unpack" :: name :: names => let r ← i name; return .unpack r (← fieldsFor p d r names)
  | "call" :: spec :: names => resolveCall p scope methods d spec names callTypes
  | ["owner.new", a, b] => return .alloc (← typedSlot d a .owner) (← w b)
  | ["owner.grow", a, b] => return .reserve (← typedSlot d a .owner) (← w b)
  | "owner.from" :: target :: values => return .fromWords (← typedSlot d target .owner) (← values.mapM w)
  | ["owner.store", a, b, c] => return .store (← typedSlot d a .owner) (← w b) (← w c)
  | ["owner.load", a, b, c] => return .load (← dst a) (← typedSlot d b .owner) (← w c)
  | ["owner.len", a, b] => return .len (← dst a) (← typedSlot d b .owner)
  | ["ref.local", a, b] =>
    let src ← i b
    return .borrowLocal (← localRef d a (slotAt d src).ty) src
  | ["ref.field", a, b, field] =>
    let src ← i b
    let (index, ty) ← FieldProjection.field p.records d.origin (← refElem d src) field
    return .borrowField (← localRef d a ty) src index
  | ["u8.from_word", a, b] => return .scalar (← typedSlot d a .octet) (.octetOfWord (← w b))
  | ["u8.to_word", a, b] => return .scalar (← dst a) (.wordOfOctet (← typedSlot d b .octet))
  | ["ref.u8", a, b] => return .scalar (← typedSlot d a .octet) (.readOctet (← typedSlot d b (.ref .octet)))
  | ["ref.word", a, b] => return .readRef (← dst a) (← typedSlot d b (.ref .word))
  | ["ref.len", a, b] => return .len (← dst a) (← typedSlot d b (.ref .owner))
  | ["ref.load", a, b, index] => return .load (← dst a) (← typedSlot d b (.ref .owner)) (← w index)
  | [op@"ref.cmp", out, left, right] | [op@"ref.eq", out, left, right] =>
    let l ← i left; let t ← refElem d l
    if op == "ref.cmp" then requireOrder p d t else requireKey p d t
    return .relateRefs (if op == "ref.eq" then .equal else .compare) (← dst out) l (← typedSlot d right (.ref t))
  | ["span.open", a, b, start, count] =>
    let view ← typedSlot d a .span
    let src ← i b
    if view < d.args.length then throw "a borrowed parameter cannot be rebound"
    unless [.owner, .span, .ref .owner].contains (slotAt d src).ty do throw "span.open requires an owner or span"
    return .openSpan view src (← w start) (← w count)
  | ["span.len", a, b] => return .len (← dst a) (← typedSlot d b .span)
  | ["span.load", a, b, c] => return .load (← dst a) (← typedSlot d b .span) (← w c)
  | ["bytes.len", a, b] => return .len (← dst a) (← byteView b)
  | ["bytes.load", a, b, c] => return .byteLoad (← dst a) (← byteView b) (← w c) .u8
  | ["bytes.read", a, b, c, layout] =>
    return .byteLoad (← dst a) (← byteView b) (← w c) (← ByteLayout.parse layout)
  | ["bytes.store", a, b, c] => return .byteStore (← typedSlot d a .mutbytes) (← w b) (← w c) .u8
  | ["bytes.write", a, b, layout, c] =>
    return .byteStore (← typedSlot d a .mutbytes) (← w b) (← w c) (← ByteLayout.parse layout)
  | ["slice.open", a, b, start, count] =>
    let src ← i b
    let elem ← match (slotAt d src).ty with
      | .buf t | .ref (.buf t) | .compact t | .ref (.compact t) | .slice t => pure t
      | _ => throw "slice.open requires a buffer, compaction cursor, borrowed buffer or cursor, or slice"
    return .openSlice (← loanTarget d a (.slice elem)) src (← w start) (← w count)
  | ["slice.len", a, b] =>
    let src ← i b
    unless ((slotAt d src).ty matches .slice _) do throw "slice.len requires a slice"
    return .len (← dst a) src
  | ["slice.eq_words", out, a, b] =>
    return .equalWordSlices (← dst out) (← typedSlot d a (.slice .word)) (← typedSlot d b (.slice .word))
  | ["slice.get", a, b, index] =>
    let src ← i b
    let .slice elem := (slotAt d src).ty | throw "slice.get requires a slice"
    return .borrowCell (← localRef d a elem) src (← w index)
  | ["compact.len", out, source] =>
    let src ← i source
    match (slotAt d src).ty with
    | .compact _ | .ref (.compact _) => return .len (← dst out) src
    | _ => throw "compact.len requires a compaction cursor or a reference to one"
  | ["compact.open", dst, src] =>
    let b ← buffer src
    return .compactOpen (← typedSlot d dst (.compact (← bufferElem d b))) b (.lit 0)
  | ["compact.open", dst, src, start] =>
    let b ← buffer src
    return .compactOpen (← typedSlot d dst (.compact (← bufferElem d b))) b (← w start)
  | ["compact.close", dst, src] =>
    let c ← i src
    return .compactClose (← typedSlot d dst (.buf (← compactElem d c))) c
  | [op@"compact.next", src, item] | [op@"compact.next_back", src, item] | [op@"compact.keep", src, item] =>
    let c ← i src
    let j ← typedSlot d item (← compactElem d c)
    if op == "compact.keep" then return .compactKeep c j
    return if op == "compact.next_back" then .compactNextBack c j else .compactNext c j
  | ["compact.last", dst, src] =>
    let c ← i src
    return .compactLast (← localRef d dst (← compactElem d c)) c
  | ["ref.hash", a, b] =>
    let src ← i b; requireKey p d (← refElem d src)
    return .hashRef (← dst a) src
  | ["value.hash", a, b] =>
    let j ← i b; requireKey p d (slotAt d j).ty
    return .hash (← dst a) j
  | ["value.eq", a, b] =>
    let j ← i a; let t := (slotAt d j).ty; requireKey p d t
    return .equal j (← typedSlot d b t)
  | ["value.cmp", out, a, b] =>
    let j ← i a; let t := (slotAt d j).ty; requireKey p d t
    let k ← typedSlot d b t
    if t == .word then return .bin .order (← dst out) (.reg j) (.reg k)
    return .compareKeys (← dst out) j k
  | [fn, x, a, b, yes, no] =>
    let ["select", cmp] := fn.splitOn "." | resolveStorageOp d words
    let some op := wordCmp cmp | resolveStorageOp d words
    return .select op (← dst x) (← w a) (← w b) (← w yes) (← w no)
  | [fn, x, a, b] =>
    let some op := wordBin fn | resolveStorageOp d words
    return .bin op (← dst x) (← w a) (← w b)
  | [fn, a, b] =>
    let some op := wordCmp fn | resolveStorageOp d words
    return .cmp op (← w a) (← w b)
  | _ => resolveStorageOp d words

def Check.resolveLine (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d : Proc) (sourceSize pc : Nat) (line : Line) : Result Instr := do
  let label := fun (s : String) =>
    (d.labels.lookup s).elim (.error s!"unknown label '{s}'") (pure : Nat → Result Nat)
  let next : Result Nat := if pc+1 < sourceSize then pure (pc+1) else throw "control falls off the end of the procedure"
  match line.words with
  | ["return", "ok"] => return .ret true
  | ["return", "err"] => return .ret false
  | ["fault"] => return .fault
  | ["jump", target] => return .jump (← label target)
  | ws =>
    let (words, suffix) := ws.span (fun s => s != "->" && s != "else")
    let op ← match line.literalTable with
      | some table => do
        let ["table.lookup", index] := words | throw "expected an indexed literal lookup"
        table.check
        pure (.lookup (← typedSlot d index .word) table)
      | none => resolveOp p scope methods d words line.resolvedCall
    match suffix with
    | [] =>
      if op.mayFail then throw "a fallible operation requires a failure edge"
      let n ← next; return .step op n n
    | ["->", yes, no] =>
      unless op.mayFail do throw "an infallible operation cannot branch"
      return .step op (← label yes) (← label no)
    | ["else", no] =>
      unless op.mayFail do throw "an infallible operation cannot branch"
      return .step op (← next) (← label no)
    | _ => throw "expected '-> success failure' or 'else failure'"

def Check.checkDeclarations (p : Program) : Result (List Record) := do
  let records ← checkRecords p
  for d in p.procs do
    if let some spec := d.byteMap then atSource d.location (spec.checkMapper p)
    atSource d.location (checkDecl p d)
    for s in d.slots do
      let validate := match s.ty with
        | .span | .bytes | .mutbytes => pure ()
        | .ref t | .slice t => validTy p d.params false t
        | t => validTy p d.params true t
      atSource (s.location.getD d.location) validate
  return records

end Vive.Values
