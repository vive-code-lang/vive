import Vive.Values.ByteLayout
import Vive.Values.Aliases
import Vive.Values.Check.ByteMap
import Vive.Values.Check.Arguments
import Vive.Values.Check.Parameters
import Vive.Values.Check.WordOpcodes
import Vive.Values.LiteralTable
import Vive.Values.SourceScope
import Vive.Values.Foreign
import Vive.Values.Check.SlotDeclarations

/-! Check declarations and resolve source instructions into typed Core operations. -/
namespace Vive.Values

def Check.atSource (loc : String) (r : Result α) : Result α :=
  r.mapError fun msg => s!"{loc}: {msg}"

open Check

def Check.findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

private partial def recordDeps : Ty → List String
  | .word | .fp _ | .owner | .span | .bytes | .mutbytes | .var _ => []
  | .named n args => n :: args.flatMap recordDeps
  | .buf e | .slots e | .compact e | .ref e | .slice e => recordDeps e

/-- Reject cycles even through storage: a dynamically sized field has a fixed
    descriptor, but its element specialization and destructor must also be finite.
    Repeated concrete applications such as Box<Box<word>> need no recursive declaration. -/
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
      | .bytes => pure ()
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
  let mut sorted : List Record := []
  let mut pending := p.records
  for _ in [:p.records.length] do
    if pending.isEmpty then break
    let names := sorted.map (·.name)
    let (ready, rest) := pending.partition fun r =>
      r.fields.all fun f => (recordDeps f.ty).all names.contains
    if ready.isEmpty then throw s!"cyclic record layout: {String.intercalate ", " (pending.map (·.name))}"
    sorted := sorted ++ ready
    pending := rest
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
  else if d.body.isEmpty then throw "empty procedure"

private def bufferElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .buf elem := slot.ty | throw s!"'{slot.name}' is not a buffer"
  return elem

private def compactElem (d : Proc) (i : Nat) : Result Ty := do
  let .compact t := (slotAt d i).ty | throw "expected a compaction cursor"
  return t

private def slotsElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .slots elem := slot.ty | throw s!"'{slot.name}' is not indexed storage"
  return elem

private def refElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .ref elem := slot.ty | throw s!"'{slot.name}' is not a reference"
  return elem

private def loanTarget (d : Proc) (n : String) (ty : Ty) : Result Nat := do
  let dst ← typedSlot d n ty
  if dst < d.args.length && (slotAt d dst).loanFrom.isNone then throw "a borrowed parameter cannot be rebound"
  return dst

private def localRef (d : Proc) (n : String) (elem : Ty) := loanTarget d n (.ref elem)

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

private def resolveOp (p : Program) (scope : ProcedureScope) (d : Proc) (words : List String) (callTypes : Option (List Ty)) : Result Op := do
  let i := slotIndex d
  let w := wordArg d
  let dst := fun n => typedSlot d n .word
  let byteView := fun n => do
    let j ← i n
    unless (slotAt d j).ty.isByteView do throw s!"'{n}' is not a byte view"
    pure j
  let buffer := fun n => do let j ← i n; let _ ← bufferElem d j; pure j
  let readableBuffer := fun n => do
    let src ← i n
    match (slotAt d src).ty with
    | .buf elem | .ref (.buf elem) => pure (src, elem)
    | _ => throw s!"'{n}' is not a buffer or a reference to one"
  let indexed := fun n => do let j ← i n; let _ ← slotsElem d j; pure j
  let readableSlots := fun n => do
    let src ← i n
    match (slotAt d src).ty with
    | .slots elem | .ref (.slots elem) => pure (src, elem)
    | _ => throw s!"'{n}' is not indexed storage or a reference to it"
  let malformed : Result Op := throw s!"unknown or malformed instruction '{String.intercalate " " words}'"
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
  | "call" :: spec :: names => resolveCall p scope d spec names callTypes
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
    let .named name args ← refElem d src | throw "ref.field requires a reference to a record"
    let record ← findRecord p name
    if record.isHostOwned then throw s!"opaque host type '{name}' has no projected fields"
    unless record.canReadFieldFrom (some d.origin) field do
      throw s!"record '{name}' is private to its module"
    let fields := record.fieldsAt args
    let some index := fields.findIdx? (·.name == field) | throw s!"'{name}' has no field '{field}'"
    return .borrowField (← localRef d a fields[index]!.ty) src index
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
  | ["buffer.init", a, b] => return .init (← buffer a) (← w b)
  | ["buffer.reserve", a, b] => return .reserve (← buffer a) (← w b)
  | ["buffer.shrink_to", a, b] => return .shrinkTo (← buffer a) (← w b)
  | ["buffer.len", a, b] => return .len (← dst a) (← readableBuffer b).1
  | ["buffer.capacity", a, b] => return .capacity (← dst a) (← readableBuffer b).1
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
  | ["slice.get", a, b, index] =>
    let src ← i b
    let .slice elem := (slotAt d src).ty | throw "slice.get requires a slice"
    return .borrowCell (← localRef d a elem) src (← w index)
  | ["buffer.borrow", a, b, index] =>
    let (src, elem) ← readableBuffer b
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
  | ["buffer.put", a, b] => let j ← i a; return .put j (← typedSlot d b (← bufferElem d j))
  | ["buffer.take", a, b] => let j ← i a; return .take j (← typedSlot d b (← bufferElem d j))
  | ["buffer.exchange", a, index, value] =>
    let j ← buffer a
    return .exchange j (← w index) (← typedSlot d value (← bufferElem d j))
  | ["buffer.swap", a, left, right] => return .swap (← buffer a) (← w left) (← w right)
  | ["buffer.copy_within", a, first, stop, dest] =>
    let j ← i a
    let elem ← bufferElem d j
    unless elem.isScalar do throw s!"'{a}' needs a buffer of scalar elements"
    return .copyWithin j (← w first) (← w stop) (← w dest)
  | ["buffer.extend_from_slice", a, b] =>
    let buf ← i a
    let elem ← bufferElem d buf
    unless elem.isScalar do throw s!"'{a}' needs a buffer of scalar elements"
    let src ← i b
    unless (slotAt d src).ty == .slice elem do throw "buffer.extend_from_slice requires a slice of the same scalar type"
    return .appendSlice buf src
  | ["buffer.release_empty", a] => return .releaseEmpty (← buffer a)
  | ["slots.init", a, b] => return .sinit (← indexed a) (← w b)
  | ["slots.reserve", a, b] => return .reserve (← indexed a) (← w b)
  | ["slots.len", a, b] => return .slen (← dst a) (← readableSlots b).1
  | ["slots.mask", a, b, start] => return .smask (← dst a) (← readableSlots b).1 (← w start)
  | ["slots.find", a, b, start, limit] => return .sfind (← dst a) (← readableSlots b).1 (← w start) (← w limit)
  | ["slots.capacity", a, b] => return .scap (← dst a) (← readableSlots b).1
  | ["slots.has", a, b] => return .shas (← readableSlots a).1 (← w b)
  | ["slots.borrow", a, b, index] =>
    let (src, elem) ← readableSlots b
    return .borrowCell (← localRef d a elem) src (← w index)
  | ["slots.put", a, b, c] => let j ← i a; return .sput j (← w b) (← typedSlot d c (← slotsElem d j))
  | ["slots.take", a, b, c] => let j ← i a; return .stake j (← w b) (← typedSlot d c (← slotsElem d j))
  | ["slots.release_empty", a] => return .releaseEmpty (← indexed a)
  | ["slots.move_within", table, first, stop, dest] =>
    return .smoveWithin (← indexed table) (← w first) (← w stop) (← w dest)
  | ["slots.move", source, srcIndex, target, dstIndex] =>
    let src ← indexed source; let dst ← indexed target
    expectTy (slotAt d dst) (slotAt d src).ty
    return .smove src (← w srcIndex) dst (← w dstIndex)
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
    let ["select", cmp] := fn.splitOn "." | malformed
    let some op := wordCmp cmp | malformed
    return .select op (← dst x) (← w a) (← w b) (← w yes) (← w no)
  | [fn, x, a, b] =>
    let some op := wordBin fn | malformed
    return .bin op (← dst x) (← w a) (← w b)
  | [fn, a, b] =>
    let some op := wordCmp fn | malformed
    return .cmp op (← w a) (← w b)
  | _ => malformed

def Check.resolveLine (p : Program) (scope : ProcedureScope) (d : Proc) (sourceSize pc : Nat) (line : Line) : Result Instr := do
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
      | none => resolveOp p scope d words line.resolvedCall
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
