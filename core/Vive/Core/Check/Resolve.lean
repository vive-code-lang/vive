import Vive.Std.Primitives
import Vive.HostView.Resolve
import Vive.Core.ByteLayout
import Vive.Core.Aliases
import Vive.Core.Check.Arguments
import Vive.Core.Check.Declarations
import Vive.Core.FieldProjection
import Vive.Core.Check.BufferOps
import Vive.Core.Check.SparseOps
import Vive.Core.Check.Parameters
import Vive.Core.Check.WordOpcodes
import Vive.Core.LiteralTable
import Vive.Core.SourceScope

/-! Resolve source instructions into typed Core operations. -/
namespace Vive.Core

open Check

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
  unless r.cases.isEmpty do throw s!"use a named case of variant '{name}'"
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

private def resolveStorageOp (records : List Record) (d : Proc) (words : List String) : Result Op := do
  if (words.headD "").startsWith "slots." then return ← resolveSparseOp d words
  let op ← resolveBufferOp d words
  if let some (dst,properties) := Requirements.bulkUses op then
    let elem ← bufferElem d dst
    properties.forM (fun k => k.check records elem)
  return op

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
  if let name :: _ := words then
    if name.contains '.' && (Vive.Std.Library.resolve (name.splitOn ".").head!).isOk then
      return .protocol (← Vive.Std.Primitives.lower d.imports (d.slots.map (·.name)) words)
  if ["save","restore","copy","views","cleanup"].contains (words.headD "") then
    return .bank (← Frontend.bankOperation (d.slots.map (·.name)) words)
  match words with
  | "end loans" :: loans => return .endLoans (← loans.mapM i)
  | ["clear", src] => return .clear (← i src)
  | ["dup", out, src] =>
    let source ← i src
    let target ← i out
    let ty := (slotAt d target).ty
    let indirect := (slotAt d source).ty == .ref ty
    unless indirect do expectTy (slotAt d source) ty
    Requirements.Property.duplicate.check p.records ty
    return Op.readPlace target source ty ⟨indirect,[]⟩
  | ["field", out, src, path] => return .host (← HostView.field p d out src path)
  | ["len", out, src] =>
    let (s,_) ← HostView.slice d src
    return .len (← dst out) s
  | ["get", out, src, index] =>
    let (s,elem) ← HostView.slice d src
    return .host (.get (← typedSlot d out (.host elem.type)) s (← w index))
  | ["str-eq", a, b] => return .host (.textEq (← typedSlot d a (.host .text)) (← typedSlot d b (.host .text)))
  | ["bool-eq", a, b] => return .boolEq (← typedSlot d a .boolean) (← typedSlot d b .boolean)
  | ["bool-xor", out, a, b] =>
    return .scalar (← typedSlot d out .boolean) (.boolXor (← typedSlot d a .boolean) (← typedSlot d b .boolean))
  | ["bool-word", out, src] => return .scalar (← dst out) (.wordOfBool (← typedSlot d src .boolean))
  | ["bool-set", out, value] =>
    unless value == "true" || value == "false" do throw "expected bool literal"
    return .scalar (← typedSlot d out .boolean) (.boolSet (value == "true"))
  | ["parallel dispatch"] => return .joinStart
  | ["set", x, a] => return .set (← dst x) (← w a)
  | ["clz", x, a] => return .countZeros .high (← dst x) (← w a)
  | ["ctz", x, a] => return .countZeros .low (← dst x) (← w a)
  | ["sext", x, a, bits] => return .bin (.ashr (← IR.WordWidth.parseBits bits)) (← dst x) (← w a) (.lit 0)
  | ["sar", x, a, count, bits] => return .bin (.ashr (← IR.WordWidth.parseBits bits)) (← dst x) (← w a) (← w count)
  | ["divmod", q, r, a, b] =>
    if q == r then throw "divmod requires two distinct result slots"
    return .divmod (← dst q) (← dst r) (← w a) (← w b)
  | ["move", a, b] =>
    let src ← i a; let target ← i b
    if src == target then throw "a move needs distinct slots"
    if (slotAt d src).ty.isBorrowed then throw "borrowed values cannot be moved"
    expectTy (slotAt d target) (slotAt d src).ty
    return .move src target
  | ["release", name] => return .drop (← typedSlot d name .owner)
  | ["drop", name] =>
    let src ← i name
    if (slotAt d src).ty.isBorrowed && src < d.args.length && (slotAt d src).loanFrom.isNone then
      throw "a borrowed parameter cannot be dropped"
    return .drop src
  | (op@"inject") :: name :: arm :: names | (op@"case") :: name :: arm :: names => do
    let target ← i name
    let ty := (slotAt d target).ty
    let borrowed := op == "case" && (ty matches .ref _)
    let .named n args := if borrowed then ty.referent else ty | throw s!"'{name}' must be a variant"
    let r ← findRecord p n
    unless r.canOpenFrom (some d.origin) || (op == "case" && r.openCases) do throw s!"variant '{n}' is private to its module"
    let some tag := r.cases.findIdx? (·.1 == arm) | throw s!"'{n}' has no case '{arm}'"
    let members := r.caseFields args tag
    unless names.length == members.length do throw s!"case '{arm}' expects {members.length} payloads"
    let fields ← (members.zip names).mapM fun ((f,_),s) => typedSlot d s (if borrowed then .ref f.ty else f.ty)
    unique "slot in variant transfer" (target :: fields)
    return if op == "inject" then .inject target tag fields else .caseOf target tag fields borrowed
  | "pack" :: name :: names => let r ← i name; return .pack r (← fieldsFor p d r names)
  | "unpack" :: name :: names => let r ← i name; return .unpack r (← fieldsFor p d r names)
  | "call" :: spec :: names => resolveCall p scope methods d spec names callTypes
  | ["alloc", a, b] | ["owner.new", a, b] => return .alloc (← typedSlot d a .owner) (← w b)
  | ["grow", a, b] | ["owner.grow", a, b] => return .reserve (← typedSlot d a .owner) (← w b)
  | "owner.from" :: target :: values => return .fromWords (← typedSlot d target .owner) (← values.mapM w)
  | ["store", a, b, c] | ["owner.store", a, b, c] => return .store (← typedSlot d a .owner) (← w b) (← w c)
  | ["load", a, b, c] | ["owner.load", a, b, c] => return .load (← dst a) (← typedSlot d b .owner) (← w c)
  | ["owner.len", a, b] => return .len (← dst a) (← typedSlot d b .owner)
  | (op@"borrow place") :: dstName :: srcName :: fields | (op@"read place") :: dstName :: srcName :: fields => do
    let src ← i srcName
    let (path,t) ← FieldProjection.resolve p.records d.origin (slotAt d src).ty fields
    if op == "borrow place" then return .borrow (← localRef d dstName t) src path
    Requirements.Property.duplicate.check p.records t
    return Op.readPlace (← typedSlot d dstName t) src t path
  | ["ref.local", a, b] =>
    let src ← i b
    return .borrow (← localRef d a (slotAt d src).ty) src {}
  | ["ref.field", a, b, field] =>
    let src ← i b
    let (index, ty) ← FieldProjection.field p.records d.origin (← refElem d src) field
    return .borrow (← localRef d a ty) src ⟨true,[index]⟩
  | ["u8.from_word", a, b] => return .scalar (← typedSlot d a .octet) (.octetOfWord (← w b))
  | ["u8.to_word", a, b] => return .scalar (← dst a) (.wordOfOctet (← typedSlot d b .octet))
  | ["ref.u8", a, b] => return Op.readPlace (← typedSlot d a .octet) (← typedSlot d b (.ref .octet)) .octet ⟨true,[]⟩
  | ["ref.word", a, b] => return Op.readPlace (← dst a) (← typedSlot d b (.ref .word)) .word ⟨true,[]⟩
  | ["ref.len", a, b] => return .len (← dst a) (← typedSlot d b (.ref .owner))
  | ["ref.load", a, b, index] => return .load (← dst a) (← typedSlot d b (.ref .owner)) (← w index)
  | [op@"ref.cmp", out, left, right] | [op@"ref.eq", out, left, right] =>
    let l ← i left; let t ← refElem d l
    if op == "ref.cmp" then Requirements.Property.order.check p.records t else Requirements.Property.key.check p.records t
    return .relateRefs (if op == "ref.eq" then .equal else .compare) (← dst out) l (← typedSlot d right (.ref t))
  | ["bytes.window", name, parent, start, count] =>
    let result ← byteView name
    let src ← byteView parent
    if (result < d.args.length && (slotAt d result).loanFrom.isNone) || result == src then
      throw "a byte window requires a local or rooted result descriptor"
    unless (slotAt d result).ty.acceptsCallArg (slotAt d src).ty do throw "a shared window cannot grant mutable access"
    return .openWindow result src (← w start) (← w count)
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
  | ["slice.find_byte", a, b, needle] | ["slice.rfind_byte", a, b, needle] =>
    return .octetFind (← dst a) (← typedSlot d b (.slice .octet)) (← typedSlot d needle .octet)
      (words.head? == some "slice.rfind_byte")
  | ["slice.read", a, b, index, layout] =>
    return .octetLoad (← dst a) (← typedSlot d b (.slice .octet)) (← w index) (← ByteLayout.parse layout)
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
    let src ← i b; Requirements.Property.key.check p.records (← refElem d src)
    return .hashRef (← dst a) src
  | ["value.hash", a, b] =>
    let j ← i b; Requirements.Property.key.check p.records (slotAt d j).ty
    return .hash (← dst a) j
  | ["value.eq", a, b] =>
    let j ← i a; let t := (slotAt d j).ty; Requirements.Property.key.check p.records t
    return .equal j (← typedSlot d b t)
  | ["value.cmp", out, a, b] =>
    let j ← i a; let t := (slotAt d j).ty; Requirements.Property.key.check p.records t
    let k ← typedSlot d b t
    if t == .word then return .bin .order (← dst out) (.reg j) (.reg k)
    return .compareKeys (← dst out) j k
  | [fn, x, a, b, yes, no] =>
    let ["select", cmp] := fn.splitOn "." | resolveStorageOp p.records d words
    let some op := wordCmp cmp | resolveStorageOp p.records d words
    return .select op (← dst x) (← w a) (← w b) (← w yes) (← w no)
  | [fn, x, a, b] =>
    let some op := wordBin fn | resolveStorageOp p.records d words
    return .bin op (← dst x) (← w a) (← w b)
  | [fn, a, b] =>
    let some op := wordCmp fn | resolveStorageOp p.records d words
    return .cmp op (← w a) (← w b)
  | _ => resolveStorageOp p.records d words

def Check.resolveLine (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d : Proc) (sourceSize pc : Nat) (line : Line) : Result Instr := do
  let label := fun (s : String) =>
    (d.labels.lookup s).elim (.error s!"unknown label '{s}'") (pure : Nat → Result Nat)
  let next : Result Nat := if pc+1 < sourceSize then pure (pc+1) else throw "control falls off the end of the procedure"
  match line.words with
  | ["return", "ok"] => return .ret true
  | ["return", "err"] => return .ret false
  | ["fault"] => return .fault
  | ["branch", yes, no] => return .step .choice (← label yes) (← label no)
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
    | ["->", target] =>
      if let .call .. := op then return .step op (← label target) (← label target)
      throw "expected two continuations"
    | ["->", yes, no] =>
      return .step op (← label yes) (← label no)
    | ["else", no] =>
      if no == refusalLabel && !op.mayFail then throw "infallible operation cannot branch with '?'"
      return .step op (← next) (← label no)
    | _ => throw "expected '-> success failure' or 'else failure'"

end Vive.Core
