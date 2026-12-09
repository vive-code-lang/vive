import Vive.Source.Word
import Vive.Source.Call
import Vive.Std.Primitives
import Vive.HostView.Resolve
import Vive.Core.ByteLayout
import Vive.Core.TypeLayout
import Vive.Core.Aliases
import Vive.Core.Check.Continuation
import Vive.Core.Check.Arguments
import Vive.Core.Check.Integer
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

def Check.compactElem (d : OperandScope) (i : Nat) : Result Ty := do
  let .compact t := (d.slot i).ty | throw "expected a compaction cursor"
  return t

def Check.refElem (d : OperandScope) (i : Nat) : Result Ty := do
  let slot := d.slot i
  let .ref elem := slot.ty | throw s!"'{slot.name}' is not a reference"
  return elem

/-- Select the existing storage operation after alias and type-argument
    resolution. Named records keep their own fields, including len and capacity. -/
def Check.storageProperty (ty : Ty) (field : String) : Option (Nat → Nat → Op) :=
  match field, ty with
  | "len", .view .. | "len", .array .. | "len", .ref (.array ..) => some .len
  | "len", .slots _ | "len", .ref (.slots _) => some .slen
  | "capacity", .slots _ | "capacity", .ref (.slots _) => some .scap
  | "capacity", .buf _ | "capacity", .ref (.buf _) => some .capacity
  | "len", .owner | "len", .ref .owner | "len", .span | "len", .bytes | "len", .mutbytes
  | "len", .slice _ | "len", .buf _ | "len", .ref (.buf _)
  | "len", .compact _ | "len", .ref (.compact _) => some .len
  | _, _ => none

/-- The stride comes from the declared view type, even before a window is opened. -/
def Check.viewStride? (rs : List Record) : Ty → Option (Result Nat)
  | .view _ elem => some ((ObjectShape.layoutOf rs elem).map (·.size))
  | .packedBytes _ fmt => some (.ok fmt.layout.bytes)
  | .bytes | .mutbytes => some (.ok 1)
  | _ => none

def Check.fieldsFor (p : Program) (d : OperandScope) (record : Nat) (names : List String) : Result (List Nat) := do
  let slot := d.slot record
  if let .array n elem := slot.ty then
    unless names.length == n do throw s!"{slot.ty.spelling} requires {n} elements"
    let fields ← names.mapM (d.typed · elem)
    unique "slot in array transfer" (record :: fields)
    return fields
  let .named name args := slot.ty | throw s!"'{slot.name}' is not a record"
  let r ← findRecord p name
  if r.isHostOwned then throw s!"opaque host type '{name}' cannot be packed or unpacked"
  unless r.canOpenAt d.decl.layoutSite do throw s!"record '{name}' is private to its module"
  unless r.cases.isEmpty do throw s!"use a named case of variant '{name}'"
  unless names.length == r.fields.length do throw s!"'{name}' has {r.fields.length} fields"
  let fields ← names.mapM (d.index)
  unique "slot in record transfer" (record :: fields)
  for (i, f) in fields.zip (r.fieldsAt args) do expectTy (d.slot i) f.ty
  return fields

def Check.resolveProduct (p : Program) (d : OperandScope) (opening : Bool) (name : String) (names : List String) :
    Result Op := do
  let id ← d.index name
  let fields ← fieldsFor p d id names
  return if opening then .unpack id fields else .pack id fields

def Check.resolveVariant (p : Program) (d : OperandScope) (opening : Bool) (name arm : String) (names : List String) :
    Result Op := do
  let target ← d.index name
  let ty := (d.slot target).ty
  let borrowed := opening && (ty matches .ref _)
  let .named n args := if borrowed then ty.referent else ty | throw s!"'{name}' must be a variant"
  let r ← findRecord p n
  unless r.canOpenFrom (some d.decl.origin) || (opening && r.openCases) do throw s!"variant '{n}' is private to its module"
  let some tag := r.cases.findIdx? (·.1 == arm) | throw s!"'{n}' has no case '{arm}'"
  let members := r.caseFields args tag
  unless names.length == members.length do throw s!"case '{arm}' expects {members.length} payloads"
  let fields ← (members.zip names).mapM fun ((f,_),s) => d.typed s (if borrowed then .ref f.ty else f.ty)
  unique "slot in variant transfer" (target :: fields)
  return if opening then .caseOf target tag fields borrowed else .inject target tag fields

/-- Share the ordinary slot namespace, refusal targets and ownership checker. -/
def Check.resolveScalar (d : OperandScope) (name dst : String) (args : List String) : Result Op := do
  if name == "fp.bits" then
    let [a] := args | throw "fp.bits expects one floating operand"
    let (i,p) ← d.float a
    return .scalar (← d.typed dst .word) (.bits p i)
  let (i,p) ← d.float dst
  let r := fun n => d.typed n (.fp p)
  let instr ← match name, args with
    | "fp.from_bits", [a] => pure (.fromBits p (← d.word a))
    | "fp.of_word", [a] => pure (.ofWord p (← d.word a))
    | "fp.convert", [a] => do
      let (j,q) ← d.float a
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

def Check.resolveStorageOp (records : List Record) (d : OperandScope) (words : List String) : Result Op := do
  if (words.headD "").startsWith "slots." then return ← resolveSparseOp records d words
  let op ← resolveBufferOp d words
  if let some (dst,properties) := Requirements.bulkUses op then
    let elem ← bufferElem d dst
    properties.forM (fun k => k.check records elem)
  return op

def Check.resolveLane (scope : OperandScope) (target : String) (op : IR.LaneOp)
    (args : List String) : Result Op := do
  let use ← op.arguments args "0" IR.LaneWidth.parse?
  return .bin (.lanes op use.width) (← scope.typed target .word) (← scope.word use.left) (← scope.word use.right)

def Check.resolveWordOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let w := d.word
  let dst := fun n => d.typed n .word
  match words with
  | ["select.nz", x, test, yes, no] =>
    return .select .eq (← dst x) (← w test) (.lit 0) (← w no) (← w yes)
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

/-- Resolve structural comparisons and hashes before ordinary word operations.
    Comparing words emits a native scalar order instruction. -/
def Check.resolveKeyOrWordOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let dst := fun n => d.typed n .word
  match words with
  | [op@"ref.cmp", out, left, right] | [op@"ref.eq", out, left, right] =>
    let l ← i left; let t ← refElem d l
    if op == "ref.cmp" then Requirements.Property.order.check p.records t else Requirements.Property.key.check p.records t
    return .relateRefs (if op == "ref.eq" then .equal else .compare) (← dst out) l (← d.typed right (.ref t))
  | ["ref.hash", a, b] =>
    let src ← i b; Requirements.Property.key.check p.records (← refElem d src)
    return .hashRef (← dst a) src
  | ["value.hash", a, b] =>
    let j ← i b; Requirements.Property.key.check p.records (d.slot j).ty
    return .hash (← dst a) j
  | ["value.eq", a, b] =>
    let j ← i a; let t := (d.slot j).ty; Requirements.Property.key.check p.records t
    return .equal j (← d.typed b t)
  | ["value.cmp", out, a, b] =>
    let j ← i a; let t := (d.slot j).ty; Requirements.Property.key.check p.records t
    let k ← d.typed b t
    if t == .word then return .bin .order (← dst out) (.reg j) (.reg k)
    return .compareKeys (← dst out) j k
  | _ => resolveWordOp p d words

def Check.openView (records : List Record) (d : OperandScope) (a b offset count : String)
    (integerBytes : Bool) : Result Op := do
  let target := (d.slot (← d.index a)).ty
  let src ← d.index b
  let parent := (d.slot src).ty
  if integerBytes && !(parent.isIntegerView && target.isByteView) then
    throw "view.int_bytes expects an unrestricted integer view and a byte window"
  unless target.isWindow do throw "expected a typed view or byte window destination"
  unless parent.isWindow do throw "view.open requires a byte or typed view source"
  if target.isExclusiveView && !parent.isExclusiveView then throw "view.open requires a mutable parent for a mutable child"
  let dst ← d.loan a target
  let opening ← ObjectShape.opening records parent target
  return .object (.view dst src (← d.word offset) (← d.word count) opening)

def Check.prefixCell (d : OperandScope) (name : String) : Result (Nat × Nat × Ty) := do
  let index ← d.index name
  let .arrayPrefix n elem := (d.slot index).ty | throw "expected an inline array prefix"
  return (index,n,elem)

def Check.resolveOrdinaryOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  let byteView := fun n => do
    let j ← i n
    unless (d.slot j).ty.isByteView do throw s!"'{n}' is not a byte view"
    pure j
  let writableBytes := fun n => do
    let j ← i n
    let slot := d.slot j
    Check.expectTy slot (.bytesOf true slot.ty.packedFormat?)
    pure j
  let buffer := bufferSlot d
  let cellBorrow := fun dst source (index : Arg) => do
    let src ← i source
    let .cell elem := (d.slot src).ty.referent | throw "cell.borrow requires an initialized cell"
    return Op.borrowCell (← d.ref dst elem) src index
  match words with
  | [op@"lend octets", view, src] | [op@"return octets", view, src] =>
    let root ← i src
    let dst ← i view
    unless (d.slot root).ty.lendsOctets (d.slot dst).ty do throw "incompatible octet loan"
    if op == "lend octets" && (d.slot root).ty.sharesOctets (d.slot dst).ty then
      return .host (.shareBytes dst root)
    return if op == "lend octets" then .lendOctets dst root else .returnOctets dst root ((d.slot dst).ty == .mutbytes)
  | "end loans" :: loans => return .endLoans (← loans.mapM i)
  | [op@"lend elements", view, src] | [op@"return elements", view, src] =>
    let root ← i src
    let dst ← i view
    let ty := (d.slot dst).ty
    if op == "lend elements" && (d.slot root).ty.sharesOctets ty then
      return .host (.shareBytes dst root)
    let some (count,elem) := (d.slot root).ty.elementLoan? ty p.records | throw "incompatible element loan"
    return .object (if op == "lend elements" then .lend dst root count elem
      else .restore root dst count elem ty.isExclusiveView)
  | ["clear", src] => return .clear (← i src)
  | ["dup", out, src] =>
    let source ← i src
    let target ← i out
    let ty := (d.slot target).ty
    let indirect := (d.slot source).ty == .ref ty
    unless indirect do expectTy (d.slot source) ty
    Requirements.Property.duplicate.check p.records ty
    return Op.readPlace target source ty ⟨indirect,[]⟩
  | ["field", out, src, path] => return .host (← HostView.field p d out src path)
  | ["len", out, src] =>
    let (s,_) ← HostView.slice d src
    return .len (← dst out) s
  | ["get", out, src, index] =>
    let (s,elem) ← HostView.slice d src
    return .host (.get (← d.typed out (.host elem.type)) s (← w index))
  | ["str-eq", a, b] => return .host (.textEq (← d.typed a (.host .text)) (← d.typed b (.host .text)))
  | ["bool-eq", a, b] => return .boolEq (← d.typed a .boolean) (← d.typed b .boolean)
  | ["bool-xor", out, a, b] =>
    return .scalar (← d.typed out .boolean) (.boolXor (← d.typed a .boolean) (← d.typed b .boolean))
  | ["bool-word", out, src] => return .scalar (← dst out) (.wordOfBool (← d.typed src .boolean))
  | ["bool-set", out, value] =>
    unless value == "true" || value == "false" do throw "expected bool literal"
    return .scalar (← d.typed out .boolean) (.boolSet (value == "true"))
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
    if (d.slot src).ty.isBorrowed then throw "borrowed values cannot be moved"
    expectTy (d.slot target) (d.slot src).ty
    return .move src target
  | ["release", name] => return .drop (← d.typed name .owner)
  | ["drop", name] =>
    let src ← i name
    if (d.slot src).ty.isBorrowed && src < d.arguments && (d.slot src).origins.isNone then
      throw "a borrowed parameter cannot be dropped"
    return .drop src
  | "inject" :: name :: arm :: names => resolveVariant p d false name arm names
  | "case" :: name :: arm :: names => resolveVariant p d true name arm names
  | "pack" :: name :: names => resolveProduct p d false name names
  | "unpack" :: name :: names => resolveProduct p d true name names
  | ["alloc", a, b] | ["owner.new", a, b] => return .alloc (← d.typed a .owner) (← w b)
  | ["grow", a, b] | ["owner.grow", a, b] => return .reserve (← d.typed a .owner) (← w b)
  | "owner.from" :: target :: values => return .fromWords (← d.typed target .owner) (← values.mapM w)
  | ["store", a, b, c] | ["owner.store", a, b, c] => return .store (← d.typed a .owner) (← w b) (← w c)
  | ["load", a, b, c] | ["owner.load", a, b, c] => return .load (← dst a) (← d.typed b .owner) (← w c)
  | ["owner.len", a, b] => return .len (← dst a) (← d.typed b .owner)
  | (op@"borrow.place") :: dstName :: srcName :: fields | (op@"read.place") :: dstName :: srcName :: fields => do
    let src ← i srcName
    let ty := (d.slot src).ty
    if op == "read.place" then
      if let [field] := fields then
        if let some read := storageProperty ty field then return read (← dst dstName) src
        if field == "tag" then
          if let some borrowed := ty.tagAccess? (findDecl? p.records Record.name) d.decl.origin then
            return .scalar (← dst dstName) (.tag src borrowed)
        if field == "stride" then
          if let some stride := viewStride? p.records ty then
            let size ← stride
            unless size < UInt64.size do throw "view stride exceeds a word"
            return .set (← dst dstName) (.lit size.toUInt64)
    let (path,t) ← FieldProjection.resolve p.records d.decl.layoutSite ty fields
    if op == "borrow.place" then return .borrow (← d.ref dstName t) src path
    Requirements.Property.duplicate.check p.records t
    return Op.readPlace (← d.typed dstName t) src t path
  | ["ref.local", a, b] =>
    let src ← i b
    return .borrow (← d.ref a (d.slot src).ty) src {}
  | ["ref.field", a, b, field] =>
    let src ← i b
    let (index, ty) ← FieldProjection.field p.records d.decl.layoutSite (← refElem d src) field
    return .borrow (← d.ref a ty) src ⟨true,[index]⟩
  | ["u8.from_word", a, b] => return .scalar (← d.typed a .octet) (.octetOfWord (← w b))
  | ["u8.to_word", a, b] => return .scalar (← dst a) (.wordOfOctet (← d.typed b .octet))
  | ["ref.u8", a, b] => return Op.readPlace (← d.typed a .octet) (← d.typed b (.ref .octet)) .octet ⟨true,[]⟩
  | ["ref.word", a, b] => return Op.readPlace (← dst a) (← d.typed b (.ref .word)) .word ⟨true,[]⟩
  | ["ref.len", a, b] => return .len (← dst a) (← d.typed b (.ref .owner))
  | ["ref.load", a, b, index] => return .load (← dst a) (← d.typed b (.ref .owner)) (← w index)
  | "bytes.window" :: name :: parent :: start :: count :: args =>
    let result ← byteView name
    let src ← byteView parent
    if (result < d.arguments && (d.slot result).origins.isNone) || result == src then
      throw "a byte window requires a local or rooted result descriptor"
    unless (d.slot result).ty.acceptsByteWindow (d.slot src).ty do throw "a shared window cannot grant mutable access"
    let series ← match args with
      | [] => pure none
      | [pitch, rows, index] => pure (some ⟨← w pitch, ← w rows, ← w index⟩)
      | _ => throw "expected bytes.window child parent first width [pitch rows index]"
    return .openWindow ⟨result,src,(← w start),(← w count),series⟩
  | ["span.open", a, b, start, count] =>
    let view ← d.typed a .span
    let src ← i b
    if view < d.arguments then throw "a borrowed parameter cannot be rebound"
    unless [.owner, .span, .ref .owner].contains (d.slot src).ty do throw "span.open requires an owner or span"
    return .openSpan view src (← w start) (← w count)
  | ["span.len", a, b] => return .len (← dst a) (← d.typed b .span)
  | ["span.load", a, b, c] => return .load (← dst a) (← d.typed b .span) (← w c)
  | ["bytes.len", a, b] => return .len (← dst a) (← byteView b)
  | ["bytes.load", a, b, c] => return .byteLoad (← dst a) (← byteView b) (← w c) .u8
  | ["bytes.read", a, b, c, layout] =>
    return .byteLoad (← dst a) (← byteView b) (← w c) (← ByteLayout.parse layout)
  | ["bytes.store", a, b, c] => return .byteStore (← writableBytes a) (← w b) (← w c) .u8
  | ["bytes.write", a, b, layout, c] =>
    return .byteStore (← writableBytes a) (← w b) (← w c) (← ByteLayout.parse layout)
  | ["slice.find_byte", a, b, needle] | ["slice.rfind_byte", a, b, needle] =>
    return .octetFind (← dst a) (← d.typed b (.slice .octet)) (← d.typed needle .octet)
      (words.head? == some "slice.rfind_byte")
  | ["slice.read", a, b, index, layout] =>
    return .octetLoad (← dst a) (← d.typed b (.slice .octet)) (← w index) (← ByteLayout.parse layout)
  | ["view.open", a, b, offset, count] => openView p.records d a b offset count false
  | ["view.int_bytes", a, b, offset, count] => openView p.records d a b offset count true
  | "view.project" :: a :: b :: index :: path =>
    let src ← i b
    let .view mutableParent outer := (d.slot src).ty | throw "expected a typed view source"
    let target := (d.slot (← i a)).ty
    let elem ← match target with
      | .view _ t => pure (some t)
      | .bytes | .mutbytes | .packedBytes .. => pure none
      | _ => throw "expected a typed view or byte window destination"
    if target.isExclusiveView && !mutableParent then throw "view.project requires a mutable parent for a mutable projection"
    let dst ← d.loan a target
    let field ← ObjectShape.selectWindow p.records outer elem path
    return .object (.project dst src (← w index) field)
  | ["view.len", a, b] =>
    let src ← i b
    unless (d.slot src).ty matches .view .. do throw "expected a typed view"
    return .len (← dst a) src
  | ["view.read", a, b, index] =>
    let src ← i b
    let .view _ elem := (d.slot src).ty | throw "expected a typed view"
    return .object (.read (← d.typed a elem) src (← w index) (← ObjectShape.ofType p.records elem))
  | ["view.write", a, index, b] =>
    let target ← i a
    let .view true elem := (d.slot target).ty | throw "view.write requires a mutable typed view"
    return .object (.write target (← w index) (← d.typed b elem) (← ObjectShape.ofType p.records elem))
  | ["cell.from_buffer", dst, src] =>
    let owner ← i src
    return .cellStorage (← d.typed dst (.cell (← bufferElem d owner))) owner true
  | ["cell.new", a, b] =>
    let item ← i b
    return .cellNew (← d.typed a (.cell (d.slot item).ty)) item
  | ["cell.take", a, b] =>
    let item ← i b
    return .cellTake (← d.typed a (.cell (d.slot item).ty)) item
  | ["cell.borrow", a, b] => cellBorrow a b (.lit 0)
  | ["cell.borrow", a, b, x] => cellBorrow a b (← w x)
  | ["array.begin", out] =>
    let (cursor,n,_) ← prefixCell d out
    return .object (.beginPrefix cursor n)
  | ["array.open", out, src] =>
    let (cursor,n,elem) ← prefixCell d out
    return .object (.openPrefix cursor (← d.typed src (.array n elem)) n)
  | ["array.close", out, src] =>
    let (cursor,n,elem) ← prefixCell d src
    return .object (.closePrefix (← d.typed out (.array n elem)) cursor n)
  | [op@"prefix.put", src, value] | [op@"prefix.take", src, value] =>
    let (cursor,n,elem) ← prefixCell d src
    let item ← d.typed value elem
    return .object (if op == "prefix.put" then .pushPrefix cursor item n else .popPrefix cursor item)
  | ["prefix.exchange", src, index, value] =>
    let (cursor,_,elem) ← prefixCell d src
    return .exchange cursor (← w index) (← d.typed value elem)
  | ["array.fill", a, b] =>
    let dst ← i a
    let .array n elem := (d.slot dst).ty | throw "expected an array"
    Requirements.Property.duplicate.check p.records elem
    return .object (.fill dst (← d.typed b elem) n)
  | ["array.len", a, b] =>
    let src ← i b
    unless (d.slot src).ty.referent matches .array .. do throw "expected an array"
    return .len (← dst a) src
  | ["array.get", a, b, index] =>
    let src ← i b
    let .array _ elem := (d.slot src).ty.referent | throw "expected an array"
    return .borrowCell (← d.ref a elem) src (← w index)
  | ["array.exchange", a, index, value] =>
    let src ← i a
    let .array _ elem := (d.slot src).ty | throw "expected an exclusive array"
    return .exchange src (← w index) (← d.typed value elem)
  | "slice.table" :: dst :: home :: rows =>
    let out ← d.typed dst (.slice .bytes)
    let storage ← d.typed home .word
    if out < d.arguments || storage < d.arguments then throw "a descriptor table needs a local destination and home"
    return .host (.table out storage (← rows.mapM (d.typed · .bytes)))
  | ["slice.open", a, b, start, count] =>
    let src ← i b
    let some elem := (d.slot src).ty.sliceElement? |
      throw "slice.open requires an array, buffer, compaction cursor, reference to one of these, or slice"
    return .openSlice (← d.loan a (.slice elem)) src (← w start) (← w count)
  | ["slice.len", a, b] =>
    let src ← i b
    unless ((d.slot src).ty matches .slice _) do throw "slice.len requires a slice"
    return .len (← dst a) src
  | ["bytes.equal", out, a, b] => return .equalViews (← dst out) (← byteView a) (← byteView b)
  | ["slice.eq_words", out, a, b] =>
    return .equalViews (← dst out) (← d.typed a (.slice .word)) (← d.typed b (.slice .word))
  | ["slice.equal", out, a, b] =>
    let left ← i a
    let ty := (d.slot left).ty
    unless ty.isIntegerSlice do throw "slice.equal requires slices of the same integer type"
    return .equalViews (← dst out) left (← d.typed b ty)
  | ["slice.get", a, b, index] =>
    let src ← i b
    let .slice elem := (d.slot src).ty | throw "slice.get requires a slice"
    if elem == .bytes then
      let out ← d.typed a .bytes
      if out < d.arguments then throw "a borrowed parameter cannot be rebound"
      return .host (.get out src (← w index))
    return .borrowCell (← d.ref a elem) src (← w index)
  | ["compact.len", out, source] =>
    let src ← i source
    match (d.slot src).ty with
    | .compact _ | .ref (.compact _) => return .len (← dst out) src
    | _ => throw "compact.len requires a compaction cursor or a reference to one"
  | ["compact.open", dst, src] =>
    let b ← buffer src
    return .compactOpen (← d.typed dst (.compact (← bufferElem d b))) b (.lit 0)
  | ["compact.open", dst, src, start] =>
    let b ← buffer src
    return .compactOpen (← d.typed dst (.compact (← bufferElem d b))) b (← w start)
  | ["compact.close", dst, src] =>
    let c ← i src
    return .compactClose (← d.typed dst (.buf (← compactElem d c))) c
  | [op@"compact.next", src, item] | [op@"compact.next_back", src, item] | [op@"compact.keep", src, item] =>
    let c ← i src
    let j ← d.typed item (← compactElem d c)
    if op == "compact.keep" then return .compactKeep c j
    return if op == "compact.next_back" then .compactNextBack c j else .compactNext c j
  | ["compact.last", dst, src] =>
    let c ← i src
    return .compactLast (← d.ref dst (← compactElem d c)) c
  | _ => resolveKeyOrWordOp p d words

def Check.resolveOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  if let name :: target :: args := words then
    if let some fn := IntFn.parse? name then return ← resolveInteger d fn target args
    if let some op := IR.LaneOp.parse? name then return ← resolveLane d target op args
    if name.startsWith "fp." then return ← resolveScalar d name target args
  if let name :: _ := words then
    if name.contains '.' && (Vive.Std.Library.resolve (name.splitOn ".").head!).isOk then
      return .protocol (← Vive.Std.Primitives.lower d.decl.imports (d.decl.slots.map (·.name)) words)
  if ["save","restore","copy","views","cleanup"].contains (words.headD "") then
    return .bank (← Frontend.bankOperation (d.decl.slots.map (·.name)) words)
  resolveOrdinaryOp p d words

/-- A layout query keeps its lexical type argument through specialization.
    Its only physical operand is a word destination. -/
def Check.resolveTypedOp (p : Program) (d : OperandScope) (words : List String)
    (types : Option (List Ty)) : Result Op := do
  if let [op,target,spelling] := words then
    if let some query := Vive.Source.LayoutQuery.fromOp? op then
      let _ ← TypeExpr.read spelling
      let some [t] := types | throw "missing layout query type"
      checkSlotType p d.decl.params t
      let size ← TypeLayout.measure p.records t query
      return .set (← d.typed target .word) (.lit size)
  resolveOp p d words

def Check.resolveLine (p : Program) (d : OperandScope) (labels : Std.HashMap String Nat) (sourceSize pc : Nat) (line : Line)
    (call : Option (Op × Continuation)) : Result Instr := do
  let label := fun s => match labels[s]? with
    | some i => .ok i
    | none => .error s!"unknown label '{s}'"
  let next : Result Nat := if pc+1 < sourceSize then pure (pc+1) else throw "control falls off the end of the procedure"
  if let some (op,edge) := call then return ← edge.resolve op label next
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
        pure (.lookup (← d.typed index .word) table)
      | none => resolveTypedOp p d words line.resolvedCall
    (← Continuation.parse suffix).resolve op label next

end Vive.Core
