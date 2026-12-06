-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CodeNames
import Vive.Compiler.Correspondence.Framed.Selections
import Vive.Surface.Frame.PackedLayout

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

def address (e : Expr) : Read (String × List String) := do
  let some parts := components e | throw "expected an addressable place"
  let root :: fields := (← name (".".intercalate parts)).splitOn "." | throw "missing address"
  return (root, fields)

private def declaredType? (e : Expr) : Read (Option Core.Ty) := do
  let some path := components e | return none
  let ty ← nameType (".".intercalate path)
  return ty.bind (← read).calls.storageType?

def cellFormat? (e : Expr) : Read (Option Core.PackedFormat) :=
  return (← declaredType? e).bind Core.Ty.packedFormat?

private def windowSource : Expr → Expr
  | .window parent .. => parent
  | e => e

private def rawPacket? (parent : Expr) : Read (Option Expr) := do
  if let some ty ← declaredType? (windowSource parent) then
    return if ty matches .bytes | .mutbytes then some parent else none
  if let .field root {text := "bytes", ..} := windowSource parent then
    if (← cellFormat? (windowSource root)).isSome then
      return some (if parent matches .window .. then parent else root)
  return none

private def packetMember? (e : Expr) : Read (Option (Expr × Core.PackedField)) := do
  let .field base tag := e | return none
  let calls := (← read).calls
  if !calls.packetKeys.contains tag.text then return none
  if let some fmt ← cellFormat? (windowSource base) then
    return (calls.packetField? fmt tag.text).map (base,·)
  let .field parent label := base | return none
  let some fmt := calls.namedPacket? label.text | return none
  let some root ← rawPacket? parent | return none
  return (calls.packetField? fmt tag.text).map (root,·)

def packetCells (e : Expr) : Read Expr := do
  if let some (base,field) ← packetMember? e then
    if field.offset.isNone then return .field base (e.site.token field.format.spelling)
  return e

def fixedLocation? (e : Expr) : Read (Option Expr) := do
  let some (base,field) ← packetMember? e | return none
  let some offset := field.offset | return none
  let fmt := Expr.field base (e.site.token field.format.spelling)
  return some (.index fmt e.site (.literalAt e.site offset))

/-- A projected byte view borrows the entire extent, including any tail. -/
def projectedBytes? (base : Core.Ty) (name : String) : Option Core.Ty := do
  if name == "bytes" then return ← base.packedFormat?.map fun _ => .bytes
  let fmt ← Core.PackedFormat.scalar? name
  guard (base.isByteView && base.packedFormat?.isNone)
  return .packedBytes false fmt

def byteProjection? (e : Expr) : Read (Option (Expr × Core.Ty)) := do
  let .field base tag := e | return none
  if tag.text == "bytes" then
    return (← cellFormat? (windowSource base)).map fun _ => (base, .bytes)
  if let some (owner,field) ← packetMember? e then
    return if field.offset.isNone then some (owner,.packedBytes false field.format) else none
  let calls := (← read).calls
  if let some fmt := calls.namedPacket? tag.text then
    return (← rawPacket? base).map (·,.packedBytes false fmt)
  let some fmt := Core.PackedFormat.scalar? tag.text | return none
  match ← declaredType? (windowSource base) with
  | some .bytes | some .mutbytes => return some (base, .packedBytes false fmt)
  | _ => return none

/-- A declared layout indexes whole cells. An explicit selector or raw
    byte projection takes a byte offset. -/
def byteAccess (e : Expr) : Read (Expr × Nat) := do
  if let some (src,field) ← packetMember? e then
    if field.offset.isNone then
      return (.field src (e.site.token field.format.spelling),field.format.layout.bytes)
  let layout ← match e with
    | .window parent .. => do
      if let some (_,ty) ← byteProjection? parent then pure ty.packedFormat?
      else cellFormat? parent
    | _ => cellFormat? e
  if let some fmt := layout then
    return (.field e (e.site.token (if fmt.isPacket then "u8" else fmt.spelling)), fmt.layout.bytes)
  if let some (base, .bytes) ← byteProjection? e then
    return (.field base (base.site.token "u8"), 1)
  return (e, 1)

def borrowType (e : Expr) : Read String := do
  if let some p ← selected? e then return "ref<" ++ p.ty ++ ">"
  let (root, fields) ← address e
  let some ty ← typeOf (".".intercalate (root :: fields)) | throw "missing referent type"
  let base := (ty.splitOn "@").head!
  if fields.isEmpty && (← read).calls.reborrows base then return base
  return "ref<" ++ base ++ ">"

def Context.numericConstructor? (ctx : Context) (name : String) :=
  Id.run (ctx.source.environment.shapes.numericConstructor? (pure ∘ ctx.calls.contains) name)

def fixed (ty : String) : Read Bool :=
  return (← read).source.environment.shapes.fixedInteger ty

def floatName? (ty : String) : Read (Option String) := do
  let source := (← read).source
  if source.body.logical.bind (·.floatParam) == some ty then return some ty
  return source.environment.shapes.floatName? ty

def floating (ty : String) : Read Bool :=
  return (← floatName? ty).isSome

def encodingType? (ty : String) : Read (Option Core.Ty) := do
  let source := (← read).source
  return source.environment.shapes.bitType? ty (source.body.logical.bind (·.floatParam))

def bitsConstructor? (target : String) : Read (Option (String × Core.Ty)) := do
  let c ← read
  let some (key,ty,kind) := c.source.environment.shapes.bitConstructor? c.calls target | return none
  if c.calls.contains (resolveTarget c target) || (← nameType key).isSome then return none
  return some (ty,kind)

def constructorType? (key : String) (expected : Option String) : Read (Option (String × Option String)) := do
  let c ← read
  return Surface.Frame.constructorType? c.source.environment.shapes c.calls.nominals key expected

def hostPath? (e : Expr) : Read (Option Surface.Host.Path) := do
  let shapes := (← read).source.environment.shapes
  let s ← get
  let lookup := fun n => s.types[s.scope.names.place n]?.bind shapes.hostType?
  let member := fun record field =>
    match (shapes.hostField? record field).bind shapes.hostType? with
    | some ty => .ok ty
    | none => .error s!"unknown host field {record}.{field}"
  liftM (Surface.Host.resolveWith member lookup e)

def hostStorage? (e : Expr) : Read (Option String) :=
  return (← hostPath? e).bind (Surface.Host.storage ·.type)

def staticFloat (ctx : Context) (name : String) : Bool :=
  name == "static" && resolveTarget ctx name == name && reflectionAvailable ctx name

def decimals (ctx : Context) : Expr → Bool
  | .name t => t.isDecimal
  | .call t _ => staticFloat ctx t.text
  | .unary _ x => decimals ctx x
  | .binary _ x y =>
    if decimals ctx x then (Surface.Frame.decimalAtom? y).isSome || decimals ctx y
    else (Surface.Frame.decimalAtom? x).isSome && decimals ctx y
  | _ => false

def binaryType (op : Surface.Token) (a b : Expr) (lhs rhs : Read String) : Read String := do
  if (Surface.comparison? op.text).isSome then return "word"
  return (← read).source.environment.shapes.binaryType op.text a b (← lhs) (← rhs)

def typeFor : Expr → Read String
  | .propagate _ e => typeFor e
  | e@(.window x ..) | e@(.unary { text := "edit", .. } (.window x ..)) => do
    if let .field base {text := "bits", ..} := x then
      if (e matches .window ..) && (← encodingType? (← typeFor base)).isSome then return "word"
    let some (_,ty) := (← read).calls.window? (← typeFor x) (e matches .unary ..)
      | throw "expected a contiguous sequence"
    return ty
  | .unary op arg => do
    if op.text == "edit" then
      if let some (_,ty) ← byteProjection? arg then return (Core.Ty.bytesOf true ty.packedFormat?).spelling
    if op.text == "&" then return ← borrowType arg
    if op.text == "move" then
      let (root, fields) ← address arg
      return (← typeOf (".".intercalate (root :: fields))).getD "word"
    if op.text == "-" then return ← typeFor arg
    return "word"
  | .name n => do
    if n.isDecimal then return "f64"
    return (← nameType n.text).getD "word"
  | e@(.field base f) => do
    if let some (_,raw) ← packetMember? e then
      if raw.offset.isSome then return (Surface.Frame.PackedLayout.ofFormat raw.format).valueType
    if let some (_, ty) ← byteProjection? e then return ty.spelling
    if (f.text == "len" || f.text == "stride") && (components base).isNone then
      if ((← read).calls.storageType? (← typeFor base)).any Core.Ty.isByteView then return "word"
    if (Surface.EncodingPart.ofName? f.text).isSome && (← encodingType? (← typeFor base)).isSome then return "word"
    if let some ty ← hostStorage? e then return ty
    if let some p ← selected? e then return p.ty
    if Surface.Frame.descriptorField f.text && (← selected? base).isSome then return "word"
    let (root, fields) ← address e
    return (← typeOf (".".intercalate (root :: fields))).getD "word"
  | e@(.index base ..) => do
    if let some ty ← hostStorage? e then return ty
    match ← tableKind? base with
    | some (.bytes _) => return "bytes"
    | some (.floating p) => return p.spelling
    | _ => pure ()
    if let some path ← selected? e then return path.ty
    return ((Surface.Frame.PackedLayout.access? (← byteAccess base).1).map (·.valueType)).getD "word"
  | .binary op a b => binaryType op a b (typeFor a) (typeFor b)
  | .call t args => do
    if staticFloat (← read) t.text then return "f64"
    let target := resolveTarget (← read) t.text
    if intrinsicName (← read) target then return "bytes"
    if let some (ty,_) ← bitsConstructor? t.text then return ty
    if Surface.Frame.ambientExtremum (← get).scope.ambient target && !(← read).calls.contains target then
      if let ⟨[a,b]⟩ := args then
        if let some ty := (← read).source.environment.shapes.floatPair? (← typeFor a) (← typeFor b) then return ty
    if let some ty := (← read).numericConstructor? target then return ty
    if let .ok (some call) := (← read).calls.lookup target then
      if let [out] := call.successResults then
        if let some ty := out.type then
          if ty == "f32" || ty == "f64" then return ty
    return ((← constructorType? t.text none).map Prod.fst).getD "word"
  | _ => pure "word"

def put (site : Site) (target : Option String) (value : String) : Read String := do
  let some dst := target | return value
  let ty := (← typeOf dst).getD "word"
  let from_ := (← typeOf value).getD "word"
  let op := if ← fixed ty then "int.set"
    else if ty != "bool" && from_ == "bool" then "bool-word"
    else if from_ != "word" then "dup" else "set"
  effect site op [dst, value]
  return dst

def boolWord (site : Site) (src : String) : Read String := do
  if (← typeOf src) != some "bool" then return src
  let dst ← temporary
  effect site "bool-word" [dst, src]
  return dst

def borrow (site : Site) (e : Expr) (target : Option String) : Read String := do
  let (root, fields) ← address e
  let dst ← match target with | some n => pure n | none => temporary (← borrowType e)
  let through := (← typeOf root).any (← read).calls.reborrows
  effect site (if fields.isEmpty && !through then "ref.local" else "borrow.place") ([dst, root] ++ fields)
  return dst

def move (site : Site) (e : Expr) (target : Option String) : Read String := do
  let (root, fields) ← address e
  let ty := (← typeOf root).getD "word"
  match fields with
  | [] =>
    let dst ← result target ty
    effect site "move" [root, dst]
    return dst
  | [field] =>
    let [(sole, fieldTy)] ← liftM ((← read).source.environment.shapes.fields ty)
      | throw "moving one field requires a sole field"
    unless field == sole do throw "unknown field"
    let dst ← result target fieldTy
    effect site "unpack" [root, dst]
    return dst
  | _ => throw "nested field move"

private def byteLength (site : Site) (base : Expr) : Read (String × String) := do
  let (root, fields) ← address base
  let src := ".".intercalate (root :: fields)
  let size ← temporary
  effect site "bytes.len" [size,src]
  return (src,size)

def wholeBytes (site : Site) (src : Expr) (ty : Core.Ty) (target : Option String) : Read String := do
  let dst ← result target ty.spelling
  let (owner, size) ← byteLength site src
  let mut root := owner
  if let some raw := (← read).calls.rawBridge? (← nameType owner) ty then
    root ← temporary raw.spelling
    effect site "bytes.window" [root,owner,"0",size] .propagate
  effect site "bytes.window" [dst,root,"0",size] .propagate
  return dst

def carrier (root : String) : Read String := do
  match (← typeOf root) with
  | some "span" => return "span"
  | some "owner" => return "owner"
  | some "ref<owner>" => return "ref"
  | some "bytes" | some "mutbytes" => return "bytes"
  | _ => throw s!"unsupported carrier at '{root}'"

/-- A zero selector chooses little-endian byte order. Each arm issues
    one read or write, using operands captured before the split. -/
def packed (site : Site) (receiver selector : String)
    (access : String → String → Read Unit) : Read Unit := do
  let [base, width] := receiver.splitOn "." | throw "expected a view and packed width"
  let root ← name base
  let some fmt := Surface.Frame.PackedLayout.parse? width true | throw "unknown packed layout"
  let le := fmt.raw ++ "le"
  let be := fmt.raw ++ "be"
  if let some n := selector.toNat? then
    return ← access root (if n == 0 then le else be)
  let big ← label
  let end_ ← label
  effect site "eq" [selector, "0"] (.otherwise big)
  access root le
  goto site end_
  mark site big
  access root be
  mark site end_

def fromRawBits (site : Site) (ty : String) (kind : Core.Ty)
    (bits : String) (dst : Option String) : Read String := do
  let direct := (← dst.mapM typeOf).join == some ty
  let out ← result (if direct then dst else none) ty
  match kind with
  | .fp .binary32 => effect site "fp.from_bits" [out,bits] .propagate
  | .fp .binary64 => effect site "fp.from_bits" [out,bits]
  | .word => effect site "set" [out,bits]
  | _ => effect site "int.bits" [out,bits]
  if direct then return out
  return ← put site dst out

def packedRead (site : Site) (precision : Option IEEE.Precision) (dst : Option String)
    (load : String → Read Unit) : Read String := do
  let bits ← if precision.isSome then temporary else result dst
  load bits
  let some p := precision | return bits
  fromRawBits site p.spelling (.fp p) bits dst

/-- An implicit byte offset is exact in every arithmetic scope.
    The following access checks that the whole cell fits. -/
def byteOffset (s : Site) (index : String) (width : Nat) : Read String := do
  if width == 1 then return index
  if let some n := index.toNat? then
    if n * width < UInt64.size then return toString (n * width)
  let offset ← temporary
  let high ← temporary
  effect s "mulhi" [high,index,toString width]
  effect s "eq" [high,"0"] .propagate
  arithmetic (s.token "*%") index (toString width) (some offset)

def load (site : Site) (base : Expr) (index : Read String) (target : Option String) : Read String := do
  let (base, width) ← byteAccess base
  let (root, fields) ← address base
  if let some kind ← tableKind? base then
    if let .bytes pool := kind then
      return ← indexedBytes site (← liftM pool.get) (← index) target
    let bits ← if kind matches .floating _ then temporary else result target
    let i ← index
    let args := if i == bits then [root, i] else [root, i, "=>", bits]
    effect site "call" args .propagate
    if let .floating p := kind then
      let value ← temporary p.spelling
      effect site "fp.from_bits" [value,bits] (if p == .binary32 then .propagate else .next)
      return ← put site target value
    return bits
  let fmt := Surface.Frame.PackedLayout.access? base
  packedRead site (fmt.bind (·.precision)) target fun dst => do
    let i ← byteOffset site (← index) width
    match fields with
    | [] => effect site ((← carrier root) ++ ".load") [dst, root, i] .propagate
    | [_] =>
      let some layout := fmt | throw "unknown byte layout"
      effect site "bytes.read" [dst, root, i, layout.raw] .propagate
    | _ => throw "nested indexed access"

def projection (e : Expr) (target : Option String) : Read String := do
  let .field base f := e | throw "expected a field access"
  if let some (.index src site (.literal _ offset)) ← fixedLocation? e then
    return ← load site src (pure (toString offset)) target
  let site := f.toSite
  if let some (src, ty) ← byteProjection? e then
    return ← wholeBytes site src ty target
  if f.text == "stride" then
    if let some (_,ty) ← byteProjection? base then
      let stride := ty.packedFormat?.elim 1 (·.layout.bytes)
      let out ← result target
      effect site "set" [out,toString stride]
      return out
  if f.text == "len" then
    let layout ← byteProjection? base
    let fmt ← cellFormat? base
    if layout.isSome || fmt.isSome then
      let (_, raw) ← byteLength site ((layout.map Prod.fst).getD base)
      if let some format := fmt <|> layout.bind (·.2.packedFormat?) then
        return ← arithmetic (site.token "/") raw (toString format.layout.bytes) target
      return ← put site target raw
    if let .name n := base then
      if (← nameType n.text).isNone then
        if let some group := (← read).source.environment.codes.group? n.text then
          return ← put site target (toString group.members.size)
  let (root, fields) ← address e
  if fields.isEmpty then return ← put site target root
  let dst ← result target (← typeFor e)
  if fields.length > 1 && Surface.Frame.descriptorField f.text && (← typeOf (".".intercalate (root :: fields))).isNone then
    let view ← borrow site base none
    effect site "read.place" [dst, view, f.text]
    effect site "drop" [view]
  else effect site "read.place" ([dst, root] ++ fields)
  return dst

def mayWrite : Expr → Bool
  | .call .. => true
  | .unary op a => op.text == "move" || mayWrite a
  | .propagate _ a | .field a _ => mayWrite a
  | .binary _ a b | .index a _ b => mayWrite a || mayWrite b
  | .window p _ a b => mayWrite p || mayWrite a || mayWrite b
  | _ => false

private def aliasesPlace : Expr → Bool
  | .name t => !t.isDecimal
  | .window (.field _ {text := "bits", ..}) _ (.literal {text := "..", ..} 0) (.literal _ 64) => true
  | .field .. => true
  | .propagate _ a => aliasesPlace a
  | .call n _ => ["word", "Word"].contains n.text
  | _ => false

def scalarType? (place : String) : Read (Option String) := do
  let some ty ← typeOf place | return none
  if ["word", "bool", "u8"].contains ty || (← fixed ty) || (← floating ty) then return some ty
  return none

def publishValue (site : Site) (src dst : String) : Read Unit := do
  if src = dst then return
  let ty ← typeOf src
  if ty == some "word" || (ty == some "bool" && (← typeOf dst) == some "word") then
    discard <| put site (some dst) src
    effect site "clear" [src]
  else effect site "move" [src, dst]

/-- Vacate a call result so a later invocation can fill the slot. -/
def scalarResult (site : Site) (src : String) (dst : Option String := none) : Read String := do
  let some ty ← scalarType? src | return src
  let out ← result dst ty
  publishValue site src out
  return out

/-- Keep evidence of the read even when the source needs no copy. The
    validator checks stability over the entire intervening expression. -/
def hold (e : Expr) (src : String) (needed : Bool) : Read Surface.Frame.ScalarRead := do
  let start := (← get).program.commands.size
  if needed && aliasesPlace e then
    if let some ty ← scalarType? src then
      let saved ← temporary ty
      effect e.site (if ty == "word" then "set" else "dup") [saved, src]
      return {place := src, saved, start}
  return {place := src, saved := src, start}

def Context.editsInput (ctx : Context) (e : Expr) : Bool :=
  let bound := fun name => ctx.localCalls.contains name || ctx.calls.contains name
  if ctx.source.body.logical.isSome then
    mayWrite (Id.run (ctx.source.environment.shapes.effectInput e (pure ∘ resolveTarget ctx) (pure ∘ bound)))
  else mayWrite e

def holdBefore (e : Expr) (src : String) (rhs : Expr) : Read Surface.Frame.ScalarRead := do
  if let .unary t moved := rhs then
    if t.text == "move" then
      let (root, _) ← address moved
      return ← hold e src ((src.splitOn ".").head? == some root)
  hold e src ((← read).editsInput rhs)

def consumes (xs : List Surface.Frame.ScalarRead) : Read Unit := do
  let stop := (← get).program.commands.size
  for x in xs do
    if x.start < stop && (← scalarType? x.place).isSome then
      modify fun s => {s with program := {s.program with reads := s.program.reads.push {x with stop}}}

def openWholeView (site : Site) (src ty : String) (op := "view.open") (lengthOp := "view.len") : Read String := do
  let n ← temporary
  let dst ← temporary ty
  effect site lengthOp [n,src]
  effect site op [dst,src,"0",n] .propagate
  return dst

def integerInto (site : Surface.Site) (promotion : Option Core.IntDomain) (dst src : String) : Read Unit := do
  if promotion.any (·.unrestricted) then effect site "int.bits" [dst,src]
  else effect site "int.cast" [dst,src] .propagate

def castInto (site : Surface.Site) (dst src : String) : Read Unit := do
  let fit := (← read).source.environment.shapes.integerFit (← typeOf src) (← typeOf dst)
  if fit matches .identity then discard <| put site (some dst) src
  else integerInto site fit.promotion? dst src

end Vive.Compiler.Correspondence.Framed
