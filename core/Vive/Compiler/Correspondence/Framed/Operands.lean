-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CodeNames
import Vive.Compiler.Correspondence.Framed.Selections
import Vive.Source.Float
import Vive.Surface.Bounds
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.ConstructorShape
import Vive.Surface.Frame.Projection
import Vive.Surface.Host.Path
import Vive.Surface.Frame.PlaceBinding

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

def address (e : Expr) : Read (String × List String) := do
  let some parts := components e | throw "expected an addressable place"
  let root :: fields := (← name (".".intercalate parts)).splitOn "." | throw "missing address"
  return (root, fields)

def declaredType? (e : Expr) : Read (Option Core.Ty) := do
  let calls := (← read).calls
  if ← Surface.Frame.readsByteColumn indexedTable? e then return some .bytes
  if let some path := components e then
    return (← nameType (".".intercalate path)).bind calls.storageType?
  let some p ← selected? e | return none
  return calls.storageType? p.ty

def cellFormat? (e : Expr) : Read (Option Core.PackedFormat) :=
  return (← declaredType? e).bind Core.Ty.packedFormat?

private def packedMember? (e : Expr) : Read (Option (Expr × Core.PackedField)) := do
  let .field base tag := e | return none
  let calls := (← read).calls
  if !calls.layoutKey tag.text then return none
  let some (root,.member f) ← calls.byteField? declaredType? base tag.text | return none
  return some (root,f)

def fixedLocation? (e : Expr) : Read (Option Expr) := do
  let some (base,field) ← packedMember? e | return none
  let some offset := field.offset | return none
  let fmt := Expr.field base (e.site.token field.format.spelling)
  return some (.index fmt e.site (Expr.literalAt e.site offset).atByte)

/-- A projected byte view borrows the entire extent, including any tail. -/
def byteProjection? (e : Expr) : Read (Option (Expr × Core.Ty)) := do
  let .field base tag := e | return none
  let some (root,role) ← (← read).calls.byteField? declaredType? base tag.text | return none
  return (role.view? false).map (root,·)

def indexedBytes? (e : Expr) : Read (Option (Expr × Core.Ty)) := do
  if ← Surface.Frame.readsByteColumn indexedTable? e then return some (e,.bytes)
  if e matches .window .. then return ← (← read).calls.byteReceiver? declaredType? e
  if let some view ← byteProjection? e then return some view
  let some ty@(.packedBytes ..) ← declaredType? e | return none
  return some (e,ty)

/-- The receiver fixes the format. Only an explicit byte address bypasses
    the conversion from a cell number to its starting offset. -/
def byteAccess (e : Expr) (byte := false) : Read (Expr × Nat) := do
  let extent ← indexedBytes? e
  let fmt := (extent.bind (·.2.packedFormat?)).filter (!·.isPacket)
  if byte && fmt.isNone then throw "expected a scalar packed layout for a byte address"
  let some (base,_) := extent | return (e,1)
  let scalar := fmt.getD (.integer .u8)
  return (.field base (e.site.token scalar.spelling),if byte then 1 else scalar.layout.bytes)

def initialType (ty : String) (e : Expr) : Read String := do
  let ctx ← read
  let s ← get
  return ctx.calls.initialType ctx.source.signature s.scope.names.place (s.types[·]?) ty e

def heldDescriptor? (e : Expr) : Read (Option Core.Ty) := do
  if let some (src,ty) ← byteProjection? e then
    if ← Surface.Frame.readsByteColumn indexedTable? src then return some ty
  (← read).calls.heldDescriptor? declaredType? e

def borrowType (e : Expr) : Read String := do
  if let some p ← selected? e then return "ref<" ++ p.ty ++ ">"
  let (root, fields) ← address e
  let some ty ← typeOf (".".intercalate (root :: fields)) | throw "missing referent type"
  let base := (ty.splitOn "@").head!
  if fields.isEmpty && (← read).calls.reborrows base then return base
  return "ref<" ++ base ++ ">"

def Context.numericConstructor? (ctx : Context) (t : Surface.Token) :=
  let bound := fun name => !t.isConstructor && ctx.calls.contains name
  if t.isReceiver then none else Id.run (ctx.source.environment.shapes.numericConstructor? ctx.calls.nominals (pure ∘ bound) t.text)

def fixed (ty : String) : Read Bool :=
  return (← read).source.environment.shapes.fixedInteger ty

def floatName? (ty : String) : Read (Option String) := do
  return (← read).source.environment.shapes.floatName? ty

def floating (ty : String) : Read Bool :=
  return (← floatName? ty).isSome

def encodingType? (ty : String) : Read (Option Core.Ty) := do
  return (← read).source.environment.shapes.bitType? ty

def bitsConstructor? (target : Surface.Token) : Read (Option (String × Core.Ty)) := do
  let c ← read
  let some (key,ty,kind) := c.source.environment.shapes.bitTarget? target (c.calls.appliedAt? target) | return none
  if c.calls.contains (← liftM (c.targetAt target)) || (← nameType key).isSome then return none
  return some (ty,kind)

def constructorType? (key : Surface.Token) (expected : Option String) : Read (Option (String × Surface.Frame.ConstructorFields)) := do
  let c ← read
  return Surface.Frame.constructorType? c.source.environment.shapes c.calls key expected

def hostPath? (e : Expr) : Read (Option Surface.Host.Path) := do
  let ctx ← read
  let s ← get
  let lookup := fun n => s.types[s.scope.names.place n]?.bind ctx.calls.hostType?
  let member := fun record field =>
    match (ctx.source.environment.shapes.hostField? record field).bind ctx.calls.hostType? with
    | some ty => .ok ty
    | none => .error s!"unknown host field {record}.{field}"
  liftM (Surface.Host.resolveWith member lookup e)

def hostStorage? (e : Expr) : Read (Option String) :=
  return (← hostPath? e).bind (Surface.Host.storage ·.type)

def staticFloat (ctx : Context) (t : Surface.Token) : Bool :=
  t.text == "static" && (ctx.targetAt t).toOption == some "static" && intrinsicAvailable ctx t

def floatIntrinsic? (ctx : Context) (t : Surface.Token) : Option Source.FloatIntrinsic := do
  let op ← Source.FloatIntrinsic.ofName? t.text
  guard (intrinsicAvailable ctx t)
  return op

def contextualFloat (ctx : Context) : Expr → Bool
  | .name t => t.isDecimal
  | .call t ⟨args⟩ =>
    let builtin := (ctx.targetAt t).toOption.any fun target =>
      (floatIntrinsic? ctx {t with text := target}).isSome
    staticFloat ctx t || (builtin && all args)
  | .unary _ x => contextualFloat ctx x
  | .binary op x y =>
    if (Surface.Frame.extremum op.text && (Surface.Frame.decimalAtom? x).isSome) || contextualFloat ctx x then
      (Surface.Frame.decimalAtom? y).isSome || contextualFloat ctx y
    else (Surface.Frame.decimalAtom? x).isSome && contextualFloat ctx y
  | _ => false
where
  all : List Expr → Bool
    | [] => true
    | a :: args => ((Surface.Frame.decimalAtom? a).isSome || contextualFloat ctx a) && all args

def numberHint (hint : Read String) : Read String := do
  let ty ← hint
  let ctx ← read
  return ctx.source.environment.shapes.numberType ctx.calls.storageType? ty

def binaryType (op : Surface.Token) (a b : Expr) (lhs rhs : Read String) : Read String := do
  if Surface.Frame.predicateSyntax (.binary op a b) then return "bool"
  if (Surface.IntegerOp.shift? op.text).isSome then return ← numberHint lhs
  let left ← numberHint lhs
  let right ← numberHint rhs
  let shapes := (← read).source.environment.shapes
  if Surface.Frame.extremum op.text then return (shapes.selectionType? a b left right).getD "word"
  if op.text == "^" && shapes.boolean left && shapes.boolean right then return "bool"
  return shapes.operandType a b left right (Surface.Frame.commonArithmetic op.text)

def arrayField? (parent : Expr) : Read (Option (Selected × Core.Ty)) := do
  let some p ← selected? parent | return none
  unless p.steps[0]?.any (·.kind == "view") do return none
  let some (.array _ elem) := (← read).calls.storageType? p.ty | return none
  return some (p,elem)

def typeFor : Expr → Read String
  | .boolean .. => pure "bool"
  | .propagate _ e => typeFor e
  | .awaitTask _ arg => do
    let [result] := (← observation arg).results | throw "expected one task result"
    return (← typeOf result).getD "word"
  | e@(.window x ..) | e@(.unary { text := "edit", .. } (.window x ..)) => do
    if let some (_,elem) ← arrayField? x then
      return (Core.Ty.view (e matches .unary ..) elem).spelling
    if let .field base {text := "bits", ..} := x then
      if (e matches .window ..) && (← encodingType? (← typeFor base)).isSome then return "word"
    let some (_,ty) := (← read).calls.window? (← typeFor x) (e matches .unary ..)
      | throw "expected a contiguous sequence"
    return ty
  | e@(.unary op arg) => do
    if op.text == "!" then return "bool"
    if op.text == "edit" then
      if let some (_,ty) ← byteProjection? arg then return (Core.Ty.bytesOf true ty.packedFormat?).spelling
    if op.text == "&" then return ← borrowType arg
    if Surface.Frame.negativeAtom e then return "i64"
    if op.text == "move" then
      let (root, fields) ← address arg
      return (← typeOf (".".intercalate (root :: fields))).getD "word"
    if op.text == "-" || op.text == "~" then return ← numberHint (typeFor arg)
    return "word"
  | .name n => do
    if n.isDecimal then return "f64"
    return (← nameType n.text).getD "word"
  | e@(.field base f) => do
    if let .endpoint ty := f.role then return ty
    if f.role matches .typeQuery _ then return "word"
    if let some (_,raw) ← packedMember? e then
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
    if let some item ← indexedTable? base then return item.valueType
    if let some path ← selected? e then return path.ty
    return ((Surface.Frame.PackedLayout.access? (← byteAccess base).1).map (·.valueType)).getD "word"
  | .binary op a b => binaryType op a b (typeFor a) (typeFor b)
  | e@(.call t ⟨args⟩) => do
    if Surface.Frame.predicateSyntax e then return "bool"
    if let some ty ← heldDescriptor? e then return ty.spelling
    if t.text == "if word" then
      let [_,a,b] := args | throw "expected a ternary conditional"
      let shapes := (← read).source.environment.shapes
      return shapes.choiceType (← read).calls.storageType? a b (← typeFor a) (← typeFor b)
    let ctx ← read
    if staticFloat ctx t then return "f64"
    let target ← liftM (ctx.targetAt t)
    let resolved := {t with text := target}
    if (floatIntrinsic? ctx resolved).isSome then return ← floatFor args
    if intrinsicName ctx resolved then return "bytes"
    if t.isIntrinsic then return "word"
    if let some (ty,_) ← bitsConstructor? t then return ty
    if let some ty := ctx.numericConstructor? resolved then return ty
    if let .ok (some call) := if t.isConstructor || t.isReceiver then .ok none else ctx.calls.lookup target then
      if let [out] := call.successResults then
        if let some ty := out.type then
          if ty == "f32" || ty == "f64" then return ty
    -- A qualified tag also looks like a receiver call. The complete
    -- operand reader decides that role before using the family type.
    if let some (ty,.named record) ← constructorType? t none then
      if record.tag.isNone then return ty
    return "word"
  | _ => pure "word"
where
  floatFor : List Expr → Read String
    | [] => pure "f64"
    | a :: args => do
      unless contextualFloat (← read) a do
        if let some ty ← floatName? (← numberHint (typeFor a)) then return ty
      floatFor args

def boolPlace (place : String) : Read Bool := do
  return (← typeOf place).any (← read).source.environment.shapes.boolean

def put (site : Site) (target : Option String) (value : String) : Read String := do
  let some dst := target | return value
  let ty := (← typeOf dst).getD "word"
  let from_ := (← typeOf value).getD "word"
  let shapes := (← read).source.environment.shapes
  if (← fixed ty) && !(← read).calls.reborrows from_ then
    effect site "int.set" [dst,value]
    return dst
  if let some (length,op) := (← read).calls.wholeRead? from_ ty then
    let len ← temporary
    effect site length [len,value]
    withFault site (effect site op [dst,value,"0",len] .propagate)
    return dst
  let op := if shapes.boolean from_ && !shapes.boolean ty then "bool-word"
    else if from_ != "word" then "dup" else "set"
  effect site op [dst, value]
  return dst

def boolWord (site : Site) (src : String) : Read String := do
  unless ← boolPlace src do return src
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

private def namedField (base : Expr) (f : Surface.Token) (target : Option String) : Read String := do
  let site := f.toSite
  let e := Expr.field base f
  let (root, fields) ← address e
  if fields.isEmpty then return ← put site target root
  let shapes := (← read).source.environment.shapes
  let ty := (← get).types[root]?.bind (fun parent => (shapes.project parent fields).toOption)
  let dst ← result target (ty.getD "word")
  if fields.length > 1 && Surface.Frame.descriptorField f.text && ty.isNone then
    let view ← borrow site base none
    effect site "read.place" [dst, view, f.text]
    effect site "drop" [view]
  else effect site "read.place" ([dst, root] ++ fields)
  return dst

private def byteLength (site : Site) (base : Expr) : Read (String × String) := do
  let (root, fields) ← address base
  let src := ".".intercalate (root :: fields)
  let size ← temporary
  if (← declaredType? base).any Surface.Frame.Callables.octetSequence then
    discard <| namedField base (site.token "len") (some size)
  else effect site "bytes.len" [size,src]
  return (src,size)

def openRange (site : Site) (op dst src first count : String) : Read Unit := do
  let ty := (← nameType src).bind (← read).calls.storageType?
  let op := Surface.Frame.Callables.projectedWindow ty op
  if Surface.Frame.Callables.needsSlice ty ((← typeOf dst).bind (← read).calls.storageType?) then
    let tmp ← temporary "slice<u8>"
    effect site "slice.open" [tmp,src,first,count] .propagate
    effect site op [dst,tmp,"0",count] .propagate
  else effect site op [dst,src,first,count] .propagate

private def wholeSize (site : Site) (src : Expr) : Read (String × String) := do
  if let some (.array n _) := (← declaredType? src).map Core.Ty.referent then
    let (base,fields) ← address src
    return (".".intercalate (base :: fields),toString n)
  byteLength site src

def wholeBytes (site : Site) (src : Expr) (ty : Core.Ty) (target : Option String) : Read String := do
  let dst ← result target ty.spelling
  let (owner,size) ← wholeSize site src
  let mut root := owner
  if let some raw := (← read).calls.rawBridge? (← nameType owner) ty then
    root ← temporary raw.spelling
    effect site "bytes.window" [root,owner,"0",size] .propagate
  openRange site "bytes.window" dst root "0" size
  return dst

/-- Use a descriptor directly or borrow the owner's whole extent for
    the duration of one selector or consecutive field sequence. -/
def withPackedSource (src : Expr) (editing : Bool)
    (access : String → String → Read Unit) : Read Unit := do
  let site := src.site
  let (name,fields) ← address src
  let root := ".".intercalate (name :: fields)
  let calls := (← read).calls
  let some ty := (← nameType root).bind calls.storageType? | throw "unknown packed source"
  let (carrier,op) := Surface.Frame.Callables.packedCarrier ty editing
  if Surface.Frame.Callables.directPacked ty then return ← access root op
  let window ← temporary carrier
  let (_,size) ← wholeSize site src
  let some (opening,_) := calls.window? ty.spelling editing (some carrier) | throw "missing packed window"
  openRange site opening window root "0" size
  access window op
  effect site "drop" [window]

def withPackedPlace (base : Expr) (editing : Bool)
    (access : String → String → Read Unit) : Read Unit := do
  let .field src _ := base | throw "expected a packed selector"
  withPackedSource src editing access

def ownerField (base : Expr) : Read Bool := do
  unless base matches .field .. do return false
  return (← declaredType? base) matches some .owner

def carrier (root : String) : Read String := do
  let some kind := (← typeOf root).bind (← read).calls.wordView?
    | throw s!"unsupported carrier at '{root}'"
  return kind

/-- A zero selector chooses little-endian byte order. Each arm issues
    one read or write, using operands captured before the split. -/
def packedOrder (site : Site) (fmt : Surface.Frame.PackedLayout) (selector : String)
    (access : String → Read Unit) : Read Unit := do
  let le := fmt.raw ++ "le"
  let be := fmt.raw ++ "be"
  if let some n := selector.toNat? then
    return ← access (if n == 0 then le else be)
  let big ← label
  let end_ ← label
  effect site "eq" [selector, "0"] (.otherwise big)
  access le
  goto site end_
  mark site big
  access be
  mark site end_

def integerInto (site : Surface.Site) (promotion : Option Core.IntDomain) (dst src : String) : Read Unit := do
  let shapes := (← read).source.environment.shapes
  let boolean ← boolPlace src
  if boolean && (← typeOf dst).any shapes.isWord then return ← effect site "bool-word" [dst,src]
  let src ← if boolean then boolWord site src else pure src
  if boolean && (((← typeOf dst).bind shapes.predicateForm?) matches some .literals) then
    let done_ ← label
    effect site "int.set" [dst,"0"]
    effect site "eq" [src,"1"] (.otherwise done_)
    effect site "int.set" [dst,"1"]
    return ← mark site done_
  if promotion.any (·.unrestricted) then effect site "int.bits" [dst,src]
  else effect site "int.cast" [dst,src] .propagate

/-- Read the operation at its declared width. Only a proven inclusion
    of integer domains allows a different receiving width. -/
def receiveNumber (site : Site) (ty : String) (dst expected : Option String)
    (produce : String → Read Unit) : Read String := do
  let target := ((← dst.mapM typeOf).join <|> expected).getD ty
  match (← read).source.environment.shapes.integerFit (some ty) (some target) with
  | .identity =>
    let out ← result dst ty
    produce out
    return out
  | .wider domain =>
    let out ← result dst target
    let cell ← temporary ty
    produce cell
    integerInto site (some domain) out cell
    return out
  | .checked =>
    let cell ← temporary ty
    produce cell
    put site dst cell

def fromRawBits (site : Site) (ty : String) (kind : Core.Ty)
    (bits : String) (dst : Option String) (expected : Option String := none) : Read String :=
  receiveNumber site ty dst expected fun out => do
    if ← floating ty then
      if kind == .fp .binary64 then effect site "fp.from_bits" [out,bits]
      else effect site "fp.from_bits" [out,bits] .propagate
    else
      if let some src := (← typeOf bits).bind (← read).source.environment.shapes.bitType? then
        if (Surface.Frame.encodingWindow? .bits src).isNone then throw (Core.Requirements.noWidth src)
      let src ← if bits.isNat then put site (some (← temporary)) bits else pure bits
      effect site "int.bits" [out,src]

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

def load (site : Site) (base : Expr) (index : Read String) (target : Option String) (byte : Bool) : Read String := do
  if let some ⟨name,kind,_⟩ ← indexedTable? base then
    if let .bytes col := kind then return ← indexedBytes site col (← index) target
    let bits ← if kind matches .floating _ then temporary else result target
    let i ← index
    let args := if i == bits then [name.text, i] else [name.text, i, "=>", bits]
    effect site "call" args .propagate
    if let .floating p := kind then
      let value ← temporary p.spelling
      effect site "fp.from_bits" [value,bits] (if p == .binary32 then .propagate else .next)
      return ← put site target value
    return bits
  let (base, width) ← byteAccess base byte
  let (root, fields) ← address base
  let fmt := Surface.Frame.PackedLayout.access? base
  packedRead site (fmt.bind (·.precision)) target fun dst => do
    if fields.isEmpty then
      let i ← byteOffset site (← index) width
      return ← effect site ((← carrier root) ++ ".load") [dst, root, i] .propagate
    let some layout := fmt | throw "unknown byte layout"
    withPackedPlace base false fun view op => do
      let i ← byteOffset site (← index) width
      effect site op [dst, view, i, layout.raw] .propagate

def projection (e : Expr) (target : Option String) : Read String := do
  let .field base f := e | throw "expected a field access"
  if let some n ← liftM (Surface.Frame.byteLiteralProperty? base f.text) then
    return ← put f.toSite target (toString n)
  if let some (.index src site (.unary _ (.literal _ offset))) ← fixedLocation? e then
    return ← load site src (pure (toString offset)) target true
  let site := f.toSite
  if let some (src, ty) ← byteProjection? e then
    return ← wholeBytes site src ty target
  if f.text == "stride" then
    if let some (_,ty) ← byteProjection? base then
      let stride := ty.packedFormat?.elim 1 (·.layout.bytes)
      let out ← result target
      withPackedPlace base false fun _ _ => effect site "set" [out,toString stride]
      return out
  if f.text == "len" then
    let layout ← byteProjection? base
    let fmt ← cellFormat? base
    if layout.isSome || fmt.isSome then
      let (_, raw) ← byteLength site ((layout.map Prod.fst).getD base)
      if let some format := fmt <|> layout.bind (·.2.packedFormat?) then
        return ← arithmetic (site.token "/") raw (toString format.layout.bytes) target
      return ← put site target raw
    if let some n := Surface.Frame.catalogName? base then
      if (← nameType (Surface.Frame.catalogRoot n)).isNone then
        if let some group := (← read).source.environment.codes.groupAt? n then
          return ← put site target (toString group.members.size)
  namedField base f target

abbrev mayWrite := Surface.Frame.mayEdit

def Context.isScalar (c : Context) (ty : String) : Bool :=
  c.source.environment.shapes.isScalar ty

def scalarType? (place : String) : Read (Option String) := do
  return (← typeOf place).filter (← read).isScalar

def publishValue (site : Site) (src dst : String) : Read Unit := do
  if src = dst then return
  let ty ← typeOf src
  let shapes := (← read).source.environment.shapes
  if ty.any shapes.isWord || (ty.any shapes.boolean && (← typeOf dst).any shapes.isWord) then
    discard <| put site (some dst) src
  else effect site "move" [src, dst]

def bindPlaceNames (b : Surface.Frame.PlaceBinding) (indices : List Surface.PlaceIndex) : Read Unit := do
  let ctx ← read
  let s ← get
  let cursor := Phrase.cursor (← syntaxContext) []
  let base := s.scope.names.place (Surface.Frame.selectedPath cursor.values? b.path)
  let names ← liftM (b.resolve ctx.calls ctx.source.environment.shapes s.types s.scope.fieldNames base indices)
  for (alias,path) in names do
    modify fun st => {st with scope := st.scope.bindPlace alias.text path}

def Environment.singleVisit (env : Environment) : Bool :=
  !env.pastLabel && env.scope.loop.isNone && env.scope.retry.isNone

def beginResult (site : Site) (place ty : String) (scratch := false) : Read Unit := do
  let ctx ← read
  if ctx.calls.clearOnReentry ctx.source.environment.shapes ty (← get).singleVisit scratch then
    effect site "clear" [place]

def resultSlot (site : Site) (ty : String) (scratch := false) : Read String := do
  let place ← temporary ty
  beginResult site place ty scratch
  return place

/-- Keep evidence of the read even when the source needs no copy. The
    validator checks stability over the entire intervening expression. -/
def hold (e : Expr) (src : String) (needed : Bool) : Read Surface.Frame.ScalarRead := do
  let start := (← get).program.commands.size
  let ctx ← read
  if needed && Id.run (ctx.source.environment.shapes.namesScalar ctx.calls.nominals (pure ∘ resolveTarget ctx) e) then
    if let some ty ← scalarType? src then
      let saved ← temporary ty
      effect e.site (if ctx.source.environment.shapes.isWord ty then "set" else "dup") [saved, src]
      return {place := src, saved, start}
  return {place := src, saved := src, start}

def Context.editsInput (ctx : Context) (e : Expr) : Bool :=
  let bound := fun name => ctx.localCalls.contains name || ctx.calls.contains name
  Id.run (ctx.source.environment.shapes.editsInput ctx.calls.nominals e (pure ∘ resolveTarget ctx) (pure ∘ bound))

def holdBefore (e : Expr) (src : String) (rhs : Expr) : Read Surface.Frame.ScalarRead := do
  if let .unary t moved := rhs then
    if t.text == "move" then
      let (root, _) ← address moved
      return ← hold e src ((src.splitOn ".").head? == some root)
  hold e src ((← read).editsInput rhs)

def consumes (xs : List Surface.Frame.ScalarRead) : Read Unit := do
  let stop := (← get).program.commands.size
  let ctx ← read
  for x in xs do
    if x.start < stop && (← typeOf x.place).any (fun ty => ctx.isScalar ty || ctx.calls.abstractInput ty) then
      modify fun s => {s with program := {s.program with reads := s.program.reads.push {x with stop}}}

def openWholeView (site : Site) (src ty op lengthOp : String) : Read String := do
  let n ← temporary
  let dst ← temporary ty
  effect site lengthOp [n,src]
  effect site op [dst,src,"0",n] .propagate
  return dst

def readInteger (site : Site) (dst src : String) (r : Surface.Frame.IntegerRead) : Read Unit := do
  if r.fit matches .identity then
    discard <| put site (some dst) src
    return
  let value ← r.referent?.elim (pure src) fun ty => do
    let cell ← temporary ty
    effect site "dup" [cell,src]
    return cell
  numericChecks site (r.fit matches .checked) (integerInto site r.fit.promotion? dst value)

def castInto (site : Site) (dst src : String) : Read Unit := do
  let ctx ← read
  let r := ctx.source.environment.shapes.integerRead ctx.calls.storageType? (← typeOf src) (← typeOf dst) true
  readInteger site dst src r

end Vive.Compiler.Correspondence.Framed
