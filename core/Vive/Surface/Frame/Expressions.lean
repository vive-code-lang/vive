-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure
import Vive.Surface.Frame.Logical.Traversal
import Vive.Surface.Frame.Logical.Updates
import Vive.Surface.Frame.Operations
import Vive.Surface.Frame.CodeNames
import Vive.Surface.Frame.Observe
import Vive.Surface.Frame.Host
import Vive.Surface.Bounds
import Vive.Surface.Frame.PackedLayout
import Vive.Core.ByteLiterals
import Vive.IEEE

namespace Vive.Surface.Frame

private def mark (s : Site) (label : String) : Compile Unit := emit s [label ++ ":"]
private def jump (s : Site) (label : String) : Compile Unit := emit s ["jump",label]

/-- A byte literal describes a set over the 256 possible byte values. Each
    word holds the membership bits of one consecutive group of 64 values. -/
private def byteMasks (data : Array UInt8) : Array Nat := Id.run do
  let mut masks := #[]
  for byte in data do
    let n := byte.toNat
    while masks.size ≤ n/64 do masks := masks.push 0
    masks := masks.modify (n/64) (fun mask => mask ||| (1 <<< (n%64)))
  return masks

private def byteSetBit (site : Site) (x : String) (masks : Array Nat) : Compile String := do
  let mask ← if masks.size == 1 then pure (toString masks[0]!) else do
    let dst ← freshWord
    let ready ← freshLabel
    for i in [:masks.size-1] do
      let next ← freshLabel
      emit site ["lt",x,toString (64*(i+1)),"else",next]
      emit site ["set",dst,toString masks[i]!]
      jump site ready
      mark site next
    emit site ["set",dst,toString masks.back!]
    mark site ready
    pure dst
  let bit ← freshWord
  emit site ["shr",bit,mask,x]
  emit site ["and",bit,bit,"1"]
  return bit

private def integerPredicate (site : Site) (op x y : String) : Compile String := do
  let pred ← freshSlot "bool"
  let bits ← freshWord
  emit site ["int." ++ op,pred,x,y]
  emit site ["bool-word",bits,pred]
  return bits

private def memberTest (site : Site) (signed : Bool) (x member : String) (action : List String) : Compile Unit := do
  if signed then
    let pred ← integerPredicate site "eq" x member
    emit site (["eq",pred,"1"] ++ action)
  else emit site (["eq",x,member] ++ action)

private def compareMembers (site : Site) (signed : Bool) (x : String) (members : Array String) (hit : String) : Compile Unit := do
  for member in members do
    let next ← freshLabel
    memberTest site signed x member ["->",hit,next]
    mark site next

private def byteSet (site : Site) (x : String) (literal : Token) (yes : Option String) (refusal : List String) : Compile Unit := do
  let data ← liftM <| Core.ByteLiterals.decode literal.text
  let masks := byteMasks data
  -- If testing the members needs no more comparisons than locating a
  -- mask, use the same short-circuit chain as a list of word literals.
  if data.size ≤ masks.size then
    let hit ← match yes with | some label => pure label | none => freshLabel
    compareMembers site false x (data.map toString) hit
    emit site (["lt","0","0"] ++ refusal)
    if yes.isNone then mark site hit
  else
    -- Core shifts wrap their count. Check the group before indexing its bits.
    emit site (["lt",x,toString (64*masks.size)] ++ refusal)
    let bit ← byteSetBit site x masks
    emit site (["lt","0",bit] ++ refusal)
    if let some label := yes then jump site label

private def resultPlace (dest : Option String) : Compile String :=
  match dest with
  | some name => pure name
  | none => freshWord

private def floatType? (place : String) : Compile (Option String) := do
  let some ty ← placeType place | return none
  return ← floatName? ty

/-- Evaluate only explicitly constant arithmetic, rounding at each node. -/
private def constantBits (p : IEEE.Precision) (e : Expr) (atom := false) : Compile (IEEE.Raw p) := do
  match e with
  | .name t | .literal t _ =>
    if t.isDecimal || (atom && t.isBase10) then return IEEE.ofDecimal p t.text
  | .unary t x =>
    if t.text == "-" then return IEEE.negate p (← constantBits p x atom)
  | .binary t x y =>
    let ops : List IEEE.Binary := [.add, .sub, .mul, .div]
    if let some op := ops.find? (·.symbol == t.text) then
      return op.apply p (← constantBits p x) (← constantBits p y)
  | _ => pure ()
  problem (e.site.token "") "static expects decimal literals and arithmetic with +, -, * or /"

private def floatConstant (t : Token) (e : Expr) (dest : Option String) (atom := false) : Compile String := do
  let out ← match dest with | some x => pure x | none => freshSlot "f64"
  let some p := (← placeType out).bind (← get).shapes.floatPrecision?
    | problem t "decimal literal requires f32 or f64"
  let bits ← constantBits p e atom
  emit t.toSite ["fp.from_bits",out,toString bits.toNat]
  return out

private def integerType? (place : String) : Compile (Option String) := do
  let some ty ← placeType place | return none
  return if ← isFixedInteger ty then some ty else none

private def floatResult (site : Site) (ty : String) (dest : Option String)
    (operation : String) (args : List String) : Compile String := do
  let out ← match dest with | some dst => pure dst | none => freshSlot ty
  emit site (operation :: out :: args)
  return out

def predicateSyntax : Expr → Bool
  | .unary op _ => op.text == "!"
  | .binary op .. => op.text == "&&" || op.text == "||" || (comparison? op.text).isSome
  | .call op _ => membership op.text
  | _ => false

inductive PredicateForm where
  | bits | literals

/-- Only unrestricted integer representations admit int.bits.
    A range can receive both outcomes as literals if both fit. -/
def RecordShapes.predicateForm? (shapes : RecordShapes) (ty : String) : Option PredicateForm := do
  if shapes.boolean ty then return .literals
  guard (shapes.fixedInteger ty)
  let d ← shapes.integerDomain? ty
  if d.unrestricted then return .bits
  guard (d.contains 0 && d.contains 1)
  return .literals

private def contextualInteger : Expr → Bool
  | .literal .. | .boolean .. => true
  | .unary _ x => contextualInteger x
  | .binary _ x y => contextualInteger x && contextualInteger y
  | _ => false

/-- Literals have no source domain and predicates already choose their
    representation from the receiving field. Other integer fields of a
    checked record receive a converted value after evaluation. -/
def RecordShapes.checkedPayload (shapes : RecordShapes) (ty : String) (e : Expr) : Bool :=
  shapes.isInteger ty && !contextualInteger e &&
  !(predicateSyntax e && (shapes.predicateForm? ty).isSome)

private def isBoolean (dest : Option String) : Compile Bool := do
  return (← dest.mapM placeType).join.any (← get).shapes.boolean

private def assignSlot (s : Site) (dest : Option String) (value : String) : Compile String := do
  let some out := dest | return value
  if (← integerType? out).isSome then
    emit s ["int.set",out,value]
    return out
  let ty := (← placeType value).getD "word"
  if let some (length,op) := (← get).calls.wholeRead? ty then
    let len ← freshWord
    emit s [length,len,value]
    emit s [op,out,value,"0",len,"?"]
    return out
  let op ← if (← get).shapes.boolean ty && !(← isBoolean dest) then pure "bool-word"
    else if ty != "word" then pure "dup"
    else pure "set"
  emit s [op,out,value]
  return out

private def assignBoolean (s : Site) (dest : Option String) (v : Bool) : Compile String := do
  if ← isBoolean dest then
    emit s ["bool-set",dest.get!,toString v]
    return dest.get!
  assignSlot s dest (if v then "1" else "0")

private def publishResult (site : Site) (dst src : String) : Compile Unit := do
  if dst == src then return
  let ty ← placeType src
  let shapes := (← get).shapes
  if ty.any shapes.isWord || (ty.any shapes.boolean && (← placeType dst).any shapes.isWord) then
    discard <| assignSlot site (some dst) src
  else emit site ["move",src,dst]

private def resultSlot (site : Site) (ty : String) (scratch := false) : Compile String := do
  let slot ← freshSlot ty
  beginResult site slot ty scratch
  return slot

/-- Each operator calls a concrete private leaf in the current file.
    A fresh output permits either operand to be the assignment destination. -/
private def ambient (site : Site) (ty op : String) (args : List String) (output : String)
    (dest : Option String := none) : Compile String := do
  unless ty == "f32" || ty == "f64" do
    problem (site.token op) "ambient operators require concrete f32 or f64 operands"
  let worker ← internWorker .ambient (ty ++ "_" ++ op) fun name st => do
    let header := ["private","ambient",name.stem,ty ++ "." ++ op]
    return {header := ⟨site.line,.text header,st.file,site.column⟩}
  let result ← resultSlot site output
  emit site (["call",worker.stem] ++ args ++ [result,"?"])
  let some dst := dest | return result
  publishResult site dst result
  return dst

private def openWholeView (site : Site) (src ty : String) (op := "view.open") (lengthOp := "view.len") : Compile String := do
  let n ← freshWord
  let dst ← freshSlot ty
  emit site [lengthOp,n,src]
  emit site [op,dst,src,"0",n,"?"]
  return dst

private def compareSequence (site : Site) (op src : String) (ty : Core.Ty) : Compile String := do
  if let some (opening, count) := Callables.comparisonView? op ty then
    return ← openWholeView site src "bytes" opening count
  let .array n elem := ty | return src
  let view ← freshSlot (Core.Ty.slice elem).spelling
  emit site ["slice.open",view,src,"0",toString n,"?"]
  return view

private def castInto (site : Site) (dst src : String) : Compile Unit := do
  let fit := (← get).shapes.integerFit (← placeType src) (← placeType dst)
  if fit matches .identity then discard <| assignSlot site (some dst) src
  else integerInto site fit.promotion? dst src

private def signedZero? (site : Site) (x : String) : Compile (Option String) := do
  let some ty ← integerType? x | return none
  unless (← get).shapes.signedInteger ty do return none
  return some (← integerPredicate site "eq" x "0")

private def zeroOperands (site : Site) (x : String) : Compile (String × String) := do
  if let some zero ← signedZero? site x then return (zero,"1")
  return (x,"0")

private def comparisonField (site : Site) (row ty : String) (path : List String) (borrow : Bool) : Compile String := do
  let slot ← freshSlot (if borrow then "ref<" ++ ty ++ ">" else ty)
  emit site ([if borrow then "borrow.place" else "read.place",slot,row] ++ path)
  return slot

private def leafOperands (site : Site) (cmp : Comparison) (x y : String) : Compile (String × String × String) := do
  let left ← placeType x
  let right ← placeType y
  if cmp.op matches .eq then
    if let some ty := left then
      if ty == "str" then return ("str-eq",x,y)
      let shape := (← get).calls.comparableSequence?
      if let some left := shape ty then
        let some right := right.bind shape
          | problem (site.token y) "sequence equality expects an integer array, slice, byte range or typed window"
        let some op := Callables.comparisonOp? left right
          | problem (site.token y) "compare two byte ranges or two views of the same unrestricted integer type"
        let a ← compareSequence site op x left
        let b ← compareSequence site op y right
        let same ← freshWord
        emit site [op,same,a,b]
        if a != x then emit site ["drop",a]
        if b != y then emit site ["drop",b]
        return ("eq",same,"1")
  let (x,y) ← (← get).shapes.integerOperands x y left right (promoteInteger site)
  let (op,l,r) := cmp.operands x y
  if (← get).ambientArithmetic then
    if let some ty ← floatType? x then
      let pred ← ambient site ty op [l,r] "word"
      return ("eq",pred,"1")
  if (← integerType? x).isSome || (← integerType? y).isSome then
    return ("eq",← integerPredicate site op l r,"1")
  return (op,l,r)

/-- All comparison contexts share the same typed predicate, including guards
    with a single refusal edge and comparisons used as values. -/
private def predicateOperands (site : Site) (cmp : Comparison) (x y : String) : Compile (String × String × String) := do
  unless cmp.op matches .eq do return ← leafOperands site cmp x y
  let some ty ← placeType x | leafOperands site cmp x y
  let env ← get
  let product := env.calls.comparableProduct? env.shapes
  let some nominal := product ty | leafOperands site cmp x y
  unless (← placeType y).bind product == some nominal do
    problem (site.token y) "product equality expects the same record type"
  let fields ← match env.calls.productFields env.shapes ty with
    | .ok fields => pure fields
    | .error msg => problem (site.token x) msg
  let same ← freshWord
  let different ← freshLabel
  let done_ ← freshLabel
  for (path,child) in fields do
    let borrow := (env.calls.storageType? child).any (· matches .array ..)
    let a ← comparisonField site x child path borrow
    let b ← comparisonField site y child path borrow
    let (op,left,right) ← leafOperands site cmp a b
    if borrow then
      emit site ["drop",a]
      emit site ["drop",b]
    let next ← freshLabel
    emit site [op,left,right,"->",next,different]
    mark site next
  emit site ["set",same,"1"]
  jump site done_
  mark site different
  emit site ["set",same,"0"]
  mark site done_
  return ("eq",same,"1")

private def choose (s : Site) (test : String → String → Compile Unit)
    (onTrue onFalse : Compile String) : Compile Unit := do
  let yes ← freshLabel
  let no ← freshLabel
  let done_ ← freshLabel
  test yes no
  mark s yes
  discard onTrue
  jump s done_
  mark s no
  discard onFalse
  mark s done_

private def toFloat (s : Site) (ty x : String) (dst : Option String) : Compile String := do
  let from_ := (← placeType x).getD "word"
  let env := (← get).ambientArithmetic
  if let some precision := (← get).shapes.floatName? from_ then
    if precision == ty then return ← assignSlot s dst x
    if env then return ← ambient s ty ("from_" ++ precision) [x] ty dst
    return ← floatResult s ty dst "fp.convert" [x]
  let some d := (← get).shapes.integerDomain? from_
    | problem (s.token ty) "floating conversion expects an integer or concrete float"
  let bits ← if from_ == "word" then pure x else do
    let w ← freshWord
    emit s ["int.bits",w,x]
    pure w
  if env then return ← ambient s ty (floatIntegerLeaf d.rep) [bits] ty dst
  if d.lo >= 0 then return ← floatResult s ty dst "fp.of_word" [bits]
  -- In an unsigned word of the conversion width, min(x, -x) gives
  -- the magnitude even at the negative endpoint. Round once, then
  -- restore the sign in the result precision.
  let size := max 32 d.rep.bits
  let mask := toString ((2 ^ size : Nat) - 1)
  let raw ← freshWord
  let mag ← freshWord
  emit s ["and",raw,bits,mask]
  emit s ["sub",mag,"0",raw]
  emit s ["and",mag,mag,mask]
  emit s ["select.lt",mag,raw,mag,raw,mag]
  let out ← floatResult s ty dst "fp.of_word" [mag]
  let finish ← freshLabel
  emit s ["le",toString (2 ^ (size - 1) : Nat),raw,"else",finish]
  emit s ["fp.neg",out,out]
  mark s finish
  return out

private def selectValue (s : Site) (op dst x y a b : String) : Compile Unit := do
  if op == "str-eq" then
    choose s (fun yes no => emit s [op,x,y,"->",yes,no]) (assignSlot s (some dst) a) (assignSlot s (some dst) b)
  else emit s ["select." ++ op,dst,x,y,a,b]

private def checkProduct (s : Site) (x y : String) : Compile Unit := do
  let high ← freshWord
  emit s ["mulhi",high,x,y]
  emit s ["eq",high,"0","?"]

/-- A typed operation owns its arithmetic domain. Publish a total
    promotion only once the operation has produced a value. -/
private def scalarResult (s : Site) (ty : String) (dest expected : Option String)
    (write : String → Compile Unit) : Compile String := do
  let target := ((← dest.mapM placeType).join <|> expected).getD ty
  let fit := (← get).shapes.integerFit (some ty) (some target)
  if let .wider d := fit then
    let out ← dest.elim (freshSlot target) pure
    let src ← freshSlot ty
    write src
    integerInto s (some d) out src
    return out
  let out ← (if fit matches .identity then dest else none).elim (freshSlot ty) pure
  write out
  if dest == some out then return out
  assignSlot s dest out

private def wordArithmetic (t : Token) (op x y : String) (dest : Option String)
    (test : Bool) : Compile String := do
  let s := t.toSite
  -- Checked addition observes the sum before it can publish the assignment.
  let out ← if test then conditionWord else resultPlace (if op == "+" then none else dest)
  if let some cmp := comparison? op then
    let (op,l,r) ← predicateOperands t.toSite cmp x y
    Observe.choice t.text x y out 1 0
    selectValue s op out l r (if cmp.reversed then "0" else "1") (if cmp.reversed then "1" else "0")
    return out
  match op with
  | "+" | "+%" =>
    emit s ["add",out,x,y]
    if op == "+" then
      emit s ["le",x,out,"?"]
      return ← assignSlot s dest out
  | "-" | "-%" =>
    if op == "-" then emit s ["le",y,x,"?"]
    emit s ["sub",out,x,y]
  | "*" | "*%" =>
    if op == "*" then checkProduct s x y
    emit s ["mul",out,x,y]
  | "/" | "%" =>
    let other ← freshWord
    let (q,r) := if op == "/" then (out,other) else (other,out)
    emit s ["divmod",q,r,x,y,"?"]
  | "<<%" | ">>%" => emit s [if op == "<<%" then "shl" else "shr",out,x,y]
  | "<<" | ">>" =>
    if let some count := y.toNat? then
      if count >= 64 then emit s ["le",y,"63","?"]
    else emit s ["le",y,"63","?"]
    if op == "<<" then
      let limit ← freshWord
      emit s ["shr",limit,toString wordMax,y]
      emit s ["le",x,limit,"?"]
    emit s [if op == "<<" then "shl" else "shr",out,x,y]
  | "&" => emit s ["and",out,x,y]
  | "^" => emit s ["xor",out,x,y]
  | "|" => emit s ["or",out,x,y]
  | _ => problem t "unknown word operator"
  return out

private def arithmetic (t : Token) (x y : String) (dest : Option String := none)
    (expected : Option String := none) (wordOnly := false) (test := false) : Compile String := do
  let s := t.toSite
  if let some ty ← floatType? x then
    unless (← get).ambientArithmetic && (comparison? t.text).isSome do
      let operation ← match t.text with
        | "+" => pure "add" | "-" => pure "sub" | "*" => pure "mul" | "/" => pure "div"
        | _ => problem t "expected a floating arithmetic operator"
      if (← get).ambientArithmetic then
        return ← ambient s ty operation [x,y] ty dest
      return ← floatResult s ty dest ("fp." ++ operation) [x,y]
  let op := if (← get).logical.any (·.arithmetic.word == .wrapping) &&
      ["+","-","*","<<",">>"].contains t.text then t.text ++ "%" else t.text
  if !wordOnly && (comparison? op).isNone then
    if let some ty := (← integerType? x) <|> (← integerType? y) <|> (← dest.mapM integerType?).join then
      let fn ← match op with
        | "+" => pure "add" | "-" => pure "sub" | "*" => pure "mul"
        | "/" => pure "div" | "%" => pure "rem"
        | "+%" => pure "wrap_add" | "-%" => pure "wrap_sub" | "*%" => pure "wrap_mul"
        | "&" => pure "and" | "^" => pure "xor" | "|" => pure "or"
        | "<<" => pure "shift_left" | ">>" => pure "shift_right"
        | "<<%" => pure "shl" | ">>%" => pure "shr"
        | _ => problem t "expected an integer operator"
      let opcode := "int." ++ fn
      return ← scalarResult s ty dest expected fun dst =>
        emit s ([opcode,dst,x,y] ++ if (Core.IntFn.parse? opcode).any (·.checked) then ["?"] else [])
  Observe.calculate t x y (wordArithmetic t op x y dest test)

private inductive ViewAccess where
  | load | store

/-- Bare indices and single-item loops over these carriers both read words. -/
def Callables.wordView? (calls : Callables) (ty : String) : Option String :=
  match calls.storageType? ty with
  | some .bytes | some .mutbytes => some "bytes"
  | some .span => some "span"
  | some .owner => some "owner"
  | some (.ref .owner) => some "ref"
  | _ => none

private def viewAccess (t : Token) (access : ViewAccess) : Compile (String × String) := do
  let root ← resolve t.text
  let carrier := (← placeType root).bind (← get).calls.wordView?
  let op ← match access, carrier with
    | .load, some kind => pure (kind ++ ".load")
    | .store, some "owner" => pure "owner.store"
    | .store, some "bytes" => pure "bytes.store"
    | .store, _ => problem t "indexed writes require a mutable owner or byte view"
    | .load, _ => problem t "expected a byte or word view"
  return (root,op)

/-- A dynamic endian selector lowers both cases to ordinary Core layouts.
    Index, value, and selector terms are each evaluated once. -/
private def endianAccess (site : Site) (width endian : String)
    (access : String → Compile Unit) : Compile Unit := do
  let little := width ++ "le"
  let big := width ++ "be"
  let .ok _ := Core.ByteLayout.parse little | problem (site.token width) "unknown packed layout"
  if let some value := endian.toNat? then return ← access (if value == 0 then little else big)
  let other ← freshLabel
  let done_ ← freshLabel
  emit site ["eq",endian,"0","else",other]
  access little
  jump site done_
  mark site other
  access big
  mark site done_

/-- Copy in source order and retain the written prefix on refusal. For
    static bytes, a full destination window admits packed constant stores.
    The short path shares the dynamic copy loop. -/
private def writeBytes (t : Token) (dst at_ src : String) (dest : Option String) : Compile String := do
  let s := t.toSite
  let out ← resultPlace dest
  let slow ← freshLabel
  let done_ ← freshLabel
  let length ← freshWord
  emit s ["bytes.len",length,dst]
  emit s ["le",at_,length,"?"]
  let count ← if src.startsWith "\"" then do
    let data ← liftM <| Core.ByteLiterals.decode src
    let window ← freshSlot "mutbytes"
    emit s ["bytes.window",window,dst,at_,toString data.size,"else",slow]
    let mut i := 0
    while i < data.size do
      let (width,layout) := if data.size-i ≥ 8 then (8,"u64le")
        else if data.size-i ≥ 4 then (4,"u32le") else if data.size-i ≥ 2 then (2,"u16le") else (1,"u8")
      let mut value := 0
      for j in [:width] do value := value + data[i+j]!.toNat * 256^j
      emit s ["bytes.write",window,toString i,layout,toString value,"?"]
      i := i+width
    emit s ["drop",window]
    emit s ["add",out,at_,toString data.size]
    jump s done_
    mark s slow
    pure (toString data.size)
    else do
      let len ← freshWord
      emit s ["bytes.len",len,src]
      pure len
  let head ← freshLabel
  let finish ← freshLabel
  let i ← freshWord
  let pos ← freshWord
  let byte ← freshWord
  emit s ["set",i,"0"]
  mark s head
  emit s ["lt",i,count,"else",finish]
  emit s ["add",pos,at_,i]
  emit s ["bytes.load",byte,src,i,"?"]
  emit s ["bytes.store",dst,pos,byte,"?"]
  emit s ["add",i,i,"1"]
  jump s head
  mark s finish
  emit s ["add",out,at_,count]
  mark s done_
  return out

private def placePath (e : Expr) : Option (Token × List String) :=
  match fieldPath e with
  | (.name n, fields) => some (n,fields)
  | _ => none

/-- The first cut takes its permissions from this lexical place. -/
private def wireSource (e : Expr) : Expr :=
  go e e
where
  go (place : Expr) : Expr → Expr
    | .window parent .. => go parent parent
    | .field root _ => go place root
    | _ => place

/-- Check the argument against the resolved contract before lowering it to a slot.
    A caller may need to change both its own declaration and the call. -/
private def callInputPlace? (t : Token) (callee : Callable) (f : Source.Formal)
    (site : Site) (arg : Expr) (mode : String) : Compile (Option (Token × List String)) := do
  let contract := callee.mode f
  let canBorrow := contract.argument.isEmpty || (contract.argument == "edit" && f.type.any (·.startsWith "ref<"))
  let marker := if !callee.logical || (mode == "&" && canBorrow) then mode else contract.argument
  if marker.isEmpty && mode.isEmpty then return none
  -- An indexed loan evaluates its subscripts as a regular borrow expression.
  if marker == "&" && mode == marker && ((fieldPath arg).1 matches .index ..) then return none
  let place := placePath (if arg matches .window .. then wireSource arg else arg)
  let reason ← match place with
    | some (n,_) =>
      if marker.isEmpty || marker == "&" then pure none
      else readOnlyReason? (← resolve n.text) (marker == "move")
    | none => pure none
  if mode == marker && reason.isNone && place.isSome then return place
  let declared := if contract.parameter.isEmpty then "" else contract.parameter ++ " "
  let formal := declared ++ f.name ++ f.type.elim "" (":" ++ ·)
  let names := (← get).cursor.fieldNames
  let hint := if marker.isEmpty then s!" Remove '{mode}' from the argument."
    else match place with
      | some (n,fields) => if mode == marker then "" else if arg matches .window .. then
          s!" Prefix the window with '{marker}'."
        else
          let named := names.toList.findSome? fun (alias,path) => do
            guard (path.items.isEmpty && "#" ++ path.root == n.text)
            return alias :: (← path.fields.isPrefixOf? fields)
          let path := ".".intercalate (named.getD (n.text :: fields))
          s!" Pass '{marker} {path}'."
      | none => s!" Bind the argument to a local place and pass it with '{marker}'."
  let issue := reason.elim "" (" " ++ ·)
  syntaxP <| Surface.parseError (site.token "") "S_CALL"
    s!"'{t.text}' declares '{formal}' at {← declarationSite callee.origin}.{issue}{hint}"

private structure Place where
  root : String
  fields : List String

private def resolvePlace (t : Token) (arg : Expr) : Compile Place := do
  let some (base,fields) := placePath arg | problem t "expected an addressable place"
  let path ← resolve (".".intercalate (base.text :: fields))
  let parts := path.splitOn "."
  return ⟨parts.head!,parts.tail!⟩

private def Place.borrowType (place : Place) (t : Token) : Compile String := do
  let some ty ← placeType place.root | problem t "expected a typed place"
  let element ← liftM <| (← get).shapes.project ty place.fields
  -- An origin annotates a slot. Embedding it in the referent would turn
  -- an invalid borrow into a malformed parent name before type checking.
  let base := (element.splitOn "@").head!
  if place.fields.isEmpty && (← get).calls.reborrows base then return base
  return "ref<" ++ base ++ ">"

/-- A variant tag gets its family from the expected type. A named record
    constructor can supply its own type when binding a fresh local. -/
private def namedConstructor? (shapes : RecordShapes) (types : TypeNames) (name : String)
    (expected : Option String) : Option (String × Option String) := do
  if let some ty := expected then
    if let .ok (record,_) := shapes.application ((ty.splitOn "@").head!) then
      if let some shape := shapes.lookup? record then
        if shape.alternatives.contains name then return (ty,some name)
        if shape.alternatives.isEmpty && shape.hostName.isNone && shape.aliasAtom.isNone && shape.indexed.isNone && (name == "." || types.resolve name == record) then
          return (ty,none)
  let name := types.resolve name
  let .ok (record,_) := shapes.application name | none
  let shape ← shapes.lookup? record
  guard (shape.alternatives.isEmpty && shape.hostName.isNone && shape.aliasAtom.isNone && shape.indexed.isNone)
  return (name,none)

inductive ConstructorFields where
  | named (tag : Option String)
  | elements (count : Nat) (ty : String)

/-- A concrete array supplies the element type even through a local alias. -/
def constructorType? (shapes : RecordShapes) (calls : Callables) (name : String)
    (expected : Option String) : Option (String × ConstructorFields) := do
  if let some (ty, tag) := namedConstructor? shapes calls.nominals name expected then
    return (ty, .named tag)
  guard (name == ".")
  let ty ← expected
  let .array n elem ← calls.storageType? ty | none
  return (ty, .elements n elem.spelling)

/-- Resolve the source of a transfer. Moving a sole field consumes its
    wrapper, so no other fields need disposal. -/
private def transfer (op : Token) (arg : Expr) : Compile (String × String × String) := do
  match arg with
  | .name n =>
    let src ← resolve n.text
    return ("move",src,(← placeType src).getD "word")
  | .field (.name n) field =>
    let src ← resolve n.text
    let some ty ← placeType src | problem n "unknown record place"
    let fields ← liftM <| (← get).shapes.fields ty
    unless fields.map (·.1) == [field.text] do
      problem field "use explicit destructuring for the other fields"
    return ("unpack",src,fields.head!.2)
  | _ => problem op "expected a place to move"

/-- Look up a scalar field without requiring storage properties like .len
    to appear in the nominal shape. -/
private def fieldType? (e : Expr) : Compile (Option String) := do
  let some (base,fields) := placePath e | return none
  nameType (String.intercalate "." (base.text :: fields))

private structure IndexedStep where
  index : Expr
  kind : String
  elem : String
  fields : List String

private structure IndexedPath where
  base : Expr
  steps : Array IndexedStep
  ty : String

private partial def indexedPath? (e : Expr) : Compile (Option IndexedPath) := do
  let (item,fields) := fieldPath e
  let .index base _ index := item | return none
  let path ← if let some ty ← fieldType? base then pure {base,steps := #[],ty : IndexedPath}
    else do
      let some path ← indexedPath? base | return none
      pure path
  let shapes := (← get).shapes
  let some (kind,elem) := shapes.indexed? path.ty | return none
  unless path.steps.isEmpty || kind == "array" || residentStore kind do return none
  let some ty ← liftM (shapes.residentField? elem fields (← get).calls.byteProperty) | return none
  return some {path with steps := path.steps.push ⟨index,kind,elem,fields⟩,ty}

private def cellFormat? (ty : Option String) : Compile (Option Core.PackedFormat) := do
  let some (.packedBytes _ fmt) := ty.bind (← get).calls.storageType? | return none
  return some fmt

private def declaredByteType? (e : Expr) : Compile (Option Core.Ty) := do
  let calls := (← get).calls
  if let some ty ← fieldType? e then return calls.storageType? ty
  let some path ← indexedPath? e | return none
  return calls.storageType? path.ty

private structure WindowSources where
  names : Array String := #[]
  roots : Std.HashSet String := {}
  projected : Bool := false

private def windowSources? (place : String → String) : Expr → WindowSources → Option WindowSources
  | .call {text := "if word", ..} ⟨[_,yes,no]⟩, acc => do
    windowSources? place no (← windowSources? place yes acc)
  | .window e .., acc => windowSources? place e acc
  | .index e .., acc | .field e _, acc => windowSources? place e {acc with projected := true}
  | .name n, acc =>
    let path := place n.text
    let name := path.takeWhile fun c => c != '.' && c != '['
    let acc := {acc with projected := acc.projected || name != path}
    if acc.roots.contains name then some acc else
      some {acc with names := acc.names.push name, roots := acc.roots.insert name}
  | _, _ => none

/-- Collect the distinct lenders in arm order, then check the live inputs once.
    Issuance checks the actual projection without executing the other arms. -/
def Callables.initialType (calls : Callables) (sig : Source.Signature) (place : String → String)
    (lookup : String → Option String) (ty : String) (e : Expr) : String := Id.run do
  unless (e matches .call {text := "if word", ..} _) && !ty.contains '@' do return ty
  let some target := calls.storageType? ty | return ty
  unless target matches .bytes | .slice _ do return ty
  let some sources := windowSources? place e {} | return ty
  let mut pending := sources.roots
  let mut anchor := target != .bytes && sources.projected
  for f in sig.entry do
    if pending.isEmpty then break
    let .slot input := f | continue
    unless input.live && pending.contains input.name do continue
    let some src := input.type.bind calls.storageType? | return ty
    if target == .bytes then
      unless src == .bytes || src.storedByteRoot do return ty
      anchor := anchor || src.storedByteRoot
    else unless target.acceptsLoanOrigin src do return ty
    pending := pending.erase input.name
  for name in pending do
    unless target == .bytes && ((lookup name).bind calls.storageType? matches some (.ref _)) do return ty
    anchor := true
  return if anchor then ty ++ "@" ++ String.intercalate "|" sources.names.toList else ty

def State.initialType (st : State) := st.calls.initialType st.signature st.path (st.types[·]?)

private def heldDescriptor? (e : Expr) : Compile (Option Core.Ty) :=
  return ← (← get).calls.heldDescriptor? declaredByteType? e

private def packedMember? (base : Expr) (tag : Token) (source : Option String := none) :
    Compile (Option (Expr × Core.PackedField)) := do
  let calls := (← get).calls
  if !calls.layoutKey tag.text then return none
  let some (root,.member f) ← calls.byteField? declaredByteType? base tag.text source | return none
  return some (root,f)

/-- Offset members use the ordinary packed read or write at the declared
    byte position. The receiver stays in place until that access. -/
private def fixedPacket? (e : Expr) : Compile (Option Expr) := do
  let .field base tag := e | return none
  let some (source,field) ← packedMember? base tag | return none
  let some offset := field.offset | return none
  let raw := Expr.field source {tag with text := field.format.spelling}
  return some (.index raw tag.toSite (.literalAt tag.toSite offset))

/-- The raw extent includes any incomplete final field. Converting a
    projected descriptor to bytes exposes that exact extent. -/
private def byteProjection? (e : Expr) (source : Option String := none) : Compile (Option (Expr × Core.Ty)) := do
  let (base,field,edit) ← match e with
    | .field base field => pure (base,field,false)
    | .unary {text := "edit",..} (.field base field) => pure (base,field,true)
    | _ => return none
  let some (root,role) ← (← get).calls.byteField? declaredByteType? base field.text source | return none
  return (role.view? edit).map (root,·)

private def byteExtent? (e : Expr) : Compile (Option (Expr × Core.Ty)) := do
  if e matches .window .. then return ← (← get).calls.byteReceiver? declaredByteType? e
  byteProjection? e

private def cellLayout? (source : Expr) : Compile (Option (Token × PackedLayout)) := do
  let format ← match source with
    | .field base tag => do
      if let some (_,member) ← packedMember? base tag then
        pure (if member.offset.isNone then some member.format else none)
      else cellFormat? (← fieldType? source)
    | .window .. => do
      pure ((← byteExtent? source).bind (·.2.packedFormat?))
    | _ => cellFormat? (← fieldType? source)
  let some fmt := format | return none
  return some (source.site.token (if fmt.isPacket then "u8" else fmt.spelling),PackedLayout.ofFormat fmt)

/-- The byte operation checks the entire field. Its implicit offset must
    still be an exact product in a wrapping arithmetic scope. -/
private def cellOffset (site : Site) (width : Nat) (ordinal : String) : Compile String := do
  if width == 1 then return ordinal
  if let some n := ordinal.toNat? then
    if n <= wordMax / width then return toString (width * n)
  let size := toString width
  let offset ← freshWord
  checkProduct site ordinal size
  arithmetic (site.token "*%") ordinal size (some offset)

private def intrinsicAvailable (name : String) : Compile Bool := do
  let s ← get
  return s.logical.isSome && !(← hasCall name) &&
    (s.shapes.lookup? (s.calls.nominals.resolve name)).isNone

private def intrinsicReflection (t : Token) : Compile Bool :=
  if t.text == "nameof" || t.text == "maskof" then intrinsicAvailable t.text else pure false

private def staticFloat (t : Token) : Compile Bool := do
  unless t.text == "static" do return false
  unless (← callTarget t.text) == "static" do return false
  intrinsicAvailable "static"

private def decimalOnly : Expr → Compile Bool
  | .name t => pure t.isDecimal
  | .call t _ => staticFloat t
  | .unary _ e => decimalOnly e
  | .binary _ a b => do
    if ← decimalOnly a then return (decimalAtom? b).isSome || (← decimalOnly b)
    return (decimalAtom? a).isSome && (← decimalOnly b)
  | _ => pure false

/-- Resolve names against the lexical types without loading or capturing the place. -/
private def fieldSpelling (site : Token) (arg : Expr) : Compile String := do
  let .field _ last := arg | problem site "nameof expects a declared record field"
  let some (root,fields) := placePath arg | problem site "nameof expects a named record place"
  let s ← get
  let some ty := s.types[(s.binding? root.text).getD root.text]? | problem root "unknown record place"
  if let .error why := s.shapes.project ty fields then problem last why
  return last.text

/-- A full window on a fixed array selected from an object view lends
    the original field. Bare indexed edits use a resident snapshot. -/
private structure ArrayWindow where
  path : IndexedPath
  elem : Core.Ty

private def arrayWindow? (e : Expr) : Compile (Option ArrayWindow) := do
  let arg := match e with | .unary { text := "edit", .. } a => a | _ => e
  let .window parent _ (.literal _ 0) (.name { text := "..", .. }) := arg | return none
  let some path ← indexedPath? parent | return none
  unless path.steps[0]?.any (·.kind == "view") do return none
  let some (.array _ elem) := (← get).calls.storageType? path.ty | return none
  return some ⟨path,elem⟩

private inductive IndexedAction where
  | read | write | project (mutable : Bool)

/-- Borrow each fixed array along the path, or a singleton for a final
    field. Core checks the enclosing representation before the projection. -/
private def accessView (site : Site) (root target : String) (steps : Array IndexedStep)
    (index : Nat → Expr → Compile String) (access : IndexedAction) (value : String) : Compile Unit := do
  let write := access matches .write | .project true
  let mut place := root
  let mut idx := "0"
  let mut loans := []
  for h : i in [:steps.size] do
    let step := steps[i]
    idx ← index i step.index
    let next := steps[i+1]?
    let last := next.isNone && (access matches .project _)
    if last || next.isSome || !step.fields.isEmpty then
      let ty := (next.map (·.elem)).getD target
      let view ← if last then pure value else freshSlot ((if write then "mutview<" else "view<") ++ ty ++ ">")
      emit site (["view.project",view,place,idx] ++ step.fields ++ ["?"])
      if last then return
      loans := view :: loans
      place := view
      idx := "0"
  if write then emit site ["view.write",place,idx,value,"?"]
  else emit site ["view.read",value,place,idx,"?"]
  for loan in loans do emit site ["drop",loan]

private def ArrayWindow.openView (window : ArrayWindow) (site : Site) (index : Expr → Compile String)
    (edit : Bool) (dest hint : Option String) : Compile String := do
  let target := ((← dest.mapM placeType).join <|> hint).bind (← get).calls.storageType?
  let mutable := edit || target.any Core.Ty.isExclusiveView
  let ty := if window.elem == .octet && target.any (·.isByteView) then
      (if mutable then Core.Ty.mutbytes else .bytes)
    else .view mutable window.elem
  if dest.isSome && target.any (·.byteCarrier != ty) then
    problem (site.token "[") s!"expected a {ty.spelling} window"
  let out ← dest.elim (freshSlot ty.spelling) pure
  let place ← resolvePlace (site.token "[") window.path.base
  captureUse place.root (if mutable then .edit else .read)
  accessView site (".".intercalate (place.root :: place.fields)) window.elem.spelling window.path.steps
    (fun _ i => index i) (.project mutable) out
  return out

private def windowOperand? (t : Token) (callee : Callable) (formal : Source.Formal)
    (mode : String) (e : Expr) (index : Expr → Compile String) : Compile (Option String) := do
  let some w ← arrayWindow? e | return none
  discard <| callInputPlace? t callee formal e.site w.path.base mode
  return some (← w.openView e.site index (mode == "edit") none formal.type)

/-- These descriptors yield a value or a byte window instead of an element address. -/
private def elementRead? (kind elem : String) : Option String :=
  if kind == "view" then some "view.read"
  else if kind == "slice" && elem == "bytes" then some "slice.get"
  else none

private def borrowIndexed (site : Site) (kind elem root idx : String)
    (dest : Option String := none) : Compile String := do
  let cell ← match dest with | some dst => pure dst | none => freshSlot ("ref<" ++ elem ++ ">")
  if kind == "mutslice" then
    let view ← freshSlot ("slice<" ++ elem ++ ">")
    emit site ["slice.view",view,root,"?"]
    emit site ["slice.get",cell,view,idx,"?"]
  else emit site [residentBorrow kind,cell,root,idx,"?"]
  return cell

/-- Follow addressed elements once. A snapshot releases the loans in reverse
    order. A call keeps the final place borrowed through its last use. -/
private def residentPlace (e : Expr) (path : IndexedPath) (index : Expr → Compile String)
    (dest : Option String := none) : Compile (Place × List String) := do
  let site := e.site
  let base ← resolvePlace (site.token "[") path.base
  captureUse base.root .read
  let mut place := base
  let mut loans := []
  for h : i in [:path.steps.size] do
    let step := path.steps[i]
    let mut parent := place.root
    if !place.fields.isEmpty then
      parent ← freshSlot (← place.borrowType (site.token "["))
      emit site (["borrow.place",parent,place.root] ++ place.fields)
      loans := parent :: loans
    let target := if i+1 == path.steps.size && step.fields.isEmpty then dest else none
    let cell ← borrowIndexed site step.kind step.elem parent (← index step.index) target
    loans := cell :: loans
    place := ⟨cell,step.fields⟩
  return (place,loans)

private def readIndexed (site : Site) (kind elem root idx out : String) (borrowed := false) : Compile Unit := do
  if let some read := elementRead? kind elem then
    emit site [read,out,root,idx,"?"]
  else
    let cell ← borrowIndexed site kind elem root idx
    emit site ["dup",out,cell]
    emit site ["drop",cell]
    if borrowed then emit site ["drop",root]

private def numericConstructor? (name : String) : Compile (Option String) := do
  (← get).shapes.numericConstructor? hasCall name

private def bitsConstructor? (target : String) : Compile (Option (String × Core.Ty)) := do
  let s ← get
  let some (spelling,name,ty) := s.shapes.bitConstructor? s.calls target | return none
  if (← nameType spelling).isSome || (← hasCall (← callTarget target)) then return none
  return some (name,ty)

private def fromRawBits (site : Site) (ty : String) (repr : Core.Ty)
    (bits : String) (dest : Option String) (expected : Option String := none) : Compile String :=
  scalarResult site ty dest expected fun dst =>
    match repr with
    | .fp p => emit site (["fp.from_bits",dst,bits] ++ if p == .binary32 then ["?"] else [])
    | .word => emit site ["set",dst,bits]
    | _ => emit site ["int.bits",dst,bits]

private def packedRead (site : Site) (precision : Option IEEE.Precision)
    (dest : Option String) (read : String → Compile Unit) : Compile String := do
  let bits ← if precision.isSome then freshWord else resultPlace dest
  read bits
  let some p := precision | return bits
  fromRawBits site p.spelling (.fp p) bits dest

private def encodingType? (ty : String) : Compile (Option Core.Ty) := do
  let s ← get
  return s.shapes.bitType? ty (s.logical.bind (·.floatParam))

private def bitOperation (site : Site) (symbol x y : String) (dst : Option String) :=
  let t := site.token symbol
  arithmetic t x y dst (wordOnly := true)

private def scalarProjection (field : Token) (part : EncodingPart) (src : Core.Ty) (x : String)
    (dest : Option String) : Compile String := do
  let some (start,width) := encodingWindow? part src | problem field "expected a fixed-width representation"
  let mask := start + width < 64
  let direct := if mask then none else dest
  let rawDest := if start == 0 then direct else none
  let bits ← if src == .word then assignSlot field.toSite rawDest x else do
    let dst ← resultPlace rawDest
    let op := if src matches .integer .. | .octet then "int.bits" else "fp.bits"
    emit field.toSite [op,dst,x]
    pure dst
  let op := bitOperation field.toSite
  let high ← if start == 0 then pure bits else op ">>" bits (toString start) direct
  if mask then return ← op "&" high (toString (2 ^ width - 1 : Nat)) dest
  return high

private def encodedWindow? : Expr → Option (Expr × Token × Expr × Expr)
  | .index (.field value field) site first =>
    if field.text == "bits" then some (value,field,first,.literalAt site 1) else none
  | .window (.field value field) _ first count =>
    if field.text == "bits" then some (value,field,first,count) else none
  | _ => none

/-- Distinguish scalar selectors from sequence fields without evaluating
    the receiver or start. An omitted start needs no shift. -/
private def bitField? (typeOf : Expr → Compile String) (e : Expr) : Compile (Option (Site × Expr × Option Expr × Nat)) := do
  let some (value,field,first,count) := encodedWindow? e | return none
  unless (← encodingType? (← typeOf value)).isSome do return none
  let .literal _ width := count | problem field "expected a constant bit count"
  if width > 64 then problem field "bit count exceeds word width"
  let start := if first matches .literal {text := "..", ..} 0 then none else some first
  return some (field.toSite,.field value field,start,width)

private def tableKind? (t : Token) : Compile (Option TableKind) := do
  if (← nameType t.text).isSome then return none
  if let some kind := (← get).tables[t.text]? then return some kind
  column? t

private def borrowedPath? (t : Token) (e : Expr) : Compile (Option IndexedPath) := do
  let some path ← indexedPath? e | return none
  if path.steps[0]?.any (fun s => (elementRead? s.kind s.elem).isSome) then
    problem t "expected an addressable resident"
  return some path

/-- A declared destination supplies the result type even when the record's
    definition lives in another module. Core checks access and loan origin. -/
private def Place.borrow (p : Place) (t : Token) (dest : Option String) : Compile String := do
  let out ← match dest with
    | some dst => pure dst
    | none => freshSlot (← p.borrowType t)
  let through := (← placeType p.root).any (← get).calls.reborrows
  if p.fields.isEmpty && !through then emit t.toSite ["ref.local",out,p.root]
  else emit t.toSite (["borrow.place",out,p.root] ++ p.fields)
  return out

structure ResolvedCall where
  target : Token
  args : Array Expr
  callee : Callable

/-- Method syntax supplies the receiver as the first argument to an ordinary
    procedure. Resolve it before choosing a result context. -/
def receiverCall? (t : Token) (args : Array Expr) : Compile (Option ResolvedCall) := do
  unless (← get).logical.isSome do return none
  let calls := (← get).calls
  let observe (receiver : Core.Ty) (method : String) : Compile Unit :=
    modify fun s => {s with memberLookups := s.memberLookups.insert (receiver,method)}
  let findCall (name : String) : Compile (Option String) := do
    let target ← callTarget name
    return if ← hasCall (Source.Targets.name target) then some target else none
  if let some method := t.indexedMethod? then
    let some place := args[0]? | return none
    let some path ← indexedPath? place | return none
    let some target ← calls.methodTarget? path.ty method true findCall observe | return none
    let token := {t with text := target}
    return (← lookupCall token).map fun c =>
      let mode := calls.receiverMode c path.ty
      let arg := if mode.isEmpty then place else Expr.unary (place.site.token mode) place
      ⟨token,args.set! 0 arg,c⟩
  let indexedType := fun place => do return (← indexedPath? place).map (·.ty)
  let some (receiver,target) ← calls.receiverTarget? t (← get).cursor nameType indexedType findCall observe | return none
  let token := {t with text := target}
  return (← lookupCall token).map fun c =>
    let (recv,mode) := calls.receiverInput c receiver
    let arg := if mode.isEmpty then recv else Expr.unary (t.toSite.token mode) recv
    ⟨token, #[arg] ++ args, c⟩

def resolveCall? (t : Token) (args : Array Expr) (expression := true) : Compile (Option ResolvedCall) := do
  if t.text == "." then return none
  if t.indexedMethod?.isSome then return ← receiverCall? t args
  let token := {t with text := ← callTarget t.text}
  if t.text.contains '.' && !(← hasCall (Source.Targets.name token.text)) then
    if let some c ← receiverCall? t args then return some c
  return (← lookupCall token expression).map fun c => ⟨token, args, c⟩

def expressionCall? (expr : Expr) (scalar := true) : Compile (Option ResolvedCall) :=
  match expr with
  | .propagate _ e => expressionCall? e scalar
  | .call t args => resolveCall? t args scalar
  | _ => pure none

private def ResolvedCall.operands (call : ResolvedCall) : Compile (Array Expr) := do
  let ⟨t,args,callee⟩ := call
  let inputs := callee.inputs
  let args ← if args.any rangeArgument then do
    unless callee.logical do problem t "forwarded expression inputs require a logical signature"
    let s ← get
    let mode := s.calls.forwardedMode callee (fun n => s.types[s.path n]?)
    let expanded ← expandArguments t args.toList inputs (·.name) mode (·.byValue) callee.frame.logical
    pure expanded.toArray
  else if args.size < inputs.length then
    pure (args ++ (callee.defaultInputs t.toSite args.size).toArray)
  else pure args
  unless inputs.length == args.size do
    if let some values := callee.frame.logical.bind (·.defaults?) then
      problem t s!"{t.text} expects {inputs.length - values.length} to {inputs.length} inputs"
    problem t s!"{t.text} expects {inputs.length} inputs"
  return args

private def editedOperands (backing? : Option InputEdits.Backing)
    (t : Token) (args : Array Expr) : Compile (List (Option String)) := do
  let some call ← resolveCall? t args
    | return InputEdits.unresolved (← get).shapes t args
  -- An intrinsic can use the spelling of a worker with a different
  -- signature. Only a valid application can edit its named inputs.
  let s ← get
  let .ok inputs _ := call.operands s | return [none]
  let captures := (s.localCalls[call.target.text]?.map (·.actuals)).getD []
  return InputEdits.targets backing? s.path call.callee inputs.toList captures

private def isProducer : Expr → Bool
  | .propagate _ (.call ..) => true
  | .propagate _ arg => isProducer arg
  | e@(.call ..) => (PackedLayout.access? e).isNone
  | _ => false

/-- The input of a field, index or window may come from a producer call. -/
private def producer? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .unary {text := "&", ..} arg => producer? arg
  | .unary {text := "edit", ..} arg => if clipped arg then producer? arg else none
  | .field base _ | .index base .. | .window base .. =>
    if isProducer base then some (base,e) else producer? base
  | _ => none

private def selectFrom (slot : Expr) : Expr → Expr
  | .unary op arg => .unary op (selectFrom slot arg)
  | .field base field => .field (selectFrom slot base) field
  | .index base site index => .index (selectFrom slot base) site index
  | .window base site start count => .window (selectFrom slot base) site start count
  | _ => slot

/-- Rebuild nested cuts inside out. Bind each intermediate descriptor
    at its own cut, before evaluating the next pair of coordinates. -/
private def bindCuts (bind_ : Expr → Compile Expr) : Expr → Compile Expr
  | .field base key => return .field (← bindCuts bind_ base) key
  | .window parent site first count => do
    let base ← if clipped parent then bind_ (← bindCuts bind_ parent) else pure parent
    return .window base site first count
  | e => pure e

/-- Resolve a producer's scalar context before evaluating its inputs.
    Final admission uses the actual places at the call's operand position. -/
private def ResolvedCall.resultHint? (call : ResolvedCall) (typeOf : Expr → Compile String) : Compile (Option String) := do
  let mut c := call.callee
  unless c.typeParams.isEmpty do
    let args ← call.operands
    let mut evidence := #[]
    for (f,e) in c.inputs.zip args.toList do
      let ty ← typeOf e
      evidence := evidence.push (f,ty)
    let .ok resolved := (← get).calls.inferExpression c evidence none | return none
    c := resolved
  let [out] := c.successResults | return none
  return out.type <|> c.frame.resultType out.name

/-- Preserve binary promotion, ordering and effects at each step of a longer extremum. -/
private def extremumOperands (t : Token) (args : Array Expr) : Array Expr :=
  if args.size <= 2 then args else
    let left := args.foldl (fun x y => .call t #[x,y]) args[0]! 1 (args.size - 1)
    #[left,args.back!]

private partial def bindingHint (projecting : Bool) (e : Expr) : Compile String := do
  let projecting := projecting || (producer? e).isSome
  let bindingType := bindingHint projecting
  if let some selected ← fixedPacket? e then return ← bindingType selected
  if let some (_,ty) ← byteProjection? e then return ty.spelling
  if (← bitField? bindingType e).isSome then return "word"
  if let some ty ← hostType? e then return ty
  match e with
  | .propagate _ v => return ← bindingType v
  | .window parent site .. | .unary { text := "edit", .. } (.window parent site ..) =>
    if let some w ← arrayWindow? e then
      return (Core.Ty.view (e matches .unary ..) w.elem).spelling
    let some (_,ty) := (← get).calls.window? (← bindingType parent) (e matches .unary ..)
      | problem (site.token "[") "expected a contiguous sequence"
    return ty
  | .name n =>
    if n.isDecimal then return "f64"
    return (← nameType n.text).getD "word"
  | .field base field =>
    if let some path ← indexedPath? e then return path.ty
    if let some ty ← fieldType? e then return ty
    if projecting then
      let owner ← bindingType base
      if let some (_,f) ← packedMember? base field (some owner) then
        if f.offset.isSome then return (PackedLayout.ofFormat f.format).valueType
      if (EncodingPart.ofName? field.text).isSome && (← encodingType? owner).isSome then return "word"
      if let .ok ty := (← get).shapes.project owner [field.text] then return ty
      if let some (_,ty) ← byteProjection? e (some owner) then return ty.spelling
  | .index base .. =>
    if let some (_,fmt) ← cellLayout? base then return fmt.valueType
    if let .name t := base then
      match ← tableKind? t with
      | some (.floating p) => return p.spelling
      | some (.bytes _) => return "bytes"
      | _ => pure ()
    if let some ty ← fieldType? base then
      if let some (_,elem) := (← get).shapes.indexed? ty then return elem
    if let some path ← indexedPath? e then return path.ty
    if let some fmt := PackedLayout.access? base then return fmt.valueType
    if projecting then
      let ty ← bindingType base
      if let some fmt ← cellFormat? (some ty) then return (PackedLayout.ofFormat fmt).valueType
      if let some (_,elem) := (← get).shapes.indexed? ty then return elem
  | .binary op x y =>
    if (comparison? op.text).isNone then
      let operand := bindingHint (projecting || commonArithmetic op.text)
      return (← get).shapes.operandType x y (← operand x) (← operand y) (commonArithmetic op.text)
  | .call t args =>
    if let some ty ← heldDescriptor? e then return ty.spelling
    if ← staticFloat t then return "f64"
    let target ← callTarget t.text
    if ← intrinsicReflection {t with text := target} then return if target == "nameof" then "bytes" else "word"
    if let some (ty,_) ← bitsConstructor? t.text then return ty
    if extremum target && !(← hasCall target) then
      if let #[a,b] := extremumOperands t args then
        let s ← get
        if let some ty := s.shapes.extremum? s.ambientArithmetic a b (← bindingHint true a) (← bindingHint true b) then return ty
    if let some ty ← numericConstructor? target then return ty
    if projecting then
      if let some call ← resolveCall? t args then
        if let some ty ← call.resultHint? bindingType then return ty
    if let .ok (some call) := (← get).calls.lookup target then
      if let [out] := call.successResults then
        if let some ty := out.type then
          if ty == "f32" || ty == "f64" then return ty
    if let some (ty,_) := constructorType? (← get).shapes (← get).calls t.text none then return ty
  | .unary op arg =>
    if op.text == "&" then
      if projecting && (producer? arg).isSome then
        return "ref<" ++ ((← bindingType arg).splitOn "@").head! ++ ">"
      if let some path ← borrowedPath? op arg then return "ref<" ++ path.ty ++ ">"
      return ← (← resolvePlace op arg).borrowType op
    if op.text == "move" then return (← transfer op arg).2.2
    if op.text == "~" then return ← bindingHint true arg
    if op.text == "-" || (projecting && op.text == "edit") then return ← bindingType arg
  | _ => pure ()
  return "word"

def bindingType := bindingHint false

private def canBeNegative (e : Expr) : Compile Bool :=
  return (← get).shapes.canBeNegative (← bindingHint true e)

private structure TestedCall where
  outputs : List (String × String)
  accepted : String
  refused : String

private inductive Destination where
  | temporary
  | place (name : String)
  | word (name : String)
  | bind (token : Token) (lexical : Bool)
  | forwarded (token : Token)

private def Destination.locate (d : Destination) (ty : String) : Compile String :=
  match d with
  | .temporary => do
    let slot ← freshSlot ty
    modify fun s => {s with newlyDeclared := slot :: s.newlyDeclared}
    return slot
  | .place n => pure n
  | .word n => do if ← isFixedInteger ty then freshSlot ty else pure n
  | .bind token true => declare token ty
  | .forwarded token | .bind token false => bindLocal token ty

private def Destination.expectedType : Destination → Compile (Option String)
  | .temporary => pure none
  | .place name | .word name => placeType name
  | .bind t true => do return (← get).placeTypes.named[t.text]?
  | .forwarded t | .bind t false => do return (← nameType t.text) <|> (← get).placeTypes.named[t.text]?

/-- Each store selects one resident. Capture its index on first use,
    before any later effects. -/
private structure Resident where
  parent? : Option Nat
  store : String
  ty : String
  coordinate : Option String
  index : String
  elem : String
  paths : List (String × List String) := []
  deriving Inhabited

private structure Residents where
  rows : Array Resident := #[]
  windows : ResidentWindows := {}

/-- Split at each subscript. Fields before the first index belong to the
    root. Subsequent fields are relative to the selected element. -/
private partial def Resident.path (arg : Expr) (steps : List (Expr × List String) := []) :
    Expr × List (Expr × List String) :=
  match fieldPath arg with
  | (.index root _ index, fields) => Resident.path root ((index,fields) :: steps)
  | _ => (arg,steps)

private def Resident.select (previous : Array Resident) (eval : Expr → Compile String)
    (t : Token) (c : Callable) (f : Source.Formal) (arg : Expr) (mode : String) : Compile (Array Resident × Nat) := do
  let (base,steps) := Resident.path arg
  discard <| callInputPlace? t c f arg.site base mode
  let place ← resolvePlace t base
  captureUse place.root .edit
  let mut rs := previous
  let mut parent? := none
  let mut path := place.root :: place.fields
  for (index,fields) in steps do
    let store := String.intercalate "." path
    let names := (← get).path
    let coord := match index with
      | .name n => some (names n.text)
      | .literal _ n => some (toString n)
      | _ => none
    if let some i := rs.findIdx? (fun r => r.parent? == parent? && r.store == store) then
      unless coord.isSome && rs[i]!.coordinate == coord do
        problem t "indexed edits of one store must share one named or literal index"
      parent? := some i
    else
      let ty ← match parent? with
        | none => pure ((← fieldType? base).getD "")
        | some i => liftM <| (← get).shapes.project rs[i]!.elem path
      let some elem := (← get).calls.residentType? ty | problem t "expected editable indexed storage"
      let value ← eval index
      let saved ← freshWord
      emit index.site ["set",saved,value]
      rs := rs.push {parent?,store,ty,coordinate := coord,index := saved,elem}
      parent? := some (rs.size - 1)
    path := fields
  let some i := parent? | problem t "expected an indexed place"
  return (rs.modify i (fun r => {r with paths := (f.name,path) :: r.paths}),i)

private partial def Resident.coordinates (rs : Array Resident) (r : Resident) : List String :=
  r.index :: r.parent?.elim [] (fun i => Resident.coordinates rs rs[i]!)

/-- Build the innermost call first. A leaf supplies its whole resident.
    An enclosing editor projects its child stores and any sibling fields
    together, so no worker receives both a parent and part of that parent. -/
private def Residents.operation (inputs : Residents) (t : Token) (callee : Callable)
    (actuals : List String) : Compile (List String) := do
  let ⟨rs,cuts⟩ := inputs
  let formals := callee.frame.formals
  if !callee.preflightRefusal || (← get).localCalls.contains t.text then
    problem t "indexed edits require a logical procedure with no fresh outputs on refusal"
  let mut rows := []
  let mut row := "resident"
  let mut children := Array.replicate rs.size ([] : List (String × String))
  for r in rs, i in [:rs.size] do
    while formals.any (fun f => f.name == row || f.name == row ++ "_index") do row := row ++ "_"
    rows := (i,row,r) :: rows
    if let some parent := r.parent? then
      children := children.modify parent ((row,r.store) :: ·)
    row := row ++ "_"
  let leaves := rows.filter fun (i,_,_) => children[i]!.isEmpty
  let projection := fun (f : Source.Formal) => leaves.findSome? fun (_,n,r) =>
    (r.paths.lookup f.name).map fun path => cuts.address f.name (String.intercalate "." (n :: path))
  let kept := (formals.zip actuals).filter fun (f,_) => (projection f).isNone
  let live := fun name ty => ({name,type := some ty,live := true} : Source.Formal)
  let mut inputs := leaves.map (fun (_,n,r) => (live n r.elem,n)) ++
    (kept.map fun (f,a) => ({f with type := f.type <|> callee.frame.resultType f.name},a)) ++
    cuts.operands.map fun (name,v) => (live name "word",v)
  let mut args := formals.map fun f => (projection f).getD f.name
  let mut inner? := none
  for (i,n,r) in rows do
    let mut rest := inputs.tail
    if !children[i]!.isEmpty then
      let members := children[i]! ++ r.paths.map fun (k,fs) => (k,String.intercalate "." fs)
      rest := inputs.filter fun (f,_) => (members.lookup f.name).isNone
      args := args.map fun name => match members.lookup name with
        | none => name
        | some "" => cuts.address name n
        | some path => cuts.address name (n ++ "." ++ path)
    let slots := live n r.elem :: rest.map Prod.fst
    let sig : Source.Signature :=
      {entry := slots.map Source.Field.slot, ok := callee.editorExit slots, err := callee.editorExit slots false}
    let action := match inner? with
      | none => Source.Instruction.invoke ⟨t.text,Source.Call.parse args,.propagate⟩
      | some target => .text (["edit.call",target] ++ args ++ ["?"])
    let identity := String.intercalate "\n" (action.words ++ slots.map (fun f => f.type.getD "word"))
    let suffix := "call_" ++ toString (← get).helpers.size
    let whole := leaves.length == 1 && inner?.isNone && cuts.suffixes.isEmpty
    let moduleKey? := callEditorKey? (← get).calls t.text r.elem args whole
    let worker ← internWorker .exchange suffix (identity := identity) (moduleKey? := moduleKey?) fun name parent => do
      let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
      let body := #[{site with content := action},{site with content := .text ["return","ok"]}]
      return Source.Declaration.worker site name.declaration sig body
    if i == 0 then
      return ["edit.call",worker.target,r.store,r.index] ++ rest.map Prod.snd
    let index := n ++ "_index"
    args := [n,index] ++ rest.map (·.1.name)
    inputs := rest ++ [(live n r.ty,r.store),(live index "word",r.index)]
    inner? := some worker.target
  problem t "expected a selected resident"

private def inferResultStorage (residents : Residents) (t : Token) (c : Callable) (args : Std.HashMap String String)
    (dests : Option (Array Destination)) (expected : Option String) : Compile Callable := do
  if c.typeParams.isEmpty then return c
  let mut evidence := #[]
  for f in c.inputs do
    if let some (elem,fields) := residents.rows.findSome? (fun r => (r.paths.lookup f.name).map (r.elem,·)) then
      let ty ← liftM <| (← get).shapes.project elem fields
      evidence := evidence.push (f,residents.windows.input (← get).calls f.name ty (c.mode f == .edit))
      continue
    let name := args.get! f.name
    if let some ty ← placeType name then evidence := evidence.push (f,ty)
    else if name.front.isDigit then evidence := evidence.push (f,"word")
  if let some ds := dests then
    for (f,d) in c.successResults.toArray.zip ds do
      if let some ty ← d.expectedType then evidence := evidence.push (f,ty)
  match (← get).calls.inferExpression c evidence expected with
  | .ok resolved => pure resolved
  | .error why => problem t s!"{t.text}: {why}"

/-- A later operand can refuse while earlier unnamed fields are live.
    Packing transfers them all and ends their temporary cleanup. -/
private def stageFields (build : Compile (List String)) : Compile (List String) := do
  let enclosing := (← get).closing
  let operands ← build
  modify fun s => {s with closing := enclosing}
  return operands

private def retainField (s : Site) (ty value : String) : Compile String := do
  let ctx ← get
  unless ctx.calls.canForget ctx.shapes ty do
    closeOnExit s ["drop",value] false
  return value

private partial def zeroField (s : Site) (layout : ZeroShape) (dest : Option String := none) : Compile String := do
  let out ← if let some dst := dest then pure dst else freshSlot layout.ty
  match layout with
  | .scalar _ k =>
    let init := match k with
      | .boolean => ["bool-set",out,"false"]
      | .fp _ => ["fp.from_bits",out,"0"]
      | .word => ["set",out,"0"]
      | _ => ["int.set",out,"0"]
    emit s init
  | .factory _ ctor => emit s ["call",ctor,out,"?"]
  | .store _ kind => emit s [kind ++ ".init",out,"0","?"]
  | .array _ child => emit s ["array.fill",out,← zeroField s child]
  | .freshArray ty child =>
    let storage := "array<" ++ ty ++ ",prefix>"
    let cursor ← freshSlot storage
    let again ← freshLabel
    emit s ["array.begin",cursor]
    mark s again
    discard <| stageFields do
      discard <| retainField s storage cursor
      let item ← retainField s child.ty (← zeroField s child)
      emit s ["prefix.put",cursor,item,"?"]
      return []
    emit s ["array.close",out,cursor,"else",again]
  | .record _ members =>
    let operands ← stageFields <| members.mapM fun child => do
      retainField s child.ty (← zeroField s child)
    emit s (["pack",out] ++ operands)
  return out

def movedField? : Expr → Option Token
  | .unary op (.name src) => if op.text == "move" then some src else none
  | _ => none

/-- Fresh fields of an unscoped value have separate homes and hold no loans
    on the destination. Publish them together after the last field succeeds. -/
def constructorDestination? (ty : String) (expected dest : Option String) (moves : Bool) : Option String :=
  if expected == some ty && !ty.contains '@' && !moves then dest else none

/-- Evaluate fields from left to right before packing. A named moved field
    stays in its source until every fallible operand has succeeded. -/
private def construct? (evalField : Expr → String → Bool → Compile String)
    (t : Token) (args : Array Expr) (expected : Option String)
    (dest : Option String) (checked : Bool) : Compile (Option String) := do
  let ctx ← get
  let some (ty,layout) := constructorType? ctx.shapes ctx.calls t.text expected | do
    if t.text == "." then problem t ".(...) needs an expected record type or fixed array type"
    return none
  let (tag,items) ← match layout with
    | .named tag =>
      let (fields,defaults) ← liftM <| ctx.shapes.constructorFields ty tag
      let target := constructorCall? defaults
      let args ← match constructorOperands t.toSite defaults fields args.toList id (fun _ e => e) id with
        | .ok xs => pure xs
        | .error msg => problem t msg
      let args ← if args.any rangeArgument then expandArguments t args fields (·.1) (target := target)
        else pure args
      unless args.length == fields.length do problem t "wrong number of record fields"
      pure (tag, args.zip (fields.map Prod.snd))
    | .elements n elem =>
      unless args.size == n && !args.any rangeArgument do problem t s!"{ty} requires {n} positional elements"
      pure (none, args.toList.map (·, elem))
  let operands ← stageFields <| items.mapM fun (arg,fieldType) => do
    if let some src := movedField? arg then return ← resolve src.text
    let field ← freshSlot fieldType
    discard <| evalField arg field (checked && tag.isNone)
    retainField arg.site fieldType field
  let moves := items.any fun (arg,_) => (movedField? arg).isSome
  let target := constructorDestination? ty expected dest moves
  let result ← target.elim (freshSlot ty) pure
  let head := match tag with
    | none => ["pack",result]
    | some name => ["inject",result,name]
  emit t.toSite (head ++ operands)
  let some dst := dest | return some result
  if result != dst then emit t.toSite ["move",result,dst]
  return some dst

/-- A plain scalar name still denotes its place. Read it now when
    evaluating a later operand could write that place. Compound values
    already have temporary storage. Edit, move and loan operands retain
    their identity across evaluation of the other arguments. -/
private def namesScalar : Expr → Bool
  | .name t => !t.isDecimal
  | .window (.field _ {text := "bits", ..}) _ (.literal {text := "..", ..} 0) (.literal _ 64) => true
  | .field .. => true
  | .propagate _ e => namesScalar e
  | .call n _ => n.text == "Word" || n.text == "word"
  | _ => false

private def snapshot (e : Expr) (src : String) (later : Bool) : Compile String := do
  unless later && namesScalar e do return src
  let some ty ← placeType src | return src
  unless (← get).isScalar ty do return src
  let dst ← freshSlot ty
  emit e.site [if (← get).shapes.isWord ty then "set" else "dup",dst,src]
  return dst

def hold (e : Expr) (src : String) (later : Bool) : Compile String :=
  Observe.read src (snapshot e src later)

/-- A scalar actual needs a snapshot only before an editing operand.
    Looking up a conversion also records the negative call observation. -/
private def editsInput (e : Expr) : Compile Bool := do
  let s ← get
  let bound := fun target => do
    if s.localCalls.contains target then return true
    hasCall target
  if s.logical.isSome then s.shapes.editsInput e callTarget bound else pure (mayEdit e)

private def editsStorage (resident : Bool) (src index : Expr) : Compile Bool := do
  unless ← editsInput index do return false
  let s ← get
  let backing : InputEdits.Backing := ⟨s.calls, s.shapes.placeType? s.types⟩
  InputEdits.affects s.path backing s.isScalar resident (editedOperands (some backing)) src index

/-- An operand before the last possible edit must be read early.
    Index zero has no predecessor, so it also represents no later edits. -/
@[inline] private def lastInputEdit (xs : Array α) (input : α → Expr)
    (edits : Expr → Compile Bool := editsInput) : Compile Nat := do
  for h : j in [1:xs.size] do
    have : 1 ≤ j ∧ j < xs.size := ⟨h.1, h.2.1⟩
    let i := xs.size - j
    if ← edits (input xs[i]) then return i
  return 0

/-- A move into a temporary vacates only its source. Keeping unrelated
    indices in place preserves the connection between a load and an edit. -/
private def holdBefore (e : Expr) (src : String) (next : Expr) : Compile String := do
  if let .unary op item := next then
    if op.text == "move" then
      let (_,moved,_) ← transfer op item
      return ← hold e src ((src.splitOn ".").head? == (moved.splitOn ".").head?)
  hold e src (← editsInput next)

/-- A named parent retains its lexical aliases. An indexed parent already
    has a resident loan, so its indices must not be evaluated again. -/
private def windowCount (parent : Expr) (resident : String) (count : Expr) (captured := false) : Expr :=
  let end_ := count.windowEnd?
  if end_.getD count matches .name {text := "..", ..} then
    let base := if captured || (placePath parent).isSome then parent else .name (count.site.token resident)
    let len := Expr.field base (count.site.token "len")
    if end_.isSome then .windowEnd (count.site.token "..") len else len
  else count

/-- Preserve a shared cut or literal length for disjoint loans. -/
private def intervalLength (site : Site) (first stop : String) : Compile String := do
  if first == "0" then return stop
  if let some lo := first.toNat? then
    if let some hi := stop.toNat? then
      if lo ≤ hi && hi ≤ wordMax then return toString (hi - lo)
  emit site ["le",first,stop,"?"]
  arithmetic (site.token "-%") stop first

private abbrev WindowCaptures := Std.HashMap (String × Nat) String

/-- Adjacent windows must share the captured cut, including its stride.
    Any editing operand between them ends that sharing. -/
private def windowBounds (eval : Expr → Compile String) (first count : Expr)
    (later : Bool) (saved : WindowCaptures) (stride : Nat) : Compile (String × String × WindowCaptures) := do
  let mut saved := saved
  let mut bounds := #[]
  let mut scales := #[]
  for (e,keep) in [(first,later || mayEdit count),(count,later)] do
    let src ← if let some stop := e.windowEnd? then do
      intervalLength e.site bounds[0]! (← eval stop)
    else eval e
    if mayEdit e then saved := {}
    let mut bound := src
    if keep && src.toNat?.isNone then
      if let some copy := saved[(src,1)]? then bound := copy
      else
        bound ← Observe.read src do
          let dst ← freshWord
          emit e.site ["set",dst,src]
          return dst
        saved := saved.insert (src,1) bound
    else bound ← Observe.read src (pure src)
    bounds := bounds.push bound
    -- If the count edits the cut, the earlier captured offset is still
    -- valid for this window. Later windows must see the edit.
    if stride != 1 then scales := scales.push (e.site,saved[(bound,stride)]?)
  -- Evaluate both user operands before the checked byte conversion.
  for ((site,known),i) in scales.zipIdx do
    let key := (bounds[i]!,stride)
    if let some offset := known then bounds := bounds.set! i offset
    else
      let offset ← cellOffset site stride key.1
      bounds := bounds.set! i offset
      if key.1.toNat?.isNone then saved := saved.insert key offset
  return (bounds[0]!,bounds[1]!,saved)

private def windowActual (eval : Expr → Compile String) (root : String) (first count : Expr)
    (later : Bool) (saved : WindowCaptures) : Compile (String × WindowCaptures) := do
  let stride := (← cellFormat? (← nameType root)).elim 1 (·.layout.bytes)
  let (a,n,next) ← windowBounds eval first count later saved stride
  return (root ++ "[" ++ a ++ "," ++ n ++ "]",next)

private def Residents.add (inputs : Residents) (eval : Expr → Compile String)
    (t : Token) (c : Callable) (f : Source.Formal) (arg : Expr) (mode : String)
    (later : Bool) (saved : WindowCaptures) : Compile (Residents × WindowCaptures) := do
  let root := residentRoot arg
  let (rows,i) ← Resident.select inputs.rows eval t c f root mode
  let saved := if mayEdit root then {} else saved
  let .window _ _ first count := arg | return ({inputs with rows},saved)
  let parent := capturedParent root (Resident.coordinates rows rows[i]!)
  let width := windowCount parent "" count true
  let stride := (← cellFormat? (← fieldType? root)).elim 1 (·.layout.bytes)
  let (from_,n,next) ← windowBounds eval first width later saved stride
  return (⟨rows,inputs.windows.add c f.name from_ n⟩,next)

private def sharedSequence? (e : Expr) (formal : String) (index : Expr → Compile String) : Compile (Option String) := do
  unless (e matches .field .. | .index ..) &&
      ((← get).calls.storageType? formal).any (fun dst => dst.byteCarrier matches .bytes | .view false _ | .slice _) do
    return none
  let sequence := (← get).calls.viewStorage
  if (placePath e).isSome then
    let place ← resolvePlace (e.site.token "") e
    let path := String.intercalate "." (place.root :: place.fields)
    unless (← placeType path).any sequence do return none
    captureUse place.root .read
    return some path
  let some path ← indexedPath? e | return none
  -- Granting an implicit loan changes what other arguments may edit.
  -- Keep the lexical boundary even when a value read could avoid a copy.
  unless sequence path.ty && !path.steps[0]?.any (·.kind == "view") &&
      !(path.steps.extract 1 path.steps.size).any (mayEdit ·.index) do return none
  let (place,_) ← residentPlace e path index
  return some (String.intercalate "." (place.root :: place.fields))

private def wholeOctets (src : Expr) (site : Site) (ty : Core.Ty) : Expr :=
  let count := match ty.referent with
    | .array count _ => if (placePath src).isNone then .name (site.token "..") else .literalAt site count
    | _ => .field src (site.token "len")
  Expr.window src site (.literalAt site 0) count

private def inputOperand (a : Expr) : Expr × String :=
  match a with
  | .unary op e => if ["edit","move","&"].contains op.text then (e,op.text) else (a,"")
  | _ => (a,"")

mutual
  /-- Borrow an octet sequence once for a packed access. A selected
      window must fit before the relative offset is evaluated. -/
  private partial def withPackedView (base : Expr) (editing : Bool)
      (access : String → String → Compile Unit) : Compile Unit := do
    let base := ((← byteProjection? base).map Prod.fst).getD base
    let src := wireSource base
    let projection ← byteProjection? src
    let src := (projection.map Prod.fst).getD src
    let site := base.site
    let name := site.token "["
    let root? ← (placePath src).mapM fun (n,fields) => do
      let place := {n with text := ".".intercalate (n.text :: fields)}
      if editing then writablePlace place else resolve place.text
    let some ty ← declaredByteType? src | problem name "unknown packed field source"
    unless root?.isSome || (ty matches .array _ .octet) || (base matches .window ..) && ty == .bytes do
      problem name "packed fields require an array of u8"
    unless Callables.byteStorage ty do
      problem name "packed fields require a contiguous sequence of u8"
    if editing && ty.isLoan && !ty.isExclusiveView then
      problem name s!"'{root?.getD name.text}' is shared. A packed write needs editable storage."
    let (carrier,op) := Callables.packedCarrier (if projection.isSome || root?.isNone then .bytes else ty) editing
    if !(base matches .window ..) && Callables.directPacked ty then
      if let some root := root? then return ← access root op
    let range := if base matches .window .. then base else wholeOctets src site ty
    let window ← freshSlot carrier
    discard <| value (if editing then .unary (site.token "edit") range else range) (some window)
    access window op
    emit site ["drop",window]

  /-- A fixed array is a value. As with nested element reads, retain that
      value when evaluating the subscript can replace the selected row. -/
  private partial def withPackedRead (base index : Expr)
      (access : String → String → Compile Unit) : Compile Unit := do
    let source := ((← byteProjection? base).map Prod.fst).getD base
    if let some ty@(.array _ .octet) ← declaredByteType? source then
      if ← editsStorage false source index then
        let snapshot ← value source (some (← freshSlot ty.spelling))
        withPackedView (.name (base.site.token snapshot)) false access
        emit base.site ["clear",snapshot]
        return
    withPackedView source false access

  /-- Keep typed carriers when projecting or forwarding an argument. Convert a
      bool at the use that needs its zero-or-one word representation. -/
  private partial def word (e : Expr) (dest : Option String := none) (expected : Option String := none) : Compile String := do
    let result ← value e dest expected
    if dest.isSome || !(← isBoolean (some result)) then return result
    let dst ← freshWord
    emit e.site ["bool-word",dst,result]
    return dst

  /-- Word inputs take the completed value. Keep each operation in
      its operand domain, then widen if every value fits. -/
  private partial def wordInput (e : Expr) : Compile String :=
    word e none (some "word")

  /-- A storage coordinate can be signed. Evaluate the entire index
      before requiring a nonnegative word for the access. -/
  private partial def coordinateInput (e : Expr) : Compile String := do
    let src ← wordInput e
    unless (← placeType src).any (← get).shapes.canBeNegative do return src
    let dst ← freshWord
    integerInto e.site none dst src
    return dst

  private partial def readPath (e : Expr) (path : IndexedPath) (dest : Option String) : Compile String := do
    let out ← match dest with | some d => pure d | none => freshSlot path.ty
    -- Each loan checks its outer coordinate before the next index runs.
    -- Copy the parent only if a later index could replace its storage.
    if (← lastInputEdit path.steps IndexedStep.index (editsStorage true e)) == 0 then
      if path.steps[0]?.any (·.kind == "view") then
        let place ← resolvePlace (e.site.token "[") path.base
        let root := String.intercalate "." (place.root :: place.fields)
        accessView e.site root path.ty path.steps (fun _ idx => coordinateInput idx) .read out
      else
        let (place,loans) ← residentPlace e path coordinateInput
        if place.fields.isEmpty then emit e.site ["dup",out,place.root]
        else emit e.site (["read.place",out,place.root] ++ place.fields)
        for loan in loans do emit e.site ["drop",loan]
    else
      let (item,fields) := fieldPath e
      if fields.isEmpty then
        let .index base s idx := item | problem (e.site.token "[") "expected indexed place"
        let row ← word base
        readIndexed s "array" path.ty row (← coordinateInput idx) out
        emit s ["clear",row]
      else
        let row ← word item
        emit e.site (["read.place",out,row] ++ fields)
        emit e.site ["clear",row]
    return out

  private partial def intOperand (e other : Expr) (dest : Option String := none) : Compile String := do
    -- Keep a direct array field in place when both operands are reads.
    -- An effectful operand still observes the ordinary evaluation order.
    if (e matches .field ..) && !mayEdit other then
      if let some (base, fields) := placePath e then
        let place ← resolve (".".intercalate (base.text :: fields))
        if let some (.array ..) := (← placeType place).bind (← get).calls.comparableSequence? then
          return place
    let explicit ← decimalOnly e
    if explicit || (decimalAtom? e).isSome then
      let ty := (← dest.mapM floatType?).join
      if explicit then
        if let some ty := ty then return ← value e (some (← freshSlot ty))
      let peer ← bindingType other
      if let some peer := (← get).shapes.floatName? peer then
        return ← value e (some (← freshSlot (ty.getD peer)))
    if let .unary sign (.literal _ n) := e then
      if sign.text == "-" && ((← dest.mapM integerType?).join.isSome || (← isFixedInteger (← bindingHint true other))) then
        return "-" ++ toString n
    word e

  private partial def pair (lhs rhs : Expr) (dest : Option String := none) (compared := false)
      (mixed := false) : Compile (String × String) := Observe.group do
    let input := fun (e other : Expr) => do
      if compared then
        if ← (← get).shapes.wordTest bindingType e other then return ← wordInput e
        if e matches .name .. | .field .. | .index .. then
          let env ← get
          if (env.calls.comparableProduct? env.shapes (← bindingType e)).isSome then
            return ← value (.unary (e.site.token "&") e)
      intOperand e other dest
    let l ← holdBefore lhs (← input lhs rhs) rhs
    if mixed && (rhs matches .field .. | .index ..) then
      return (l,← word rhs none (← placeType l))
    return (l,← input rhs lhs)

  private partial def operands (args : Array Expr) : Compile (Array String) := Observe.group do
    let last ← lastInputEdit args id
    let mut values := #[]
    for arg in args do
      values := values.push (← hold arg (← wordInput arg) (values.size < last))
    return values

  /-- Set members are literals. The subject is the only expression that
      can edit state, and its signed type gives negative literals their context. -/
  private partial def memberInputs (args : Array Expr) : Compile (Bool × String × Array String) := Observe.group do
    let subject := args[0]!
    let signed := (← get).shapes.signedInteger (← bindingHint true subject)
    let x ← if signed then word subject else wordInput subject
    let members ← (args.extract 1 args.size).mapM fun e => do
      match e with
      | .literal t n =>
        if n > wordMax then problem t "integer does not fit in a word"
        return toString n
      | .unary t@{text := "-", ..} (.literal _ n) =>
        if !signed && n != 0 then problem t "a negative set member needs a signed subject"
        return toString (-(n : Int))
      | _ => problem (e.site.token "") "expected an integer set member"
    return (signed,x,members)

  private partial def materialize (e : Expr) (dest : Option String) : Compile String := do
    let dst ← resultPlace dest
    choose e.site (branch e) (assignBoolean e.site (some dst) true) (assignBoolean e.site (some dst) false)
    return dst

  /-- Emit a predicate directly into a known type when both outcomes fit.
      Its operands keep their own types and short-circuit evaluation. -/
  private partial def typedPredicate? (e : Expr) (dest expected : Option String) : Compile (Option String) := do
    unless predicateSyntax e do return none
    let some ty := (← dest.mapM placeType).join <|> expected | return none
    let some form := (← get).shapes.predicateForm? ty | return none
    let dst ← dest.elim (freshSlot ty) pure
    match form with
    | .literals => return some (← materialize e (some dst))
    | .bits =>
      emit e.site ["int.bits",dst,← word e]
      return some dst

  /-- Lower the producer once, at its usual operand position. Every
      subsequent projection reads the slot supplied on success. -/
  private partial def selectProducer (e : Expr) (source : Expr × Expr) : Compile Expr := do
    let (producer,first) := source
    -- Numeric selectors consume an expression directly. A record field
    -- with the same spelling needs the record's addressable result.
    if let .field _ key := first then
      if (EncodingPart.ofName? key.text).isSome && (← encodingType? (← bindingHint true producer)).isSome then return e
    let slot ← match ← expressionCall? producer with
      | some call => do
        let #[result] ← callResults call (some #[.temporary]) | problem call.target "expected one result in this position"
        pure result
      | none => value producer
    return selectFrom (.name (producer.site.token slot)) e

  partial def prepareSelection (e : Expr) : Compile Expr :=
    (producer? e).elim (pure e) (selectProducer e)

  private partial def cutSource (parent : Expr) (edit : Bool) (target : Option String := none) : Compile Expr := do
    if (← heldDescriptor? parent).isSome then return .name (parent.site.token (← value parent))
    unless clipped parent do return parent
    let edit := edit || (target.bind (← get).calls.storageType?).any Core.Ty.isExclusiveView
    let bind_ := fun (p : Expr) => do
      let src ← value (if edit then .unary (p.site.token "edit") p else p)
      pure (Expr.name (p.site.token src))
    bind_ (← bindCuts bind_ parent)

  private partial def value (e : Expr) (dest : Option String := none)
      (expected : Option String := none) (checked := false) (test := false) : Compile String := do
    let e ← prepareSelection e
    if let some selected ← fixedPacket? e then return ← value selected dest expected checked
    if let some (site,payload,start,width) ← bitField? bindingType e then
      let op := bitOperation site
      let dst := if width == 64 then dest else none
      let selected ← match start with
        | none => value payload dst
        | some first => do
          let (x,y) ← Observe.group do
            let x ← holdBefore payload (← word payload) first
            return (x,← wordInput first)
          op ">>" x y dst
      if width == 64 then return selected
      return ← op "&" selected (toString (2 ^ width - 1 : Nat)) dest
    if let some (base,ty) ← byteProjection? e then
      if let some given := ((← dest.mapM placeType).join <|> expected).bind (← get).calls.storageType? then
        if given.isByteView && (given.packedFormat? != ty.packedFormat? || (given.isExclusiveView && !ty.isExclusiveView)) then
          problem (e.site.token "") s!"expected {given.spelling}, found {ty.spelling}"
      let base ← match base with
        | .window parent site first n => pure (.window (← cutSource parent ty.isExclusiveView) site first n)
        | _ => pure base
      let dst ← dest.elim (freshSlot ty.spelling) pure
      -- The written range keeps its parent's units. Its destination
      -- can carry the selected layout without a second reborrow.
      let mut input := base
      if let .window parent .. := base then
        let source ← fieldType? (((← byteProjection? parent).map Prod.fst).getD parent)
        let range := if ty.isExclusiveView then Expr.unary (e.site.token "edit") base else base
        let some raw := (← get).calls.rawBridge? source ty
          | return ← value range (some dst)
        let tmp ← value range (some (← freshSlot raw.spelling))
        input := .name (base.site.token tmp)
      if let some raw := (← declaredByteType? input).filter Callables.octetSequence then
        return ← value (wholeOctets input e.site raw) (some dst)
      let count ← freshWord
      withPackedView input ty.isExclusiveView fun owner _ => do
        emit e.site ["bytes.len",count,owner]
        let mut src := owner
        if let some raw := (← get).calls.rawBridge? (← placeType owner) ty then
          src ← freshSlot raw.spelling
          emit e.site ["bytes.window",src,owner,"0",count,"?"]
        emit e.site ["bytes.window",dst,src,"0",count,"?"]
      return dst
    if let some dst ← typedPredicate? e dest expected then return dst
    if let some t := decimalAtom? e then
      let ty := ((← dest.mapM placeType).join <|> expected).bind (← get).shapes.floatName?
      if t.isDecimal || ty.isSome then
        let out ← dest.elim (freshSlot (ty.getD "f64")) pure
        return ← floatConstant t e (some out) true
    -- Reads widen into the receiver. Typed operations publish through scalarResult,
    -- and loans and edits retain their original place.
    if (dest.isSome || expected.isSome) && (e matches .name .. | .field .. | .index ..) then
      let target := (← dest.mapM placeType).join <|> expected
      if let some ty := target then
        let shapes := (← get).shapes
        if shapes.isInteger ty then
          let from_ ← match e with
            | .name n => pure ((← nameType n.text).getD "")
            | _ => bindingType e
          if let some domain := shapes.widening? from_ ty then
            let out ← match dest with | some out => pure out | none => freshSlot ty
            integerInto e.site (some domain) out (← word e)
            return out
    if e matches .field .. | .index .. then
      if let some path ← hostPath? e then
        let out ← readHost coordinateInput path dest
        if dest == some out then return out
        return ← assignSlot e.site dest out
    match e with
    | .matchValue t .. => problem t "scalar match values require ordinary Source expressions"
    | .propagate _ arg => value arg dest expected true
    | .window parent site first count | .unary { text := "edit", .. } (.window parent site first count) =>
      let token := site.token "["
      unless (← get).cursor.logicalFrame do problem token "expected a window with offset and count"
      let target ← dest.elim (pure none) placeType
      if let some w ← arrayWindow? e then
        return ← w.openView site coordinateInput (e matches .unary ..) dest expected
      let parent ← cutSource parent (e matches .unary ..) target
      let some (op,ty) := (← get).calls.window? (← bindingType parent) (e matches .unary ..) target
        | problem token "expected a contiguous sequence and compatible window access"
      let input := ((← byteProjection? parent).map Prod.fst).getD parent
      let src ← if let some path ← sharedSequence? input ty coordinateInput then pure path else do
        let place ← resolvePlace token input
        pure (".".intercalate (place.root :: place.fields))
      let storage ← declaredByteType? input
      let op := Callables.projectedWindow storage op
      let width := windowCount parent src count
      let stride := (← cellFormat? (some ty)).elim 1 (·.layout.bytes)
      let (a,n,_) ← Observe.group (windowBounds coordinateInput first width false {} stride)
      let dst ← dest.elim (freshSlot ty) pure
      if Callables.needsSlice storage ((← placeType dst).bind (← get).calls.storageType?) then
        let tmp ← freshSlot "slice<u8>"
        emit site ["slice.open",tmp,src,a,n,"?"]
        emit site [op,dst,tmp,"0",n,"?"]
      else emit site [op,dst,src,a,n,"?"]
      return dst
    | .literal t n =>
      if n > wordMax then problem t "integer does not fit in a word"
      assignSlot t.toSite dest (toString n)
    | .boolean s b => assignBoolean s dest b
    | .name t => assignSlot t.toSite dest (← resolve t.text)
    | .unary op arg =>
      if op.text == ".." then
        let some ty := (← dest.mapM placeType).join <|> expected | problem op "..0 needs a destination type"
        let ctx ← get
        let layout ← match ctx.calls.zeroLayout ctx.shapes ty with
          | .ok x => pure x
          | .error why => problem op s!"cannot fill '{ty}' with ..0: {why}"
        return ← zeroField arg.site layout dest
      if op.text == "move" then
        let (instruction,src,ty) ← transfer op arg
        let dst ← if let some dst := dest then pure dst else freshSlot ty
        emit op.toSite [instruction,src,dst]
        return dst
      if op.text == "&" then
        if let some path ← borrowedPath? op arg then
          let (p,_) ← residentPlace arg path coordinateInput dest
          if p.fields.isEmpty then return p.root
          return ← p.borrow op dest
        return ← (← resolvePlace op arg).borrow op dest
      if op.text == "-" then
        if let .literal _ n := arg then
          if (← dest.mapM integerType?).join.isSome then return ← assignSlot op.toSite dest ("-" ++ toString n)
      if op.text == "~" then
        let x ← value arg
        let ty := (← placeType x).getD (if arg matches .boolean .. then "bool" else "word")
        let shapes := (← get).shapes
        let some d := shapes.integerDomain? ty | problem op "bitwise complement requires an integer"
        let mask := if d.rep.signed then "-1" else toString d.rep.upper
        return ← arithmetic {op with text := "^"} x mask dest expected (shapes.isWord ty)
      let x ← if op.text == "!" then wordInput arg
        else if op.text == "-" && (← decimalOnly arg) then intOperand arg arg dest else word arg
      match op.text with
      | "!" =>
        let r ← resultPlace dest
        let (l,rhs) ← zeroOperands op.toSite x
        Observe.choice "==" x "0" r 1 0
        emit op.toSite ["select.eq",r,l,rhs,"1","0"]
        return r
      | "-" =>
        if let some ty ← floatType? x then return ← floatResult op.toSite ty dest "fp.neg" [x]
        return ← arithmetic op "0" x dest expected
      | _ => problem op "unknown unary word operator"
    | .binary op lhs rhs =>
      if op.text == "&&" || op.text == "||" then return ← materialize e dest
      if op.text == "^" && (← isBoolean dest) then
        let (x,y) ← Observe.group do
          let x ← holdBefore lhs (← input lhs (some "bool")) rhs
          return (x,← input rhs (some "bool"))
        emit op.toSite ["bool-xor",dest.get!,x,y]
        return dest.get!
      let mixed := commonArithmetic op.text
      let (x,y) ← pair lhs rhs dest (comparison? op.text).isSome mixed
      let (y,x) ← if mixed then
          (← get).shapes.integerOperands y x (← placeType y) (← placeType x) (promoteInteger op.toSite)
        else pure (y,x)
      arithmetic op x y dest expected (test := test)
    | .field base field => do
      if let some path ← indexedPath? e then return ← readPath e path dest
      if let some part := EncodingPart.ofName? field.text then
        let inferred ← bindingType base
        if (← encodingType? inferred).isSome then
          -- A call resolves its actual result type from the live inputs.
          let x ← value base
          let some src ← encodingType? ((← placeType x).getD inferred) | problem field "expected a numeric encoding"
          return ← scalarProjection field part src x dest
      if descriptorField field.text && (← indexedPath? base).isSome then
        let src ← value (.unary {field with text := "&"} base)
        let out ← resultPlace dest
        emit field.toSite ["read.place",out,src,field.text]
        emit field.toSite ["drop",src]
        return out
      if field.text == "stride" then
        if let some (input,ty) ← byteExtent? base then
          let stride := ty.packedFormat?.elim 1 (·.layout.bytes)
          let out ← resultPlace dest
          withPackedView input false fun _ _ => emit field.toSite ["set",out,toString stride]
          return out
      if field.text == "len" then
        if let some (input,ty) ← byteExtent? base then
          let raw ← freshWord
          if (placePath input).isSome && (← declaredByteType? input).any Callables.octetSequence then
            discard <| value (.field input field) (some raw)
          else withPackedView input false fun root op => emit field.toSite [Callables.lengthOp op,raw,root]
          if let some fmt := ty.packedFormat? then
            return ← arithmetic (field.toSite.token "/") raw (toString fmt.layout.bytes) dest
          return ← assignSlot field.toSite dest raw
        if let some (_,fmt) ← cellLayout? base then
          let raw ← freshWord
          withPackedView base false fun root _ => emit field.toSite ["bytes.len",raw,root]
          return ← arithmetic (field.toSite.token "/") raw (toString fmt.bytes) dest
        if let .name n := base then
          if (← nameType n.text).isNone then
            if let some group := (← get).codes.group? n.text then
              return ← assignSlot field.toSite dest (toString group.members.size)
      let place ← resolvePlace field base
      if !(← get).projections.isEmpty then
        let path := ".".intercalate (place.root :: place.fields ++ [field.text])
        if let some opened := (← get).projections[path]? then
          return ← assignSlot field.toSite dest opened
      let r ← match dest with | some name => pure name | none => freshSlot (← bindingType e)
      if !place.fields.isEmpty && descriptorField field.text then
        -- A declared field remains readable after a sibling has moved.
        if (← fieldType? e).isNone then
          let view ← freshSlot (← place.borrowType field)
          emit field.toSite (["borrow.place",view,place.root] ++ place.fields)
          emit field.toSite ["read.place",r,view,field.text]
          emit field.toSite ["drop",view]
          return r
      emit field.toSite (["read.place",r,place.root] ++ place.fields ++ [field.text])
      return r
    | .index base s idx =>
      if let some ty ← fieldType? base then
        if let some (kind,elem) := (← get).shapes.indexed? ty then
          let place ← resolvePlace (s.token "[") base
          let root ← if place.fields.isEmpty then pure place.root else place.borrow (s.token "[") none
          let out ← match dest with | some d => pure d | none => freshSlot elem
          readIndexed s kind elem root (← coordinateInput idx) out (root != place.root)
          return out
      if let some path ← indexedPath? e then return ← readPath e path dest
      if let .name t := base then
        if let some kind ← tableKind? t then
          if let .bytes col := kind then
            return ← byteCell t s col (← coordinateInput idx) dest
          let r ← if kind matches .floating _ then freshWord else resultPlace dest
          let index ← coordinateInput idx
          -- An out-of-range lookup preserves the index. Other destinations publish on success.
          if index == r then emit s ["call",t.text,r,"?"]
          else emit s ["call",t.text,index,"=>",r,"?"]
          if let .floating p := kind then
            let out ← freshSlot p.spelling
            emit s (["fp.from_bits",out,r] ++ if p == .binary32 then ["?"] else [])
            return ← assignSlot s dest out
          return r
      if let some (src,.bytes) ← byteExtent? base then
        let r ← resultPlace dest
        withPackedRead src idx fun root op => do
          emit s [op,r,root,← coordinateInput idx,"u8","?"]
        return r
      if let some (_,fmt) ← cellLayout? base then
        return ← packedRead s fmt.precision dest fun r =>
          withPackedRead base idx fun root op => do
            let offset ← cellOffset s fmt.bytes (← coordinateInput idx)
            emit s [op,r,root,offset,fmt.raw,"?"]
      let layout := PackedLayout.access? base
      return ← packedRead s (layout.bind (·.precision)) dest fun r => do
        match base with
        | .name t =>
          let (root,op) ← viewAccess t .load
          emit s [op,r,root,← coordinateInput idx,"?"]
        | .field input format =>
          let some fmt := layout | problem format "unknown byte layout"
          withPackedRead input idx fun root op => do
            emit s [op,r,root,← coordinateInput idx,fmt.raw,"?"]
        | .call t #[order] =>
          let [name,_] := t.text.splitOn "." | problem t "expected view.layout(endian)"
          let some fmt := layout | problem t "unknown packed layout"
          withPackedView (.name {t with text := name}) false fun root op => do
            let (endian,index) ← Observe.group do
              let endian ← holdBefore order (← wordInput order) idx
              return (endian,← coordinateInput idx)
            endianAccess s fmt.raw endian fun name => emit s [op,r,root,index,name,"?"]
        | _ => problem (s.token "[") "expected a named view"
    | .call t args =>
      if ← staticFloat t then
        let #[expr] := args | problem t "static expects one floating expression"
        return ← floatConstant t expr dest
      if t.text == "if word" then
        let #[test,yes,no] := args | problem t "expected two conditional values"
        let result ← if let some slot := dest then pure slot
          else if let some ty ← heldDescriptor? e then freshSlot ((← get).initialType ty.spelling e)
          else freshWord
        if let (.literal _ first, .literal _ second) := (yes, no) then
          if (← placeType result).any (← get).shapes.isWord then
            let truth := fun _ => do
              let x ← wordInput test
              Observe.choice "!=" x "0" result first second
              pure ("eq",x,"0",true)
            let (op,left,right,reversed) ← match test with
              | .binary comparison a b => do
                if let some cmp := comparison? comparison.text then
                  let (x,y) ← pair a b none true
                  let (op,left,right) ← predicateOperands t.toSite cmp x y
                  Observe.choice comparison.text x y result first second
                  pure (op,left,right,cmp.reversed)
                else truth ()
              | _ => truth ()
            let a ← word yes
            let b ← word no
            selectValue t.toSite op result left right (if reversed then b else a) (if reversed then a else b)
            return result
        choose t.toSite (branch test) (value yes (some result)) (value no (some result))
        return result
      if membership t.text then
        return ← materialize e dest
      if (← get).logical.isSome then
        if let [receiver,method] := t.text.splitOn "." then
          let root ← resolve receiver
          if let some ty ← placeType root then
            if ty == "mutbytes" && method == "write" then
              let #[offset,source] := args | problem t "write expects an offset and a byte view"
              let (pos,src) ← pair offset source
              return ← writeBytes t root pos src dest
      if let some (ty,repr) ← bitsConstructor? t.text then
        let #[arg] := args | problem t "from_bits expects one word"
        let x ← if repr matches .fp .. then wordInput arg else word arg
        return ← fromRawBits t.toSite ty repr x dest expected
      let t := {t with text := ← callTarget t.text}
      if args.isEmpty then
        let name := Source.Targets.name t.text
        if let some query := Source.LayoutQuery.fromCall? name then
          if ← intrinsicAvailable name then
            let (_, [ty]) ← liftM (Core.nameArg t.text)
              | problem t s!"{name} expects one type argument"
            let out ← resultPlace dest
            emit t.toSite [query.op,out,ty]
            return out
      if ← intrinsicReflection t then
        if t.text == "maskof" then return ← value (← codeMask t args) dest expected
        if args.size == 1 then return ← literalName t.toSite (← fieldSpelling t args[0]!) dest
        if args.size == 2 then
          let .name book := args[0]! | problem t "nameof expects a code family and its numeric value"
          return ← codeSpelling t book (← wordInput args[1]!) dest
        problem t "nameof expects a field or a code family and its numeric value"
      if (← get).logical.isSome && Callables.wordBuiltin t.text && !(← hasCall t.text) then
        if extremum t.text then
          let args := extremumOperands t args
          let #[a,b] := args | problem t "min and max require at least two operands"
          let s ← get
          if let some ty := s.shapes.extremum? s.ambientArithmetic a b (← bindingHint true a) (← bindingHint true b) then
            if (s.shapes.floatName? ty).isSome then
              let (x,y) ← pair a b dest
              let p := (← floatType? x).getD ty
              return ← ambient t.toSite p (t.text ++ "_first") [x,y] p dest
            return ← scalarResult t.toSite ty dest expected fun out => do
              let (x,y) ← pair a b (some out)
              let (y,x) ← s.shapes.integerOperands y x (← placeType y) (← placeType x) (promoteInteger t.toSite)
              let p ← integerPredicate t.toSite "lt" x y
              let (u,v) := if t.text == "min" then (x,y) else (y,x)
              choose t.toSite (fun yes no => emit t.toSite ["eq",p,"1","->",yes,no])
                (assignSlot t.toSite (some out) u) (assignSlot t.toSite (some out) v)
          let target := (← dest.mapM placeType).join.filter s.shapes.fixedInteger
          let (x,y) ← if let some ty := target then do
            let (x,y) ← pair a b
            let widen := fun (e : Expr) (src : String) => do
              let from_ ← placeType src
              unless s.shapes.extremumFits ty src from_ do problem t s!"{t.text} operand does not fit {ty}"
              if from_.any s.shapes.fixedInteger then promoteInteger e.site src "word" .word else pure src
            pure (← widen a x, ← widen b y)
          else do
            let #[x,y] ← operands args | problem t "min and max take two words"
            pure (x,y)
          let r ← resultPlace (if target.isSome then none else dest)
          let (yes,no) := if t.text == "min" then (x,y) else (y,x)
          emit t.toSite ["select.lt",r,x,y,yes,no]
          if let some ty := target then
            let out ← dest.elim (freshSlot ty) pure
            castInto t.toSite out r
            return out
          return r
        let args ← operands args
        let r ← resultPlace dest
        emit t.toSite (t.text :: r :: args.toList)
        return r
      if let some ty ← numericConstructor? t.text then
        let #[arg] := args | problem t "numeric conversion expects one argument"
        return ← scalarResult t.toSite ty dest expected fun dst => do
          if ty == "f32" || ty == "f64" then
            if (decimalAtom? arg).isSome then discard <| value arg (some dst)
            else discard <| toFloat t.toSite ty (← word arg) (some dst)
          else if arg matches .literal .. | .unary { text := "-", .. } (.literal ..) then
            discard <| value arg (some dst)
          else if (← typedPredicate? arg (some dst) none).isNone then
            castInto t.toSite dst (← word arg)
      if wordConstructor t.text (← get).logical.isSome then
        let #[a] := args | problem t "Word expects one operand"
        let call ← expressionCall? a
        let fixed ← if call.isNone then isFixedInteger (← bindingType a) else pure false
        if call.isNone && !fixed && !(a matches .binary ..) then return ← word a dest
        -- Reserve a known conversion result before lowering its operand.
        -- For a call, specialization decides whether a conversion is needed.
        let target ← if fixed then pure (some (← resultPlace dest)) else pure dest
        let x ← if let some c := call then do
          let #[x] ← callResults c (dest.map fun dst => #[Destination.word dst])
            | problem t "Word expects one call result"
          pure x
        else word a
        if target == some x then return x
        if fixed || (← integerType? x).isSome then
          let dst ← resultPlace target
          castInto t.toSite dst x
          return dst
        return ← assignSlot t.toSite target x
      if let some result ← application? e expected dest checked then return result
      requireVisibleCall {t with text := ← callTarget t.text}
      let call := {target := t, args, callee := Callable.valueFrame args.size}
      let results ← callResults call (dest.map fun n => #[Destination.place n])
      return results[0]!
    | _ => problem (e.site.token "") "expected a word expression or an explicit place operation"

  /-- Constructors and procedure results produce fresh storage when no
      destination is supplied. A consuming parameter can receive it directly. -/
  private partial def application? (e : Expr) (expected dest : Option String)
      (checked := false) : Compile (Option String) := do
    match e with
    | .propagate _ arg => application? arg expected dest true
    | .call t args =>
      if let some call ← resolveCall? t args then
        let results ← callResults call (dest.map fun n => #[Destination.place n]) expected
        match results.toList with
        | [] => return some ""
        | [result] => return some result
        | _ => problem t "bind the result places together"
      let expected ← match dest with
        | some dst => placeType dst
        | none => pure expected
      construct? payload t args expected dest checked
    | _ => return none

  /-- Resolve and evaluate a scalar before converting its result. A choice
      supplies its selected arm's value and a call retains the receiver hint. -/
  private partial def payload (e : Expr) (dst : String) (checked : Bool) : Compile String := do
    if !checked then return ← value e (some dst)
    let some target ← placeType dst | return ← value e (some dst)
    unless (← get).shapes.checkedPayload target e do return ← value e (some dst)
    if let .call {text := "if word", ..} #[test, yes, no] := e then
      if (← get).shapes.isWord target && ((yes,no) matches (.literal .., .literal ..)) then return ← value e (some dst)
      choose e.site (branch test) (payload yes dst true) (payload no dst true)
      return dst
    if e matches .name .. | .field .. | .index .. then
      if (← bindingType e) == target then return ← value e (some dst)
    let hint := if e matches .call .. | .propagate .. then some target else none
    let src ← word e none hint
    castInto e.site dst src
    return dst

  private partial def input (e : Expr) (ty : Option String) (expected : Option String := none) : Compile String := do
    if ty == some "word" then return ← word e none expected
    if let some t := ty then
      if let some path ← sharedSequence? e t coordinateInput then return path
      if ← isFloatType t then
        if (decimalAtom? e).isSome || (← decimalOnly e) then return ← value e (some (← freshSlot t))
      if !(e matches .name _) && ((← get).shapes.boolean t || (← isFixedInteger t)) then
        return ← value e (some (← freshSlot t))
    value e none expected

  /-- Expression calls and explicit frames acquire the same loan at the
      operand's position, before any subsequent operand runs. -/
  private partial def callInput (t : Token) (callee : Callable) (f : Source.Formal)
      (a arg : Expr) (mode : String) (hint : Option String) : Compile String := do
    if let some (parent,_) ← byteProjection? a then
      discard <| callInputPlace? t callee f a.site parent mode
      return ← value a none hint
    if let some (n,fields) ← callInputPlace? t callee f a.site arg mode then
      if mode == "&" then
        let refType := f.type.filter (·.startsWith "ref<")
        let expected ← if callee.typeParams.isEmpty then refType.mapM freshSlot else pure none
        return ← (← resolvePlace n arg).borrow n expected
      return ← resolve (".".intercalate (n.text :: fields))
    input a (some ((← get).shapes.inputType a f hint)) hint

  private partial def callResults (call : ResolvedCall) (dests : Option (Array Destination))
      (expected : Option String := none)
      (test? : Option TestedCall := none) : Compile (Array String) := do
    let ⟨t,_,callee⟩ := call
    let inputs := callee.inputs
    let args ← call.operands
    let hints ← if !callee.typeParams.isEmpty then do
      let results ← match dests with
        | some ds => ds.toList.mapM Destination.expectedType
        | none => pure [expected]
      let s ← get
      pure <| s.calls.nestedHints callee args.toList s.shapes
        (fun n => s.shapes.placeType? s.types (s.path n)) results
    else pure {}
    let mut actuals := #[]
    let mut fresh := #[]
    -- A result may borrow a later input, so evaluate all supplied actuals
    -- before allocating vacant result storage and substituting loan origins.
    let declared := (← get).newlyDeclared
    let enclosing := (← get).closing
    let (names,windows,residents,owners) ← Observe.group do
      let mut owners := #[]
      let mut residents : Residents := {}
      let mut names : Std.HashMap String String := {}
      let mut windows : Std.HashMap String String := {}
      let mut views : Callables.ViewReads := {}
      let mut saved : WindowCaptures := {}
      let mut i := 0
      let last ← lastInputEdit args id
      let mut changes : Option InputEdits := none
      for f in inputs do
        let mut a := args[i]!
        if let .window root site first count := a then
          if let some selected := Callables.selectedWindow? root then
            a := .window selected site first count
        if let some producer := producer? a then
          a ← selectProducer a producer
          -- The temporary denotes the result. Calling the producer may have
          -- changed a cut captured by an earlier window argument.
          saved := {}
        a := ((← get).bufferWindows.cut? f.type a).getD a
        let (arg,mode) := inputOperand a
        let bits := (← bitField? bindingType a).isSome
        let range := if bits then none else some arg
        let indexed := (fieldPath (residentRoot arg)).1 matches .index ..
        let shared := mode == "&" && f.type.any (·.startsWith "ref<")
        let sibling := indexed && (shared || (mode.isEmpty && (range matches some (.window ..)))) &&
          args.any (editsResident arg shared)
        if let some view ← windowOperand? t callee f mode arg coordinateInput then
          names := names.insert f.name view
          if mayEdit arg then saved := {}
          i := i+1
          continue
        if (indexed && mode == "edit") || sibling then
          let (next,bounds) ← residents.add coordinateInput t callee f arg mode (i < last) saved
          residents := next
          saved := bounds
          names := names.insert f.name f.name
          i := i+1
          continue
        if let some (.window root site first count) := range then
          unless (← get).cursor.logicalFrame && (mode.isEmpty || mode == "edit") do
            problem (site.token "[") "expected a window argument with offset and count"
          discard <| callInputPlace? t callee f a.site arg mode
          let projected := (root matches .window ..) || (← heldDescriptor? root).isSome || (← byteProjection? root).isSome
          let name ← if projected then
            value (if mode == "edit" then .unary (a.site.token "edit") root else root)
          else if let some path ← sharedSequence? root (f.type.getD "") coordinateInput then pure path else do
            let place ← resolvePlace (site.token "[") root
            captureUse place.root (callee.mode f)
            pure (String.intercalate "." (place.root :: place.fields))
          if mayEdit root then saved := {}
          let receiver := if projected then .name (root.site.token name) else root
          let width := windowCount receiver name count
          let (value,next) ← windowActual coordinateInput name first width (i < last) saved
          saved := next
          names := names.insert f.name name
          windows := windows.insert f.name value
          i := i+1
          continue
        if mayEdit a then saved := {}
        let hint := callee.inputHint f <|> hints[f.name]?
        let temporary ← if mode.isEmpty && (computedInput arg || bits) && callee.mode f == .take then do
          if let some v ← application? arg hint none then pure (some v)
          else
            let ty ← hint.elim (bindingType arg) pure
            some <$> value arg (some (← freshSlot ty))
        else pure none
        let v ← if let some n := temporary then pure n
          else callInput t callee f a arg mode hint
        let needed ← if callee.logical || f.byValue || !mode.isEmpty then pure false
          else match f.type with
            | some ty => pure (ty == "word")
            | none => pure ((← placeType v).all fun ty => ty.isEmpty || ty == "word")
        let mut snap? := none
        if mode.isEmpty && i < last && !(← get).calls.parameters.isEmpty then
          if let some ty := (← placeType v).filter (← get).calls.abstractInput then
            let edits ← changes.elim (InputEdits.collect (← get).path (editedOperands none) args) pure
            changes := some edits
            if i < edits.getD (some v) 0 then snap? := some ty
        let value ← if needed || snap?.isSome then Observe.read v do
          let tmp ← freshSlot (snap?.getD "word")
          emit arg.site [if needed then "set" else "dup",tmp,v]
          pure tmp
          else if mode.isEmpty then hold arg v (i < last) else pure v
        if mode.isEmpty then
          let s ← get
          views := views.add s.calls callee f s.types value i
        names := names.insert f.name value
        if temporary.isSome then
          let s ← get
          unless (← placeType value).any (s.calls.canForget s.shapes) do
            -- A later operand can refuse before the callee takes anything.
            closeOnExit a.site ["drop",value] false
            owners := owners.push (f.name,a.site,value)
        i := i+1
      -- A later operand can edit the parent. Open the loans after it finishes.
      for (_,formal,ty) in views.windows do
        let dst ← openWholeView t.toSite (names.get! formal) ty
        names := names.insert formal dst
      return (names,windows,residents,owners)
    let mut names := names
    let callee ← inferResultStorage residents t callee names dests expected
    let formals := callee.frame.formals
    let success := callee.successResults
    if let some test := test? then
      for (key,site,_) in owners do
        if success.any (·.name == key) then
          problem (site.token key) s!"bind '{key}' before this test and pass it with 'move' to recover it on success"
      for (key,n) in test.outputs do names := names.insert key n
      declareCallOutputs t callee formals (formals.map fun f => names.get! f.name)
    let start := (← get).locals.size
    let mut destinations := #[]
    let mut bound : Std.HashMap String String := {}
    let calls := (← get).calls
    let storage := fun (f : Source.Formal) =>
      calls.resultPlace ((f.type <|> callee.frame.resultType f.name).getD "word") fun n => names.getD n n
    if let some ds := dests then
      unless ds.size == success.length do
        problem t s!"{t.text} returns {success.length} results but the caller binds {ds.size}"
      for (f,d) in success.toArray.zip ds do
        let n ← d.locate (storage f).ty
        bound := bound.insert f.name n
        destinations := destinations.push n
    let env ← get
    let targets := destinations.toList
    -- In a loop, named forwarding can install results in fresh locals.
    -- An explicit tuple assignment stages its values before publication.
    let freshTuple := !env.singleVisit && env.recoveryLabel.isNone && env.retryLabel.isNone &&
      dests.any (fun ds => ds.all (· matches .forwarded _)) &&
      freshScalarTuple success targets (env.locals.size - start) (fun f => env.isScalar (storage f).ty)
    let reuse := if env.singleVisit then Callables.freshResults targets declared env.newlyDeclared
      else fun _ => freshTuple
    for f in formals do
      if f.live then actuals := actuals.push (windows.getD f.name (names.get! f.name))
      else if test?.isSome then actuals := actuals.push (← resolveArgument (names.get! f.name))
      else
        let place := storage f
        let st ← get
        let dst := bound[f.name]?.filter fun n => place.direct ||
          (reuse n && st.types[n]?.any (calls.inlineResult place.ty))
        let tmp ← match dst with
          | some n => do
            if freshTuple then beginResult t.toSite n place.ty
            pure n
          | none => resultSlot t.toSite place.ty (scratch := dests.isNone)
        names := names.insert f.name tmp
        fresh := fresh.push (f,tmp)
        actuals := actuals.push tmp
    let failure := Std.HashSet.ofList ((callee.failureResults).map (·.name))
    -- At the call, keep only the temporaries the refusal exit returns.
    if owners.any (fun (key,_,_) => !failure.contains key) then
      modify fun s => {s with closing := enclosing}
      for (key,site,place) in owners do
        if failure.contains key then closeOnExit site ["drop",place] false
    -- Only a refusal from the call goes to the test. Keep the surrounding
    -- cleanup active for operands and unwind returned temporaries before branching.
    let edge ← match test? with
      | none => pure Core.Check.Continuation.propagate
      | some test => do
        let keep := (enclosing.head?.map (·.id)).getD 0
        pure (.branch test.accepted (← recoveryTarget ⟨test.refused,keep⟩))
    let refused := fresh.filter fun (f,_) => failure.contains f.name
    if !residents.rows.isEmpty then
      emit t.toSite ((← residents.operation t callee actuals.toList) ++ edge.words)
    else if refused.isEmpty then emitCall t.toSite t.text actuals.toList edge
    else
      let ok ← freshLabel
      let err ← freshLabel
      emitCall t.toSite t.text actuals.toList (.branch ok err)
      mark t.toSite err
      for (f,tmp) in refused do
        if let some dst := refusalBinding? bound[f.name]? then publishResult t.toSite dst tmp
        else emit t.toSite [refusalDiscard !windows.isEmpty,tmp]
      emitFailure t.toSite
      mark t.toSite ok
    unless owners.isEmpty do modify fun s => {s with closing := enclosing}
    if test?.isSome then return #[]
    let results := success.toArray.map fun f => names.get! f.name
    -- A taken input returned on success still occupies the caller's original
    -- place. Stage it before tuple assignments can overwrite another result.
    let mut published := results
    for (f,pos) in success.zipIdx do
      if f.live then
        let dst ← resultSlot t.toSite ((← placeType results[pos]!).getD (f.type.getD "word"))
        emit t.toSite ["move",results[pos]!,dst]
        published := published.set! pos dst
    if let #[result] := published then
      let dst := destinations[0]?
      if let some (ty,promotion) ← callee.resultPromotion? (← get).shapes placeType result dst expected then
        let out ← dst.elim (freshSlot ty) pure
        match promotion with
        | .integer domain => integerInto t.toSite (some domain) out result
        | .boolWord => emit t.toSite ["bool-word",out,result]
        return #[out]
    if dests.isSome then
      for (src,dst) in published.zip destinations do publishResult t.toSite dst src
      return destinations
    return published

  private partial def branch (e : Expr) (yes no : String)
      (parent : Option (BooleanContext String) := none) : Compile Unit := do
    let route := (← get).observed.map fun _ => parent.getD (.result yes no)
    match e with
    | .call t args =>
      if t.text == "in bytes" then
        let #[subject,.name literal] := args | problem t "expected a byte literal"
        return ← byteSet t.toSite (← wordInput subject) literal (some yes) ["else",no]
      if t.text == "in []" then
        let (signed,subject,members) ← memberInputs args
        if signed then
          if let some last := members.back? then
            compareMembers t.toSite signed subject members.pop yes
            return ← memberTest t.toSite signed subject last ["->",yes,no]
        compareMembers t.toSite signed subject members yes
        return ← jump t.toSite no
      if let some inclusive := inclusiveRange? t.text then
        let types ← args.mapM (bindingHint true)
        let peer? := types.find? (← get).shapes.canBeNegative
        let capture := fun (i : Nat) => do
          let dst ← freshSlot (intervalType peer? args[i]! types[i]!)
          discard <| word args[i]! (some dst)
          return dst
        let x ← capture 0
        let lo ← capture 1
        let hi ← if peer?.isSome then capture 2 else wordInput args[2]!
        let (cmp,l,r) ← predicateOperands t.toSite ⟨.le,false,false⟩ lo x
        emit t.toSite [cmp,l,r,"else",no]
        let (cmp,l,r) ← predicateOperands t.toSite ⟨if inclusive then .le else .lt,false,false⟩ x hi
        return ← emit t.toSite [cmp,l,r,"->",yes,no]
    | .unary t arg =>
      if t.text == "!" then return ← branch arg no yes (route.map .negate)
    | .binary t lhs rhs =>
      if t.text == "&&" || t.text == "||" then
        let right ← freshLabel
        let initial := route.map fun outer =>
          if t.text == "&&" then BooleanContext.both right outer else .either right outer
        if t.text == "&&" then branch lhs right no initial else branch lhs yes right initial
        mark t.toSite right
        return ← branch rhs yes no route
      if let some cmp := comparison? t.text then
        let (a,b) ← pair lhs rhs none true
        let (op,x,y) ← predicateOperands t.toSite cmp a b
        Observe.condition t.text a b route
        emit t.toSite [op,x,y,"->",if cmp.reversed then no else yes,if cmp.reversed then yes else no]
        return
    | _ => pure ()
    let x ← if e matches .binary .. then value e (test := true) else wordInput e
    let (l,r) ← zeroOperands e.site x
    Observe.condition "!=" x "0" route
    emit e.site ["eq",l,r,"->",no,yes]
end

private def ResolvedCall.bind (call : ResolvedCall) (targets : Array Token) (declaration := false) : Compile Unit := do
  discard <| callResults call (some (targets.map (Destination.bind · declaration)))

def bindCall? (targets : Array Token) (expr : Expr) (declaration := false) : Compile Bool := do
  let some call ← expressionCall? expr (targets.size == 1) | return false
  call.bind targets declaration
  return true

/-- Each initializer sees the enclosing bindings. Its result slot becomes
    the new local directly, including for a borrow or an owned record. -/
def declareTuple (names : Array Token) (values : Array Expr) : Compile Unit := do
  let slots ← values.mapM fun e => do
    let e ← prepareSelection e
    if let some call ← expressionCall? e then
      let #[slot] ← callResults call none | problem call.target "expected one result in this position"
      return slot
    let slot ← freshSlot (← bindingType e)
    discard <| word e (some slot)
    return slot
  for (n,slot) in names.zip slots do nameLocal n slot false

def returnCall? (destinations : List String) (expr : Expr) (scalarPrefix := false) : Compile Bool := do
  let some call ← expressionCall? expr (scalarPrefix || destinations.length == 1) | return false
  if scalarPrefix && call.callee.successResults.length == 1 then return false
  discard <| callResults call (some (destinations.toArray.map Destination.place))
  return true

def expressionValue (e : Expr) := word e

def expressionIndex (e : Expr) := coordinateInput e

def invokeExpression (e : Expr) : Compile Unit := do
  if forwardsTuple e then
    if let some call ← expressionCall? e then
      if let some names := call.callee.tupleNames? then
        let slots := names.toArray.map fun n => Destination.forwarded (call.target.toSite.token n)
        return ← discard <| callResults call (some slots)
  discard <| expressionValue e

private def CallOperand.edits : CallOperand → Nat
  | .place _ => 0
  | .window _ a b => (mayEdit a).toNat + (mayEdit b).toNat
  | .resident e => (mayEdit e).toNat

/-- A frame operand carries a textual place path. Recover an explicit
    byte projection before resolving the callee's input permissions. -/
private def operandProjection? (target : Token) (arg : CallOperand) : Compile (Option (String × Expr)) := do
  let name ← match arg with
    | .place p | .window p .. => pure p
    | .resident .. => return none
  unless name.contains '.' do return none
  let last :: rest := (name.splitOn ".").reverse | return none
  let base := String.intercalate "." rest.reverse
  let expr := Expr.field (.name {target with text := base}) {target with text := last}
  if (← byteProjection? expr).isSome then return some (name,expr)
  return none

/-- A frame call uses the callee's modes. Match explicit markers and
    indexed residents after expanding any forwarded positions. -/
def callOperands (target : Token) : Compile CallArguments := Observe.group do
  let mut args ← syntaxP (scopedCallOperands (← get).operand)
  let mut callee? := none
  let mut formals := #[]
  let projections ← args.filterMapM fun a => operandProjection? target a.value
  let buffers := (← get).bufferWindows
  let known ← lookupCall target
  if known.any (hasBufferInputs buffers) || !projections.isEmpty || hasResidentName (← get).cursor.fieldNames args ||
      args.any (fun a => a.mode?.isSome || a.label?.isSome || (a.value matches .resident ..)) then
    let some c := known | problem target "call modes, named operands and indexed edits require a visible signature"
    formals := c.frame.formals.toArray
    args ← frameResidents target args c buffers
    unless args.length == formals.size do problem target "supply every frame position for this call"
    callee? := some c
  let mut edits := args.foldl (fun n a => n + a.value.edits) 0
  let mut saved : WindowCaptures := {}
  let mut actuals := #[]
  let mut residents : Residents := {}
  for ⟨mode,arg,_⟩ in args do
    if let some mark := mode then
      let f := formals[actuals.size]!
      let declared := callee?.get!.mode f
      unless mark.text == declared.argument || mark.text == declared.parameter do
        problem mark s!"{target.text}.{f.name} does not accept '{mark.text}'"
    edits := edits - arg.edits
    let mut arg := arg
    if let .resident (.window root _ first count) := arg then
      if (← heldDescriptor? root).isSome then
        arg := .window (← value root) first count
        if mayEdit root then saved := {}
    let actual ← match arg with
      | .place name | .window name .. => do
        if let some expr := projections.lookup name then
          let expected := formals[actuals.size]!.type
          let edit := (expected.bind (← get).calls.storageType?).any (·.isExclusiveView)
          value (if edit then .unary {target with text := "edit"} expr else expr) none expected
        else pure name
      | .resident .. => pure ""
    match arg with
    | .place _ => actuals := actuals.push actual
    | .window _ first count =>
      let width := windowCount (.name (target.toSite.token actual)) actual count
      let (value,next) ← windowActual coordinateInput actual first width (edits > 0) saved
      saved := next
      actuals := actuals.push value
    | .resident e =>
      let c := callee?.get!
      let f := formals[actuals.size]!
      let mode := c.mode f
      let (operand,mark) := inputOperand e
      let shared := mark == "&" && f.type.any (·.startsWith "ref<")
      let marker := if shared then "&" else mode.argument
      let selected := if shared then operand else e
      let sibling := (shared || ((e matches .window ..) && marker.isEmpty)) &&
        (formals.toList.zip args).any fun (other,input) => c.mode other == .edit && match input.value with
          | .resident row =>
            let (place,mode) := inputOperand row
            (!shared || mode != "&") && sharesResident selected place shared
          | _ => false
      if (mark == "&" && !sibling) || ((mode == .read || mode == .value) && (← get).isScalar (f.type.getD "word")) then
        let v ← callInput target c f e operand mark (c.inputHint f)
        let v ← if mark.isEmpty then hold e v (edits > 0) else pure v
        actuals := actuals.push v
        if mayEdit e then saved := {}
        continue
      if let some view ← windowOperand? target c f marker selected coordinateInput then
        actuals := actuals.push view
        if mayEdit e then saved := {}
        continue
      unless marker == "edit" || sibling do
        problem target s!"{f.name} must be an edit input to select a resident"
      let (next,bounds) ← residents.add coordinateInput target c f selected marker (edits > 0) saved
      residents := next
      saved := bounds
      actuals := actuals.push f.name
  if residents.rows.isEmpty then return .places actuals.toList
  let c := callee?.get!
  let paths := actuals.toList.map (← get).path
  let names := Std.HashMap.ofList ((c.frame.formals.map (·.name)).zip paths)
  let outputs := c.successResults.map fun f => Destination.place (names.get! f.name)
  let places ← widenFrameInputs target.toSite c actuals.toList
  let c ← inferResultStorage residents target c names (some outputs.toArray) none
  declareCallOutputs target c c.frame.formals actuals.toList
  let bound ← places.mapM resolveArgument
  return .editor (← residents.operation target c bound)

def expressionTo (dest : String) (e : Expr) : Compile Unit := do
  if let .unary marker rhs := e then
    if marker.text == Logical.Updates.checkedField then
      discard <| payload rhs dest true
      return
  discard <| word e (some dest)

def savePlaceIndex (position : Expr) : Compile PlaceIndex := do
  if let .literal _ n := position then return .literal n
  let value ← coordinateInput (placeCoordinate (← get).cursor position)
  if (← get).logical.any (·.readOnly.contains value) then return .saved value
  let saved ← freshWord
  emit position.site ["set",saved,value]
  return .saved saved

def operand : Compile String := do word (← syntaxP valueExpression)

/-- A named descriptor is already in place. Capture a computed element
    directly into its declared carrier. -/
def byteTableRow (e : Expr) : Compile String := do
  let ty := "bytes"
  let e := Callables.byteRow e (← declaredByteType? e)
  let dst ← if e matches .name .. then pure none else some <$> freshSlot ((← get).initialType ty e)
  word e dst (some ty)

def expressionInto (dest : String) : Compile Unit := do
  discard <| word (← syntaxP valueExpression) (some dest)

private def floatPayload (x : Expr) (precision : IEEE.Precision) : Compile String := do
  let value ← value x (some (← freshSlot precision.spelling))
  let bits ← freshWord
  emit x.site ["fp.bits",bits,value]
  return bits

private abbrev FieldWriter := Site → String → Option String → String → Compile Unit

private def writeField (root op : String) : FieldWriter := fun site idx code v =>
  emit site ([op,root,idx] ++ code.toList ++ [v,"?"])

private inductive SequenceAction where
  | read (root op : String)
  | write (put : FieldWriter)

/-- Read or write consecutive byte fields. The starting offset is evaluated
    once. Each individual access can refuse after the preceding fields became
    visible. An edited cursor advances after each successful field, whose
    complete extent is already known to fit the view. -/
private def sequenceFields (action : SequenceAction) : Compile Unit := do
  expect "["
  let e ← syntaxP valueExpression
  expect "]"
  let cursor ← match e with
    | .unary op arg => do
      if op.text != "edit" then pure none else
        let .name n := arg | problem op "an advancing offset must be a word place"
        let place ← writablePlace n "advancing an input offset"
        unless (← placeType place) == some "word" do problem n "expected a word offset"
        pure (some place)
    | _ => pure none
  let start ← match cursor, e with
    | some place, _ => pure place
    | _, .literal .. => expressionValue e
    | _, _ => do
      let slot ← freshWord
      expressionTo slot e
      pure slot
  let mut offset := 0
  repeat
    let layout ← name
    let some format := PackedLayout.parse? layout.text | problem layout "unknown packed layout"
    expect "("
    repeat
      let index ← if offset == 0 then pure start else
        if let some n := start.toNat? then pure (toString (min (n+offset) wordMax))
        else do
          let i ← freshWord
          emit layout.toSite ["add",i,start,toString offset]
          pure i
      let used ← match action with
        | .read root op => do
          let field ← name
          let n ← bindLocal field format.valueType
          if cursor == some n then problem field "the cursor and field destination must be distinct"
          discard <| packedRead field.toSite format.precision (some n) fun bits =>
            emit field.toSite [op,bits,root,index,format.raw,"?"]
          pure index
        | .write put => do
          let rhs ← syntaxP valueExpression
          let (atField, v) ← Observe.group do
            let atField ← if cursor.isSome then holdBefore (.name (e.site.token start)) index rhs else pure index
            return (atField, ← format.precision.elim (wordInput rhs) (floatPayload rhs))
          put layout.toSite atField (some format.raw) v
          pure atField
      if cursor.isSome then emit layout.toSite ["add",start,used,toString format.bytes]
      else offset := offset + format.bytes
      if ← accept ")" then break
      expect ","
    if ← accept ";" then break

/-- Exchange through nested indexed values, committing inside out. The
    replacement slot receives the old value. -/
private def exchangePath (site : Site) (root target : String) (steps : Array IndexedStep)
    (indices : Array String) (value : String) : Compile Unit := do
  let mut place := root
  let mut writes := []
  for step in steps, idx in indices, i in [:steps.size] do
    let whole := i + 1 == steps.size && step.fields.isEmpty
    let tmp ← if whole then pure value else freshSlot step.elem
    unless whole do readIndexed site step.kind step.elem place idx tmp
    let op := step.kind ++ ".exchange"
    writes := (op,place,idx,tmp) :: writes
    place := String.intercalate "." (tmp :: step.fields)
  if place != value then
    let old ← freshSlot target
    emit site ["move",place,old]
    emit site ["move",value,place]
    emit site ["move",old,value]
  for (op,dst,idx,tmp) in writes do
    emit site [op,dst,idx,tmp,"?"]
    unless tmp == value do emit site ["clear",tmp]

/-- Each owning collection lends its resident to the next editor. The
    same leaf is shared by paths with a common suffix. -/
private def residentEditor (t : Token) (ty : String) (first : IndexedStep)
    (tail : List IndexedStep) (packed? : Option String := none) : Compile WorkerName := do
  let child ← match tail with
    | next :: rest =>
      if residentExchange next.kind (packed?.isSome || !next.fields.isEmpty || !rest.isEmpty) then
        some <$> residentEditor t ty next rest packed?
      else pure none
    | [] => pure none
  let suffix := editorKey first.elem ((first :: tail).map (·.fields)) packed?
  internWorker .exchange suffix (moduleKey? := some suffix) fun name parent => do
    let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
    let slot := fun name ty => Source.Field.slot {name, type := some ty, live := true}
    let names := (List.range tail.length).map fun i => "index" ++ toString i
    let names := if packed?.isSome then names ++ ["start","count","offset"] else names
    let fields := [slot "row" first.elem] ++ names.map (fun n => slot n "word") ++ [slot "value" ty]
    let sig : Source.Signature := {entry := fields, ok := ⟨true,[]⟩, err := ⟨true,[]⟩}
    let member := String.intercalate "." ("row" :: first.fields)
    let body := do
      if let some next := child then
        emit t.toSite (["edit.call",next.target,member] ++ names ++ ["value","?"])
      else if let some fmt := packed? then
        let view ← freshSlot "mutbytes"
        emit t.toSite ["view.open",view,member,"start","count","?"]
        emit t.toSite ["bytes.write",view,"offset",fmt,"value","?"]
        emit t.toSite ["drop",view]
      else exchangePath t.toSite member ty tail.toArray names.toArray "value"
      emit t.toSite ["return","ok"]
    let (_,compiled) ← Pass.finish body {cursor := parent.cursor, signature := sig, file := parent.file}
    return compiled.procedureBody (Source.Declaration.worker site name.declaration sig #[])

private def storeResident (t : Token) (root : String) (path : IndexedPath)
    (indices : Array String) (value : String) (packed? : Option String := none) : Compile Bool := do
  let first :: tail := path.steps.toList | return false
  unless residentExchange first.kind (packed?.isSome || !first.fields.isEmpty || !tail.isEmpty) do return false
  let worker ← residentEditor t (if packed?.isSome then "word" else path.ty) first tail packed?
  -- Materialize literals and distinct actuals even if both indices coincide.
  let args ← indices.toList.mapM fun i => do
    let tmp ← freshWord
    emit t.toSite ["set",tmp,i]
    pure tmp
  emit t.toSite (["edit.call",worker.target,root] ++ args ++ [value,"?"])
  emit t.toSite ["clear",value]
  return true

private def assignment (allowUpdate := true) : Compile (Option Token × Expr) := do
  let op ← if allowUpdate && (← get).logical.isSome && Logical.Layout.Line.updates.contains (← peek).text
    then some <$> take else pure none
  expect "="
  return (op,← syntaxP Logical.Updates.initializer)

/-- Read the old value at the coordinates already evaluated for the write.
    Preserve field tokens and source sites, including the root's projections. -/
private def selectedAt (indices : Array String) : Expr → Nat → Expr
  | .field base f, n => .field (selectedAt indices base n) f
  | .index base site i, n =>
    let idx := if i matches .literal .. then i
      else .name (i.site.token indices[n-1]!)
    .index (selectedAt indices base (n-1)) site idx
  | e, _ => e

private def captureIndices (steps : Array IndexedStep) (later : Option Expr) : Compile (Array String) := do
  let lastEdit ← lastInputEdit steps IndexedStep.index
  let mut indices := #[]
  for step in steps do
    let src ← coordinateInput step.index
    let idx ← match later with
      | some rhs => if indices.size < lastEdit then hold step.index src true else holdBefore step.index src rhs
      | none => hold step.index src true
    indices := indices.push idx
  return indices

/-- Capture the resident coordinates before computing the relative offset
    and value. Obtain the editable row only when publishing the field. -/
private def withFieldWriter (t : Token) (source : Expr)
    (prepare : Expr → Compile (FieldWriter → Compile Unit)) : Compile Unit := do
  let selected := residentRoot source
  if let some path ← indexedPath? selected then
    let some (.array count .octet) := (← get).calls.storageType? path.ty
      | problem t "packed fields require an array of u8"
    let root ← resolvePlace t path.base
    let root ← writablePlace (t.toSite.token (".".intercalate (root.root :: root.fields)))
    let indices ← captureIndices path.steps none
    let input := selectedAt indices selected indices.size
    if path.steps[0]?.any (·.kind == "view") then
      if let .window _ site first width := source then
        return ← withPackedView input true fun whole _ => do
          let window := Expr.window (.name (site.token whole)) site first width
          withPackedView window true fun view op => do
            let put ← prepare (.name (site.token view))
            put (writeField view op)
      let put ← prepare input
      return ← withPackedView input true fun view op => put (writeField view op)
    let (input,start,size) ← match source with
      | .window _ site from_ width => do
        let width := windowCount input "" width true
        let (first,n,_) ← Observe.group (windowBounds coordinateInput from_ width true {} 1)
        let coord := fun s => s.toNat?.elim (Expr.name (site.token s)) (Expr.literalAt site)
        let window := Expr.window input site (coord first) (coord n)
        withPackedView window false fun _ _ => pure ()
        pure (window,first,n)
      | _ => pure (input,"0",toString count)
    let put ← prepare input
    return ← put fun site offset layout bits => do
      let saved ← freshWord
      emit site ["set",saved,bits]
      unless ← storeResident t root path (indices ++ #[start,size,offset]) saved (some (layout.getD "u8")) do
        problem t "expected editable indexed storage"
  -- Open an explicit window before its relative index. A compound
  -- assignment must read and write through that same descriptor.
  if source matches .window .. then
    return ← withPackedView source true fun root writeOp => do
      let put ← prepare (.name (t.toSite.token root))
      put (writeField root writeOp)
  -- Delay an implicit loan so the value can read the same storage.
  let put ← prepare source
  withPackedView source true fun root op => put (writeField root op)

def fieldSequence : Compile Unit := do
  let action ← take
  let base ← name
  let source := (← get).cursor.placeExpr base
  if action.text == "read" then
    withPackedView source false fun root op => sequenceFields (.read root op)
  else
    withFieldWriter base source fun _ => return fun put => sequenceFields (.write put)

/-- Evaluate indices before the right side. Project mutable views or copy enclosing elements
    from their current places and publish inside out, so refusal during
    descent or a nested exchange never publishes a partial element. -/
private def storeIndexed (t : Token) (lhs : Expr) (path : IndexedPath) : Compile Unit := do
  let root ← writablePlace t
  let steps := path.steps
  let target := path.ty
  let (op,rhs) ← assignment
  let (indices,value) ← Observe.group do
    let indices ← captureIndices steps (some rhs)
    let value ← freshSlot target
    let expr := match op with
      | none => rhs
      | some o => .binary o (selectedAt indices lhs indices.size) rhs
    expressionTo value expr
    return (indices,value)
  expect ";"
  if steps[0]?.any (·.kind == "view") then
    accessView t.toSite root target steps (fun i _ => pure indices[i]!) .write value
    emit t.toSite ["clear",value]
    return
  if ← storeResident t root path indices value then return
  exchangePath t.toSite root target steps indices value
  emit t.toSite ["clear",value]

/-- Indexed writes use the same bounds/refusal edge as reads. Core owns
    mutability and carrier checking for the selected byte layout. -/
def store (field : Bool) : Compile Unit := do
  let first ← if field then take else name
  let mut t := first
  let cursor := (← get).cursor
  let selected? := cursor.fieldNames[t.text]?.filter (!·.items.isEmpty)
  let mut base := cursor.placeExpr t
  while (← peek).text == "." do
    let part ← peekAt 1
    let target := selectedPath cursor.values? (t.text ++ "." ++ part.text)
    let projected := selectedField (cursor.values?.getD {}) base part
    if !field && (← nameType target).isNone then
      unless (fieldPath projected).1 matches .index .. do break
      if (PackedLayout.parse? part.text true).isSome then break
    discard take
    discard name
    base := projected
    unless (fieldPath base).1 matches .index .. do
      t := {t with text := target}
  if let some path := selected? then
    t := {t with text := ".".intercalate (("#" ++ path.root) :: path.fields)}
  else if field && !((fieldPath base).1 matches .index ..) && (← fixedPacket? base).isNone then
    let (op,rhs) ← assignment
    let dst ← if op.isSome then writablePlace t else resolve t.text
    unless (← get).outer.isEmpty do captureUse ((dst.splitOn ".").head!) .edit
    expressionTo dst (op.map (Expr.binary · base rhs) |>.getD rhs)
    expect ";"
    return
  let layout ← if ← accept "." then some <$> name else pure none
  let endian ← if layout.isSome && (← accept "(") then do
    let order ← syntaxP valueExpression
    expect ")"
    pure (some order)
    else pure none
  let mut lhs := (layout.map (Expr.field base)).getD base
  repeat
    lhs ← syntaxP (scopedValue (Surface.Parser.postfix (← get).cursor.logicalFrame lhs))
    if lhs.indexedMethodCall then break
    let .propagate _ inner := lhs | break
    lhs := inner
  if lhs.indexedMethodCall then
    invokeExpression lhs
    expect ";"
    return
  -- A real indexed record field takes precedence over a layout name.
  if layout.isNone || selected?.isSome then
    if let some path ← indexedPath? lhs then return ← storeIndexed t lhs path
  let fixed ← fixedPacket? lhs
  let .index parent site index := fixed.getD lhs | problem t "expected an indexed place"
  let (op,rhs) ← assignment endian.isNone
  expect ";"
  let implicitLayout ← cellLayout? parent
  let prepare := fun (src : Expr) (fmt : Option Token) => do
    let layout ← fmt.mapM fun field => do
      let some info := PackedLayout.parse? field.text endian.isSome | problem field "unknown byte layout"
      pure (field,info)
    let (endian,idx,v) ← Observe.group do
      let endian ← endian.mapM fun order => do hold order (← wordInput order) (mayEdit index || mayEdit rhs)
      let raw ← holdBefore index (← coordinateInput index) rhs
      let idx ← match implicitLayout with
        | none => pure raw
        | some (_,fmt) => cellOffset site fmt.bytes raw
      let mut expr := rhs
      if let some o := op then
        let prior := fmt.map (Expr.field src) |>.getD src
        let position := idx.toNat?.elim (.name (index.site.token idx)) (Expr.literalAt index.site)
        expr := .binary o (.index prior site position) rhs
      let v ← (layout.bind (·.2.precision)).elim (wordInput expr) (floatPayload expr)
      return (endian,idx,v)
    return fun (write : FieldWriter) => do
      match layout with
      | some (tag,field) =>
        let access := fun code => write site idx (some code) v
        if let some order := endian then endianAccess tag.toSite field.raw order access
        else access field.raw
      | none => write site idx none v
  let packed := fun (source : Expr) (field : Token) =>
    withFieldWriter t source fun input => prepare input (some field)
  let projected ← byteProjection? parent
  if let some (raw, .bytes) := projected then
    return ← packed raw (site.token "u8")
  if let some (tag,_) := implicitLayout then
    return ← packed ((projected.map Prod.fst).getD parent) tag
  if let .field source field := parent then
    if (source matches .window ..) || layout.isSome || fixed.isSome || projected.isSome then
      return ← packed source field
  unless (placePath parent).isSome do problem t "expected a named view"
  let (root,op) ← viewAccess t .store
  let put ← prepare (.name t) none
  put (writeField root op)

/-- A tested method keeps the caller's named places on both exits. -/
def Callable.testedInputs (c : Callable) (xs : Array Expr) : Except String (Array Expr × List (String × String)) := do
  let mut args := xs
  let mut outputs := []
  for f in c.frame.formals.reverse do
    if f.live then continue
    let some (.name n) := args.back? | throw "supply a name for each vacant method argument"
    if n.text == ".." then
      if f.name == anonymousResult then throw "supply the anonymous result positionally"
      outputs := (f.name,f.name) :: outputs
    else
      args := args.pop
      outputs := (f.name,n.text) :: outputs
  return (args,outputs)

def testedMethod? (cursor : Cursor) : Option (Token × Array Expr × Cursor) := do
  let sel ← cursor.tokens[cursor.pos+1]?
  guard (sel.text == "." || sel.text == "[")
  let root := cursor.tokens[cursor.pos]!.text
  guard (cursor.hasPlace root || cursor.fieldNames.contains root)
  let .ok (.call t args) next := valueExpression 1 cursor | none
  guard (t.text.contains '.')
  return (t,args,next)

private def receiverBranch? (yes no : String) : Compile Bool := do
  let some (t,args,next) := testedMethod? (← get).cursor | return false
  if t.indexedMethod?.isNone && (← hasCall (Source.Targets.name (← callTarget t.text))) then return false
  let some call ← receiverCall? t args | return false
  modify fun s => {s with cursor := next}
  let (inputs,outputs) ← liftM (call.callee.testedInputs call.args)
  discard <| callResults {call with args := inputs} none (test? := some ⟨outputs,yes,no⟩)
  return true

def condition (yes no : String) : Compile Unit := do
  if (← get).logical.isSome then
    let negated := (← peek).text == "!"
    let i := if negated then 1 else 0
    if (← peekAt i).text == "try" then
      let op := (← peekAt (i+1)).text
      if placeName op && !(negated && op == "in") then
        if negated then discard take
        discard take
        let (accepted,refused) := if negated then (no,yes) else (yes,no)
        if ← receiverBranch? accepted refused then return
        let (site,words) ← operationHead callOperands
        return ← emitBranch site words accepted refused
  branch (← syntaxP valueExpression) yes no

/-- Use a guard's named continuation as the short-circuit destination. -/
def compoundGuard : Expr → Bool
  | .unary op e => op.text == "!" && compoundGuard e
  | .binary op .. => op.text == "&&" || op.text == "||"
  | _ => false

private def guardPredicate (e : Expr) (refusal : List String) : Compile Unit := do
  if let ["else",no] := refusal then
    if compoundGuard e then
      let yes ← freshLabel
      branch e yes no
      return ← mark e.site yes
  let (predicate,negated) := match e with
    | .unary op inner => if op.text == "!" then (inner,true) else (e,false)
    | _ => (e,false)
  if let .call t args := predicate then
    if !negated && t.text == "in bytes" then
      let #[subject,.name literal] := args | problem t "expected a byte literal"
      return ← byteSet t.toSite (← wordInput subject) literal none refusal
    if let (some inclusive, #[subject,.literal low lo,.literal high hi]) := (inclusiveRange? t.text,args) then
      if !negated && !(← canBeNegative subject) then
        let x ← wordInput subject
        if lo > wordMax then problem (low.token "") "integer does not fit in a word"
        if hi > wordMax then problem (high.token "") "integer does not fit in a word"
        if hi < lo || (hi == lo && !inclusive) then return ← emit t.toSite (["lt","0","0"] ++ refusal)
        if lo != 0 then emit t.toSite (["lt",toString (lo-1),x] ++ refusal)
        let last := if inclusive then hi else hi-1
        return ← emit t.toSite (["le",x,toString last] ++ refusal)
    if t.text == "in []" && args.size > 1 then
      if negated then
        if let ["else",target] := refusal then
          let (signed,subject,members) ← memberInputs args
          compareMembers t.toSite signed subject members target
          return
      else
        let (signed,subject,members) ← memberInputs args
        let matched ← freshLabel
        compareMembers t.toSite signed subject members.pop matched
        memberTest t.toSite signed subject members.back! refusal
        return ← mark t.toSite matched
  if let .binary t lhs rhs := predicate then
    if let some cmp := comparison? t.text then
      let (a,b) ← pair lhs rhs none true
      let (op,x,y) ← predicateOperands t.toSite cmp a b
      let guarded := fun words => do
        Observe.test t.text negated a b none refusal[1]?
        emit t.toSite (words ++ refusal)
      if cmp.reversed == negated then return ← guarded [op,x,y]
      if op == "lt" then return ← guarded ["le",y,x]
      if op == "le" then return ← guarded ["lt",y,x]
      let next ← freshLabel
      let reject ← match refusal with
        | ["else",label] => pure (some label)
        | _ => pure none
      let rejectAt := fun label => do
        Observe.test t.text negated a b (some next) (some label)
        emit t.toSite [op,x,y,"->",label,next]
      if let some label := reject then rejectAt label
      else
        let label ← freshLabel
        rejectAt label
        mark t.toSite label; emitFailure t.toSite
      mark t.toSite next
      return
  let x ← wordInput e
  if let some zero ← signedZero? e.site x then
    Observe.test "!=" false x "0" none refusal[1]?
    return ← emit e.site (["eq",zero,"0"] ++ refusal)
  Observe.test ">" false x "0" none refusal[1]?
  emit e.site (["lt","0",x] ++ refusal)

/-- Evaluate each predicate in order and stop at the first rejected guard. -/
def guardEdges : Compile Unit := do
  expect "guard"
  let first ← syntaxP valueExpression
  let mut conditions := #[first]
  while ← accept "," do conditions := conditions.push (← syntaxP valueExpression)
  if ← accept "->" then
    let yes ← name
    expect ","
    let no ← name
    expect ";"
    for e in conditions.pop do guardPredicate e ["else",no.text]
    return ← branch conditions.back! yes.text no.text
  let refusal ← if ← accept "else" then pure ["else",(← name).text] else do
    let st ← get
    if let some target := st.recoveryLabel then
      pure ["else",← recoveryTarget target]
    else pure ["?"]
  expect ";"
  for e in conditions do guardPredicate e refusal

private def loopBody (stop next : String) (block : Compile Unit) : Compile Unit := do
  let outer := (← get).loopTargets
  modify fun s => {s with loopTargets := (stop,next,s.mark) :: outer}
  block
  modify fun s => {s with loopTargets := outer}

/-- Collection traversal has a stable counter even if the body edits
    its named ordinal. Use that counter as the captured place index. -/
def PlaceBinding.element (root : Token) (fields : List String) (item : Token) : PlaceBinding :=
  {target := root, path := ".".intercalate (root.text :: fields), names := .alias item, items := [(.name item,[])]}

def bindPlaceNames (b : PlaceBinding) (indices : List PlaceIndex) (cells : Option Core.PackedFormat := none) : Compile Unit := do
  let s ← get
  let symbols := s.shapes.withSelections s.calls s.cursor.values? s.types s.bindings s.cursor.fieldNames s.cursor.procedureNames
  let base := s.path (selectedPath symbols b.path)
  let names ← match b.resolve s.calls s.shapes s.types s.cursor.fieldNames base indices cells with
    | .ok names => pure names
    | .error why => problem b.target why
  for (alias,path) in names do
    if (← get).scope.contains alias.text then problem alias s!"duplicate local '{alias.text}'"
    modify fun st => {(st.bindPlace alias.text path) with scope := st.scope.insert alias.text}

private structure Traversal where
  start : Expr
  limit : Expr
  bindItem : String → String → Compile Unit

private structure Elements where
  site : Site
  length : Expr
  bindItem : Bool → String → String → Compile Unit

/-- Resolve a named item independently of its traversal bounds. -/
private def elements? (ordinal : Option Token) (binding : Logical.ItemBinder)
    (input : Expr) (required : Bool) : Compile (Option Elements) := do
  let item := binding.item
  let mode := binding.mode
  let (loan,source) := match input with
    | .unary op src => if op.text == "&" then (some op,src) else (none,input)
    | _ => (none,input)
  let source ← match source with
    | .field owner tag => do
      if let some (base,member) ← packedMember? owner tag then
        if member.offset.isNone then
          pure (.field base {tag with text := member.format.spelling})
        else pure source
      else pure source
    | _ => pure source
  let ty ← fieldType? source
  let packed ← match source,ty with
    | .field base fmt, none => do
      -- An explicit layout traverses the backing bytes, even when the
      -- binding normally counts complete fields of a different width.
      let raw := if (← cellFormat? (← fieldType? base)).isSome then
          Expr.field base (base.site.token "bytes") else base
      pure ((PackedLayout.parse? fmt.text).map (fun l => (raw,l.bytes)))
    | _,_ => pure none
  let layout ← cellFormat? ty
  if mode == .fresh && !required && ordinal.isNone && loan.isNone && packed.isNone && layout.isNone &&
      (ty.bind (← get).shapes.indexed?).isNone then return none
  let cells ← if mode == .place && packed.isSome then
    (← get).calls.cellPlace? declaredByteType? source else pure none
  let collection := cells.elim source Prod.fst
  let some (root,path) := (placePath collection).orElse (fun _ => collection.namedSelector?)
    | problem item "expected a named collection"
  if item.text == root.text || ordinal.any (fun n => n.text == root.text || n.text == item.text) then
    problem item "traversal needs distinct index, item and collection names"
  let s := source.site
  let length := match packed with
    | none => Expr.field source (s.token "len")
    | some (base,width) => .binary (s.token "/") (.field base (s.token "len")) (.literalAt s width)
  let (elements,width) := match layout with
    | some fmt => (Expr.field source (s.token (if fmt.isPacket then "u8" else fmt.spelling)),fmt.layout.bytes)
    | none => (source,packed.elim 1 Prod.snd)
  let bindItem := fun bounded visible counter => do
    if mode == .place then
      if loan.isSome then problem item "expected an indexed place for a place binder"
      return ← bindPlaceNames (PlaceBinding.element root path item) [.saved counter] (cells.map Prod.snd)
    let i := Expr.name (ordinal.getD {item with text := visible})
    let at_ := fun key =>
      let cell := Expr.index elements s key
      loan.elim cell fun op => Expr.unary op cell
    let dst ← if mode == .assign then bindLocal item (← bindingType (at_ i))
      else declare item (← bindingType (at_ i))
    -- A full traversal supplies i < byteLength / width. This makes its
    -- product exact. An independent range needs a checked conversion.
    let key ← if width == 1 then pure i
      else if bounded then pure (Expr.name (s.token (← cellOffset s width visible)))
      else pure (.binary (s.token "*%") i (.literalAt s width))
    expressionTo dst (at_ key)
  return some ⟨s,length,bindItem⟩

/-- The first collection sets the extent. Its companions use the same
    absolute index and keep their own selection checks. -/
private def traversal? (inputs : Logical.TraversalHead) (input : Expr) : Compile (Option Traversal) := do
  if inputs.extent matches .interval .. then return none
  let {ordinal,first,companions,extent,..} := inputs
  let bounded := extent.bounds?.isSome
  let some head ← elements? ordinal first input (bounded || !companions.isEmpty) | return none
  let (start,limit) := extent.bounds?.getD (.literalAt head.site 0,head.length)
  let mut more := #[]
  for (item,src) in companions do
    let some next ← elements? ordinal item (← prepareSelection src) true
      | problem item.item "expected a named collection"
    more := more.push next
  let bindItem := fun visible counter => do
    head.bindItem bounded visible counter
    for next in more do next.bindItem true visible counter
  return some ⟨start,limit,bindItem⟩

/-- Emit the selected body and return the label for the alternative. -/
private def conditionalBody (site : Site) (block : Compile Unit) : Compile String := do
  let yes ← freshLabel
  let no ← freshLabel
  condition yes no
  mark site yes
  block
  return no

def refreshSelections : Compile Unit := do
  if (← get).cursor.values?.any (·.selected?.isSome) then
    modify fun s => {s with cursor := {s.cursor with values? := s.shapes.withSelections s.calls s.cursor.values? s.types s.bindings s.cursor.fieldNames s.cursor.procedureNames}}

def filteredBody (body : Compile Unit) : Compile Unit := do
  let key ← peek
  if ← accept "where" then
    refreshSelections
    mark key.toSite (← conditionalBody key.toSite (scopedBody body))
  else body

/-- Parse a structured control statement. The supplied block reader owns lexical
    scope and can mix place operations and nested word control. -/
partial def structured? (block : Compile Unit) (itemBody : List PlaceBinding → Compile Unit) : Compile Bool := do
  let tok ← peek
  let s := tok.toSite
  match tok.text with
  | "if" =>
    discard take
    let no ← conditionalBody s block
    if ← accept "else" then
      let fall ← fallsThrough
      let done_ ← freshLabel
      if fall then jump s done_
      mark s no
      if (← peek).text == "if" then discard <| structured? block itemBody else block
      if fall then mark s done_
    else mark s no
  | "repeat" =>
    if !(← get).logical.isSome then return false
    discard take
    let body ← freshLabel
    let test ← freshLabel
    let stop ← freshLabel
    let count ← if (← peek).text == "{" then pure none else do
      let left ← freshWord
      expressionInto left
      emit s ["lt","0",left,"else",stop]
      pure (some left)
    mark s body
    loopBody stop test block
    mark s test
    if let some left := count then
      emit s ["sub",left,left,"1"]
      emit s ["eq",left,"0","->",stop,body]
    else
      expect "until"
      loopBody stop test (condition stop body)
      expect ";"
    mark s stop
  | "while" =>
    discard take
    let test ← freshLabel
    let body ← freshLabel
    let stop ← freshLabel
    mark s test
    loopBody stop test do
      condition body stop
      mark s body
      block
    if ← fallsThrough then jump s test
    mark s stop
  | "for" =>
    discard take
    let inputs ← syntaxP (Logical.traversalHead (← get).logical.isSome)
    let binder := inputs.first.item
    let fields := inputs.fields
    let mode := inputs.first.mode
    let index := inputs.index
    let source ← prepareSelection inputs.source
    let cut ← if clipped source then byteExtent? source else pure none
    let source ← if cut.isSome then pure (.name (source.site.token (← expressionValue source))) else pure source
    let walk ← traversal? inputs source
    if mode == .place && walk.isNone then problem binder "expected a collection for place binding"
    if mode == .assign && walk.isNone then problem binder "expected a collection for assignment"
    if !fields.isEmpty && walk.isNone then problem binder "expected a record collection item"
    let hidden := inputs.ordinal.isNone && walk.isSome
    if let some (table,rowIndex) := (match source with
        | .index (.field (.name t) field) _ row => if walk.isNone && (inputs.extent matches .whole) && field.text == "rows" then some (t,row) else none
        | _ => none) then
      if (← nameType table.text).isSome then problem table "expected an immutable table"
      let some (.rows offsets) := (← get).tables[table.text]? | problem table "row iteration requires a table with offsets"
      let row ← expressionValue rowIndex
      let i ← freshWord
      let end_ ← freshWord
      emit s ["set",i,row]; emit s ["call",offsets,i,"?"]
      emit s ["add",end_,row,"1"]; emit s ["call",offsets,end_,"?"]
      withScope do
        let value ← declare index "word"
        let head ← freshLabel
        let stop ← freshLabel
        let advance ← freshLabel
        if (← get).observed.isSome then
          modify fun st => {st with observed := st.observed.map fun o =>
            {o with counts := o.counts.push ⟨index,row,end_,i,head,none,advance,stop,
              some (.index value), some (offsets,table.text)⟩}}
        mark s head; emit s ["lt",i,end_,"else",stop]
        emit s ["set",value,i]; emit s ["call",table.text,value,"?"]
        loopBody stop advance (itemBody [])
        mark s advance; emit s ["add",i,i,"1"]; jump s head; mark s stop
      return true
    let source := walk.elim source (·.start)
    let lower ← expressionValue source
    let upper ← freshWord
    let bound := match inputs.extent with
      | .interval stop => some stop
      | _ => walk.map (·.limit)
    let (first,view) ← if let some bound := bound then Observe.group do
      let first ← holdBefore source lower bound
      expressionTo upper bound
      pure (first,none)
    else do
      let some kind := (← placeType lower).bind (← get).calls.wordView?
        | problem index "expected a byte or word view"
      emit s [kind ++ ".len",upper,lower]
      pure ("0",some (kind,lower))
    withScope do
      let visible ← if hidden then freshWord else declare index "word"
      let i ← if hidden then pure visible else freshWord
      let test ← freshLabel
      let body ← freshLabel
      let advance ← freshLabel
      let stop ← freshLabel
      if (← get).observed.isSome then
        let item := match view with
          | none => RangeItem.index visible
          | some ("bytes",src) => .byte visible src
          | some (_,src) => .word visible src
        modify fun st => {st with observed := st.observed.map fun o =>
          {o with counts := o.counts.push ⟨index,first,upper,i,test,some body,advance,stop,if hidden then none else some item,none⟩}}
      emit s ["set",i,first]
      mark s test; emit s ["lt",i,upper,"->",body,stop]
      mark s body
      if let some (kind,src) := view then emit s [kind ++ ".load",visible,src,i,"?"]
      else if !hidden then emit s ["set",visible,i]
      if let some w := walk then w.bindItem visible i
      loopBody stop advance (itemBody fields)
      mark s advance; emit s ["add",i,i,"1"]; jump s test
      mark s stop
  | "break" | "continue" =>
    discard take
    let (stop,test,keep)::_ := (← get).loopTargets | problem tok "loop transfer outside a loop"
    expect ";"
    closeTo keep
    jump s (if tok.text == "break" then stop else test)
  | _ => return false
  return true

end Vive.Surface.Frame
