-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Progression
import Vive.Core.Native.Literals
import Vive.Core.WordNarrow.Shift
import Vive.Core.Optimize.LiteralBranches
import Vive.Core.Optimize.WordProducts
import Vive.Core.Optimize.MaskedRotate
import Vive.Core.Native.Edges
import Vive.Core.Native.Target

/-! Lower word operations using the scalar or scheduled arithmetic selected for this site. -/
namespace Vive.Core.Native
open Vive.C (Statement go)

/-- Arithmetic choices for one instruction in a scheduled loop. -/
inductive Instructions.Arithmetic
  | scalar
  | zeroHigh
  | reciprocal
  | wideProduct
  deriving BEq

/-- A low product can fuse with the next high product. A quotient can
    reuse a reciprocal when only the dividend changes across laps. -/
@[inline] def Instructions.arithmetic (op : Op) (here next : Nat) (zero : Nat → Bool)
    (reuseDivisor : Nat → Arg → Bool := fun _ _ => false) : Instructions.Arithmetic :=
  match op with
  | .bin .mulHi .. => if zero here then .zeroHigh else .scalar
  | .bin .mul .. => if zero next then .zeroHigh else .scalar
  | .divmod _ _ (.reg src) d => if reuseDivisor src d then .reciprocal else .scalar
  | _ => .scalar

private def progression? (words : Array UInt64) (index : String) : Option String := do
  let p ← Progression.infer? words
  return s!"UINT64_C({p.first}) + UINT64_C({p.step}) * {index}"

def Emitter.resultTable? (e : Emitter) (pc : Nat) : Option ResultTables.Plan := do
  let picked ← e.resultTables.get.get? pc
  guard (picked.table.fields.all fun c => !e.discardedDivResults.contains c.slot)
  return picked.table

def Instructions.resultTable (e : Emitter) (t : ResultTables.Plan) : Statement := Id.run do
  let key := e.arg (.reg t.slot)
  let ix := if t.base == 0 then key else key ++ " - " ++ e.arg (.lit t.base)
  let word := progression? t.data.words "row"
  let mut out : Statement := Statement.text "{"
  if word.isNone then out := out ++ "\n  " ++ tableDeclaration t.data.words t.data.width
  out := out ++ "\n  uint64_t row;"
  if t.total then
    out := out ++ "\n  row = vv_word_min(" ++ ix ++ ", " ++ e.arg (.lit (UInt64.ofNat t.last)) ++ ");"
  else
    out := out ++ "\n  row = " ++ ix ++ ";\n  if (!(row < UINT64_C(" ++ toString t.data.words.size ++ "))) " ++ go t.miss
  out := out ++ "\n  row = " ++ word.getD "table[row]" ++ ";"
  if t.holes then out := out ++ "\n  if (row == UINT64_C(0)) " ++ go t.miss
  if t.bias then out := out ++ "\n  row = row - UINT64_C(1);"
  for c in t.fields do
    let bits := if c.shift == 0 then "row" else "(" ++ C.binary .shr "row" (e.arg (.lit (UInt64.ofNat c.shift))) "" ++ ")"
    let value := if c.mask == UInt64.ofNat (2^64-1) then bits else bits ++ " & " ++ e.arg (.lit c.mask)
    out := out ++ "\n  " ++ e.place c.slot ++ " = " ++ value ++ ";"
  return out ++ "\n  " ++ go t.hit ++ "\n}"

/-- Keep observable intermediate words, including aliases with the result.
    Keep the scalar path when the host cannot establish which side of the lane boundary the count falls on. -/
private def Emitter.maskedRotate (e : Emitter) (first : Nat) (x n : Arg)
    (run : MaskedRotate.Run) : Statement :=
  let width := run.width.bits
  let mask := s!"UINT32_C({2^width-1})"
  let r := e.place
  let (firstOp, secondOp) := if run.leftFirst then ("<<", ">>") else (">>", "<<")
  let rightShift := if run.leftFirst then s!"({width}u - incoming) & 63" else "incoming"
  let builtin := "__builtin_rotate" ++ (if run.leftFirst then "left" else "right") ++ toString width
  let available := s!"VV_HAS_BUILTIN({builtin})"
  let scalarLane := s!"((uint32_t)low {firstOp} k) | ((uint32_t)low {secondOp} ((0u - k) & {width-1}))"
  let lines := ["{", "const uint64_t value = " ++ e.arg x ++ ", count = " ++ e.arg n ++ ";",
    "const unsigned incoming = (unsigned)count & 63;", s!"const unsigned shift = {rightShift};",
    s!"const uint64_t high = value >> {width};",
    s!"if (__builtin_constant_p(shift > {width}) && (shift > {width} || (__builtin_constant_p(high) &&",
    s!"    ({available} || high == 0 || __builtin_constant_p(shift))))) " ++ "{",
    s!"{r first} = value {firstOp} incoming;", s!"{r run.complement} = UINT64_C({width}) - count;",
    s!"{r run.second} = value {secondOp} ({r run.complement} & 63);",
    s!"{r run.merged} = {r first} | {r run.second};",
    s!"if (shift <= {width}) " ++ "{",
    s!"  const uint{width}_t low = (uint{width}_t)value;",
    s!"  const unsigned k = incoming & {width-1};",
    s!"#if {available}", s!"  const uint{width}_t rotated = {builtin}(low, k);", "#else",
    s!"  const uint{width}_t rotated = {scalarLane};", "#endif",
    s!"  {r run.result} = (rotated | (uint32_t)(high << ({width} - shift))) & {mask};",
    "} else " ++ s!"{r run.result} = (value >> shift) & {mask};"]
  Statement.text (String.intercalate "\n" lines ++ "\n") ++ go run.finish ++ " }\n}\n"

@[inline] def Emitter.stored32 (e : Emitter) (pc : Nat) (operand : Arg) : Bool :=
  (e.storedWords.upper? pc operand).any (· < UInt32.size)

@[inline] def Emitter.fits32 (e : Emitter) (pc : Nat) (operand : Arg) : Bool :=
  e.stored32 pc operand ||
    match operand with | .reg i => e.narrowWords.contains i | _ => false

@[inline] def Emitter.narrowBinary (e : Emitter) (pc dst : Nat) (op : Bin) (x y : Arg) : Bool :=
  (LowWord.modular op && e.lowWords.contains dst) || LowWord.bitwise32 (e.stored32 pc) op x y

def Emitter.invariantRegister (e : Emitter) (pc : Nat) (arg : Arg) : Bool := Id.run do
  let .reg i := arg | return false
  let some loop := e.loops.info.owner? pc | return false
  return (e.proc.graph.valueAt? pc i).any (Loops.invariant loop)

/-- Saturate a wide comparison limit at the lane maximum. The left lane
    must be strictly below that maximum to keep an unsigned less-than exact. -/
private def Emitter.clippedTest (e : Emitter) (pc : Nat) (op : Cmp) (x y : Arg) : Bool :=
  let bound := e.storedWords.upper? pc
  op == .lt && ((e.invariantRegister pc y && (bound x).any (· < UInt32.size - 1)) ||
    (e.invariantRegister pc x && (bound y).any (· < UInt32.size)))

private def clippedLimit (raw : String) : String :=
  let word := s!"(uint64_t)({raw})"
  s!"(uint32_t)({word} | (0 - (({word} >> 32) != 0)))"

private def Emitter.lowInput (e : Emitter) (pc : Nat) (clip : Bool) (x : Arg) : String :=
  let word := C.word e.place x
  if clip && !e.fits32 pc x then clippedLimit word else s!"(uint32_t)({word})"

private def Emitter.maskTest (e : Emitter) (accept : Bool) (t : BooleanMasks.Term) : String :=
  let ⟨pc,op,x,y,pos⟩ := t
  let narrow := e.fits32 pc x && e.fits32 pc y
  let clip := !narrow && e.clippedTest pc op x y
  let arg := if narrow || clip then e.lowInput pc clip else e.arg
  (if pos == accept then "(" else "!(") ++ C.compare op (arg x) (arg y) ++ ")"

private def joinedMask (both : Bool) := String.intercalate (if both then " & " else " | ")

@[inline] private def maskLocal (both : Bool) (terms : List String) : StateM (Array String) String := do
  if let [one] := terms then return one
  let name := s!"predicate_{(← get).size}"
  modify (·.push s!"const uint32_t {name} = {joinedMask both terms};")
  return name

/-- Name the compound conditions in source order. Fold the suffix
    backwards, naming it only when the bitwise operator changes. -/
private def Emitter.maskAssignment (e : Emitter) (m : BooleanMasks.Choice) : String :=
  let expr : StateM (Array String) String := do
    match m.value with
    | .bit b => return if b then "1" else "0"
    | .chain last groups =>
      let mut parts := []
      for g in groups do
        let render := e.maskTest g.bit
        let term ← maskLocal g.bit (render g.first :: g.more.map render)
        parts := (!g.bit,term) :: parts
      let mut both := false
      let mut terms := [e.maskTest true last]
      for (op,term) in parts do
        if both != op then terms := [← maskLocal both terms]
        both := op
        terms := term :: terms
      return joinedMask both terms
  let (value,defs) := expr.run #[]
  let result := e.place m.dst ++ " = " ++ value ++ ";"
  if defs.isEmpty then result else "{\n" ++ String.intercalate "\n" (defs.push result).toList ++ "\n}"

/-- A narrow trailing count isolates the lowest bit. Keep that arithmetic
    with a narrow producer so it can vectorize. For a word carried around
    a loop, leave the count as a single operation on the whole word. -/
private def Emitter.narrowCount (e : Emitter) (pc slot : Nat) (side : BitEnd) : Bool := Id.run do
  unless (e.storedWords.bound? pc slot).any (· < UInt32.size) do return false
  if side == .high then return true
  let some (.result producer _ true) := e.proc.graph.valueAt? pc slot | return false
  let .step (.bin op dst x y) .. := e.proc.code[producer]! | return false
  return e.narrowBinary producer dst op x y

/-- A select that returns the lesser or greater of its two unsigned operands. -/
def Instructions.extremumSymbol? (cmp : Cmp) (x y yes no : Arg) : Option String :=
  if StoredWord.selectsMin cmp x y yes no then some "vv_word_min"
  else if StoredWord.selectsMin cmp x y no yes then some "vv_word_max"
  else none

def Emitter.setWord (e : Emitter) (edges : Edges) (i : Nat) (x : Arg) : Statement := Id.run do
  if e.discardedDivResults.contains i then return go edges.yes
  let src := match x with
    | .lit v => if e.lowWords.contains i then .lit v.toUInt32.toUInt64 else x
    | _ => x
  return edges.assign (e.place i) (e.arg src)

def Emitter.countZeros (e : Emitter) (pc : Nat) (edges : Edges) (side : BitEnd) (i : Nat) (x : Arg) : Statement :=
  let expr := match x with
    | .lit v => e.arg (.lit (side.count v))
    | .reg slot => C.countZeros side (e.narrowCount pc slot side) (e.arg x)
  edges.assign (e.place i) expr

/-- Keep scheduled workers on their own arithmetic. In a plain worker,
    let C reuse a full product across the overflow test. -/
@[inline] def Emitter.afterHigh (e : Emitter) (pc : Nat) (x y : Arg) : Bool := Id.run do
  if !e.loops.offers.isEmpty then return false
  let some (.step (.bin .mulHi hi a b) test _) := e.proc.code[pc - 2]? | return false
  let some (.step (.cmp .eq (.reg k) (.lit 0)) next _) := e.proc.code[test]? | return false
  return next == pc && hi == k && x == a && y == b

def Emitter.wordBinary (e : Emitter) (pc : Nat) (edges : Edges) (f : Bin) (i : Nat) (x y : Arg)
    (arithmetic : Instructions.Arithmetic) : Statement := Id.run do
  let low := e.lowInput pc false
  let assign := edges.assign (e.place i)
  let highZero := arithmetic == .zeroHigh
  if highZero && f matches .mulHi then return assign (e.arg (.lit 0))
  let scalar := fun () => assign (C.binary f (e.arg x) (e.arg y) e.helperPrefix)
  if e.debugInfo.any (·.stepping) then return scalar ()
  if let some pair := (if highZero then none else WordProducts.followedBy? e.proc f i x y edges.yes) then
    return "{ const vv_product_words product = vv_word_product(" ++ e.arg x ++ ", " ++ e.arg y ++ "); " ++
      e.place pair.high ++ " = product.hi; " ++ e.place pair.low ++ " = product.lo; " ++ go pair.finish ++ " }"
  -- These operations commute with truncation to the low 32 bits.
  -- Keep the operands narrow when the destination already discards the
  -- upper bits or the operand bounds show they are zero.
  if arithmetic != .wideProduct && e.narrowBinary pc i f x y then
    return assign (C.binary f (low x) (low y) e.helperPrefix)
  if (f matches .mul) && e.afterHigh pc x y then
    return assign s!"vv_word_product({e.arg x}, {e.arg y}).lo"
  if let (.shr, .reg j, .lit k) := (f,x,y) then
    if let some rule := WordNarrow.shift? e.narrowWords j k then
      let expr := match rule with
        | .word32 n => "(uint32_t)(" ++ e.place j ++ ") >> " ++ toString n
        | .zero => "UINT64_C(0)"
      return assign expr
  if let (.shr, .reg _) := (f,y) then
    let cap := fun v => (e.storedWords.upper? pc v).getD StoredWord.wordMax
    if WordNarrow.fitsShift32 (cap x) (cap y) then
      return edges.success s!"{e.place i} = (uint32_t)({e.arg x}) >> (uint32_t)({e.arg y});"
  let scalar := scalar ()
  if let some rotate := MaskedRotate.afterShift? e.proc f i x y edges.yes then
    let fast := Statement.whenTarget
      "defined(__OPTIMIZE__) && (defined(__clang__) || (defined(__GNUC__) && !defined(__OPTIMIZE_SIZE__)))"
      (e.maskedRotate i x y rotate)
    return fast ++ "\n" ++ scalar
  return scalar

def Emitter.divide (e : Emitter) (pc : Nat) (edges : Edges) (q rem : Nat) (x y : Arg)
    (arithmetic : Instructions.Arithmetic) : Statement := Id.run do
  if y == .lit 0 then return go edges.no
  let proceed := fun test action =>
    if (Op.divmod q rem x y).canTakeFailure then edges.guarded test action else edges.success action
  let (decl, quotient, remainder) :=
    if arithmetic != .reciprocal then ("", "n / d", "n % d")
    else if e.fits32 pc x then
      let bits := Loops.Lanes.storageBits ((e.storedWords.upper? pc x).getD 0xffffffff)
      let ty := s!"uint{bits}_t"
      (s!"const {ty} k = vv_invariant_quotient32(n, d); ", "k", s!"({ty})(n - k * d)")
    else
      ("const uint64_t trial = vv_word_product(n, UINT64_MAX / d).hi, residual = n - trial * d; ",
        "trial + (residual >= d)", "residual >= d ? residual - d : residual")
  let writes := [(q, quotient), (rem, remainder)].filterMap fun (dst, expr) =>
    if e.discardedDivResults.contains dst then none else some (e.place dst ++ " = " ++ expr ++ ";")
  if writes.isEmpty then return proceed (e.arg y ++ " != 0") ""
  let ty := if e.stored32 pc x && e.stored32 pc y then "uint32_t" else "uint64_t"
  return "{ const " ++ ty ++ " n = " ++ e.arg x ++ ", d = " ++ e.arg y ++ "; " ++
    proceed "d != 0" (decl ++ String.intercalate " " writes) ++ " }"

def Emitter.wordComparison (e : Emitter) (pc : Nat) (edges : Edges) (f : Cmp) (x y : Arg) : Statement := Id.run do
  if let some take := e.toProcedure.wordDecision? pc f x y then return go (if take then edges.yes else edges.no)
  let test := C.compare f (e.arg x) (e.arg y)
  if e.debugInfo.any (·.stepping) then return edges.branch test
  if f == .eq then
    if let some table := e.resultTable? pc then return Instructions.resultTable e table
  if let some choice := LiteralBranches.find? e.proc edges.yes edges.no then
    unless e.discardedDivResults.contains choice.onTrue.dst do
      let mask := LiteralBranches.mask choice.onTrue.value choice.onFalse.value
      return e.place choice.onTrue.dst ++ " = " ++ e.arg (.lit choice.onFalse.value) ++
        " ^ ((UINT64_C(0) - (uint64_t)(" ++ test ++ ")) & " ++ e.arg (.lit mask) ++ "); " ++ go choice.onTrue.finish
  if e.loopLowering then
    if let some region := e.loops.info.owner? pc then
      if let some m := e.masks.get[pc]?.join then
        unless e.discardedDivResults.contains m.dst do
          return Statement.target Target.speed (e.maskAssignment m ++ " " ++ go m.finish) (edges.branch test)
      -- With scalar locals, C can cheaply expand one or two trips.
      -- Keep larger frames and their copies out of that specialization.
      if region.header == pc && f == .lt &&
          region.parent.any (fun h => e.proc.code[h]! matches .step (.cmp .lt _ (.lit _)) ..) then
        if let .reg i := y then
          if i < e.argumentCount && e.proc.decl.locals.all (·.ty.isScalar) then
            let at_ := fun n : Nat => s!"{e.arg y} == UINT64_C({n}) ? {e.arg x} < UINT64_C({n}) : "
            return edges.branch (at_ 2 ++ at_ 1 ++ test)
  return edges.branch test

def Emitter.wordSelect (e : Emitter) (pc : Nat) (edges : Edges) (f : Cmp) (dst : Nat) (x y t v : Arg) : Statement :=
  let low := e.lowInput pc false
  let fits := e.fits32 pc
  let narrow := fits x && fits y
  let value := match Instructions.extremumSymbol? f x y t v with
    | some symbol => if narrow then
        s!"{C.compare f (low x) (low y)} ? {low t} : {low v}"
      else symbol ++ "(" ++ e.arg x ++ ", " ++ e.arg y ++ ")"
    | none =>
      -- Literal alternatives fix the minimum width of the selection.
      -- For dynamic results a narrow test can still feed a wide choice.
      let predicate := (t,v) matches (.lit 1,.lit 0) | (.lit 0,.lit 1)
      let clip := !narrow && predicate && e.clippedTest pc f x y && e.maskProducers.get.1.contains pc
      let small := clip || (narrow && fits t && fits v)
      let useLow := small || (narrow && !((t,v) matches (.lit _,.lit _)))
      let cmp := if useLow then e.lowInput pc clip else e.arg
      let read := if useLow then C.word e.place else e.arg
      let test := C.compare f (cmp x) (cmp y)
      let field := fun (a : Arg) => match a with
        | .reg i => e.fieldHomes.contains i
        | _ => false
      -- Ordered tests can use a conditional field load. Keep the helper's
      -- unpredictable hint for flag and tag dispatch.
      if !small && f != .eq && field t && field v then s!"{test} ? {read t} : {read v}"
      else
        let choose := if small then "vv_select32" else "vv_select"
        s!"{choose}({test}, {read t}, {read v})"
  edges.assign (e.place dst) value

def Emitter.lookupWord (e : Emitter) (edges : Edges) (index : Nat) (t : WordTable) : Statement := Id.run do
  let i := e.place index
  let access := fun value => edges.guarded (i ++ " < UINT64_C(" ++ toString t.words.size ++ ")")
    (i ++ " = " ++ value ++ ";")
  if let some (name,_) := e.literalBytes e.proc.decl.name then return access (name ++ "[" ++ i ++ "]")
  if let some word := progression? t.words i then return access word
  return "{\n  " ++ tableDeclaration t.words t.width ++ "\n  " ++ access ("table[" ++ i ++ "]") ++ "\n}"

end Vive.Core.Native
