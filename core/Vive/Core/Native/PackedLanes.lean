-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.PackedTranspose
import Vive.Core.Optimize.Loops.Lanes.Conversion
import Vive.Core.Optimize.Loops.Lanes.Render
import Vive.Core.Optimize.Loops.Lanes.Prefix
import Vive.Core.Native.LaneAccess
import Vive.Core.Native.SignedLanes
import Vive.Core.Native.Scalar
import Vive.C.Word
import Vive.IEEE.Truncation
import Vive.Core.CByteIO

namespace Vive.Core.Native.PackedLanes

open Loops.Lanes

private def ctype (r : WordRep) := if r == .word then "vv_ieee_lane_words" else "vv_ieee_lane_u32"

private def representation (plan : Plan p) (v : Value) := plan.laneRep v

private def convert (x ty : String) := s!"__builtin_convertvector({x}, {ty})"

private def literal (repr : WordRep) (x : String) :=
  let scalar := if repr == .word then "uint64_t" else "uint32_t"
  s!"(({ctype repr})({scalar})({x}))"

private def operand (plan : Plan p) (arg : Arg → String) (v : Value) : String :=
  match v with
  | .literal n => literal (representation plan v) (arg (.lit n))
  | .input i =>
    let base := literal (representation plan v) (arg (.reg i))
    if plan.cursors.contains i then
      let ty := ctype (representation plan v)
      s!"({base} + {convert "vv_ieee_lane_offsets" ty})"
    else base
  | .term i => s!"lv{i}"

private def inWidth (plan : Plan p) (arg : Arg → String) (r : WordRep) (v : Value) : String :=
  let original := representation plan v
  let x := operand plan arg v
  if ctype r == ctype original then x
  else if original == .signed32 then convert s!"((vv_ieee_lane_i32){x})" (ctype r)
  else convert x (ctype r)

private def compare (plan : Plan p) (arg : Arg → String) (test : Test) (r : WordRep) : String := Id.run do
  if let some cut := test.prefix? plan.counter plan.cursors then
    let bound := s!"vv_ieee_lane_prefix({arg (.reg plan.counter)}, {arg cut.bound}, {cut.inclusive})"
    let offsets := convert "vv_ieee_lane_offsets" "vv_ieee_lane_u32"
    let pred := s!"({offsets} < (vv_ieee_lane_u32){bound})"
    return convert (if cut.inside then pred else "!" ++ pred) (ctype r)
  let narrow := plan.ranges.get.compare32 test
  let width := if narrow then WordRep.unsigned32 else .word
  let pred := "(" ++ C.compare test.cmp (inWidth plan arg width test.left) (inWidth plan arg width test.right) ++ ")"
  return convert (if test.takeTrue then pred else "!" ++ pred) (ctype r)

/-- The value contributing one flag may keep selected bits of a cell. -/
private def flagCell? (body : Body) (v : Value) : Option (Span × Option UInt64) := do
  let .term i := v | none
  match ← body.terms[i]? with
  | .read s => return (s, none)
  | .binary .band (.term j) (.literal m) | .binary .band (.literal m) (.term j) =>
    let .read s ← body.terms[j]? | none
    return (s, some m)
  | _ => none

/-- A fitted flag fold reads a full row. Compare at its unsigned cell
    width before narrowing the predicates to bytes for the mask pack.
    The first result identifies a 16-byte predicate row of comparisons
    up to 32 bits. Larger batches keep the host's ordinary lane tiling. -/
def comparisonFlags? (plan : Plan p) (mask : Option (Nat × FlagFold))
    (source : Nat → String) (arg : Arg → String) : Option (Bool × Array String) := do
  let (n, .pack (.term i)) ← mask | none
  guard (n ≤ 32 && !plan.hasFloat)
  let .select test (.literal yes) (.literal no) ← plan.body.terms[i]? | none
  guard (yes ≤ 1 && no ≤ 1 && yes != no)
  let operands (lane other : Value) (reverse : Bool) := do
    let (span, keep?) ← flagCell? plan.body lane
    let key ← other.arg?
    return (span, keep?, key, reverse)
  let (span, keep?, key, reverse) ← operands test.left test.right false <|> operands test.right test.left true
  guard (span.contiguous && [ByteLayout.u8, .u16le, .u32le, .u64le].contains span.layout)
  if let .reg k := key then guard (!plan.cursors.contains k)
  let cmp (lane key : String) :=
    let both := if reverse then C.compare test.cmp key lane else C.compare test.cmp lane key
    if test.takeTrue == (yes == 1) then "(" ++ both ++ ")" else "((" ++ both ++ ") == 0)"
  let bits := span.layout.bytes * 8
  let ty := s!"uint{bits}_t"
  let lane := match keep? with
    | none => "values"
    | some m => s!"(values & ({ty}){arg (.lit m)})"
  let pred := cmp lane s!"({ty})key"
  let flags := convert s!"-(cells)({pred})" "octets"
  -- Every cell is less than an oversized key. The same relation on
  -- 0 and 1 gives the uniform result before narrowing that key.
  let uniform := "VV_LITERAL(octets){0} + (uint8_t)" ++ cmp "0" "1"
  let truth := if bits == 64 then flags else s!"key > UINT{bits}_MAX ? {uniform} : {flags}"
  return (n == 16 && bits ≤ 32, #[
    s!"        typedef {ty} cells __attribute__((vector_size({n * span.layout.bytes})));",
    s!"        typedef uint8_t octets __attribute__((vector_size({n})));",
    s!"        const uint64_t key = {arg key};",
    "        cells values;",
    s!"        (memcpy)(&values, {source span.view} + {span.indexExpr arg}, sizeof values);",
    s!"        octets truth = {truth};",
    "        (memcpy)(flags, &truth, sizeof truth);"])

private def floatType (p : IEEE.Precision) :=
  if p == .binary32 then "vv_ieee_lane_floats" else "vv_ieee_lane_doubles"

private def bitWidth (p : IEEE.Precision) : WordRep :=
  if p == .binary32 then .unsigned32 else .word

private def bits (p : IEEE.Precision) (value : String) := s!"(({ctype (bitWidth p)})({value}))"

/-- A mask retaining the loaded word or either half still depends on the captured address.
    Derive the projections from the read width so a shift to zero cannot qualify. -/
private def inputView? (plan : Plan p) (operand : Term) : Option Nat := do
  let read : Term → Option (Nat × ByteLayout)
    | .read s => some (s.view, s.layout)
    | .gather i layout _ => some (i, layout)
    | _ => none
  let .binary op (.term i) (.literal n) := operand | return (← read operand).1
  -- Matching shifts sign-extend a complete small cell while retaining
  -- all bits of the captured load.
  if op matches .ashr .u32 then
    if let .binary .shl (.term j) (.literal k) := plan.body.terms[i]! then
      let (view, layout) ← read plan.body.terms[j]!
      guard (k == n && n.toNat + 8 * layout.bytes == 32)
      return view
  let (view, layout) ← read plan.body.terms[i]!
  let half := (4 * layout.bytes).toUInt64
  match op with
  | .band => guard (n == layout.maxValue || n == layout.maxValue >>> half)
  | .shr => guard (n == half)
  | .ashr .u32 => guard (n == 0 && layout.bytes == 4)
  | _ => none
  return view

/-- A direct read depends on this group's base pointer, and an earlier
    FP result already depends on its controls. Integer expressions can
    fold back to constants even if their sources vary between groups. -/
def needsMix (plan : Plan p) : Value → Bool
  | .term i =>
    let producer := plan.body.terms[i]!
    !producer.changesFPStatus && (inputView? plan producer).isNone
  | _ => false

structure Inputs where
  lines : Array String
  source : Nat → String
  word : Arg → String

/-- Bind stable byte-view bases on entry. Floating operations also capture
    their input values under the current environment. All indexed reads
    stay inside the admitted lane. -/
def inputs (plan : Plan p) (place : Nat → String) (arg : Arg → String) (env : String)
    (share : Bool) (bindBases := false) : Inputs := Id.run do
  let address := fun i => place i ++ ".data"
  let pointer := fun i =>
    if plan.body.fields.any (·.1.view == i) then "uint8_t *const" else "const uint8_t *const"
  unless plan.body.terms.any Term.changesFPStatus do
    unless bindBases do return ⟨#[],address,arg⟩
    let mut lines := #[]
    let mut names : Std.HashMap Nat String := {}
    for span in plan.body.requiredSpans do
      let i := span.view
      if names.contains i then continue
      let name := s!"lane_base{i}"
      names := names.insert i name
      lines := lines.push s!"    {pointer i} {name} = {address i};"
    return ⟨lines,fun i => names.getD i (address i),arg⟩
  let key := if share then "worker_env" else "vv_ieee_group()"
  let mut lines := #[s!"      const uint64_t {env} = {key};"]
  let mut captures : Std.HashMap String String := {}
  let view := fun i => (pointer i, "VV_IEEE_CAPTURE", address i)
  let slots := p.decl.slots.toArray
  let value := fun (v : Value) =>
    let ty := if plan.wordCap v < UInt32.size then "const uint32_t" else "const uint64_t"
    match v with
    | .literal n => some (ty,"VV_IEEE_CAPTURE",arg (.lit n))
    | .input i =>
      match slots[i]!.ty with
      | .fp precision => some (s!"const uint{precision.width}_t",s!"VV_IEEE_CAPTURE{precision.width}",arg (.reg i))
      | _ => some (ty,"VV_IEEE_CAPTURE",arg (.reg i))
    | .term k => (inputView? plan plan.body.terms[k]!).map view
  for node in plan.body.terms do
    unless node.changesFPStatus do continue
    for operand in node.operands do
      let some (ty,capture,source) := value operand | continue
      unless captures.contains source do
        let name := s!"{env}{captures.size}"
        captures := captures.insert source name
        lines := lines.push s!"      {ty} {name} = {capture}({env}, {source});"
  let read := fun x => captures.getD x x
  return ⟨lines, read ∘ address, read ∘ arg⟩

private def floatingWord (plan : Plan p) (arg : Arg → String) (w : WordRep) (v : Value) :=
  let x := inWidth plan arg w v
  if needsMix plan v then s!"({x} ^ {literal w "packed_env"})" else x

private def scalar (plan : Plan p) (exactWords : Bool) (arg : Arg → String) (op : ScalarOp Value Value) : Option String :=
  let word := floatingWord plan arg
  let f := fun p v => s!"(({floatType p})({word (bitWidth p) v}))"
  match op with
  | .ofWord .binary64 a => do
    let cap := plan.wordCap a
    let some repr := SignedLanes.binary64Input? (if exactWords then min cap binary64WordLimit else cap) | do
      guard plan.body.ambient
      let result := bits .binary64 (convert (word .word a) (floatType .binary64))
      -- Synthesized unsigned conversions may produce -0 when rounding down.
      return s!"({result} & UINT64_C(0x7fffffffffffffff))"
    let v := word repr a
    let value := match repr with
      | .signed32 => s!"((vv_ieee_lane_i32){v})"
      | .unsigned32 => v
      | .word => s!"((vv_ieee_lane_i64){v})"
    return bits .binary64 (convert value (floatType .binary64))
  | .ofWord .binary32 a =>
    if representation plan a == .unsigned32 then
      some (bits .binary32 (convert (word .unsigned32 a) "vv_ieee_lane_floats"))
    else some s!"vv_ieee_lane_word_bits32({word .word a})"
  | .neg .binary32 a => some s!"({inWidth plan arg .unsigned32 a} ^ UINT32_C(0x80000000))"
  | .convert p q a => some (bits q (convert (f p a) (floatType q)))
  | .sqrt p a =>
    let root := if p == .binary32 then "vv_ieee_lane_sqrt" else "vv_ieee_lane_sqrt64"
    some (bits p s!"{root}({f p a})")
  | .binary p op a b =>
    let symbol := match op with | .add => "+" | .sub => "-" | .mul => "*" | .div => "/"
    some (bits p s!"({f p a} {symbol} {f p b})")
  | .fma p a b c => some (bits p s!"__builtin_elementwise_fma({f p a}, {f p b}, {f p c})")
  | _ => none

private def supportsBinary (r : WordRep) (op : Bin) (b : Value) : Bool :=
  match op with
  | .add | .sub | .mul | .band | .bor | .xor | .shl | .shr => true
  | .ashr .u32 => (b matches .literal _) && r == .signed32
  | _ => false

private def needsWordLiteral (plan : Plan p) (used : Array Bool) : Bool := Id.run do
  for i in [:plan.body.terms.size] do
    if let .binary op _ b := plan.body.terms[i]! then
      if used[i]! && !supportsBinary (representation plan (.term i)) op b then return true
  return false

private def binary (plan : Plan p) (arg : Arg → String) (r : WordRep) (op : Bin) (a b : Value) : Option String := do
  guard (supportsBinary r op b)
  -- Toggling the remaining sign bit, then subtracting its weight,
  -- extends the logically shifted field within its unsigned carrier.
  if op matches .ashr .u32 then
    let .literal n := b | none
    let raw := inWidth plan arg .unsigned32 a
    let shift := n.toNat % 32
    if shift == 0 then return raw
    let sign := s!"UINT32_C({2^(31-shift)})"
    return s!"((({raw} >> {shift}) ^ {sign}) - {sign})"
  let atWidth := inWidth plan arg
  let leftShift := op matches .shl
  let rightShift := op matches .shr
  if r != .word && (leftShift || rightShift) then
    -- The low 32 bits of a full-width logical right shift can depend on high bits.
    if rightShift && representation plan a != .unsigned32 then
      return convert ("(" ++ C.binary op (atWidth .word a) (atWidth .word b) ++ ")") (ctype r)
    let sym := if leftShift then "<<" else ">>"
    let count := atWidth .unsigned32 b
    let shifted := s!"({atWidth .unsigned32 a} {sym} ({count} & 31))"
    let small : Bool := match b with | .literal n => n.toNat % 64 < 32 | _ => plan.wordCap b ≤ 31
    if small then return shifted
    return s!"(({count} & 63) < 32 ? {shifted} : (vv_ieee_lane_u32)0)"
  return "(" ++ C.binary op (atWidth r a) (atWidth r b) ++ ")"

private def cellType? : Nat → Option String
  | 1 => some "vv_ieee_lane_bytes"
  | 2 => some "vv_ieee_lane_u16"
  | 4 => some "vv_ieee_lane_u32"
  | 8 => some "vv_ieee_lane_words"
  | _ => none

private def streamType? (s : Span) : Option String := do
  guard s.contiguous
  cellType? s.layout.bytes

private def extent (lanes : Nat) :=
  if lanes == PackedTranspose.recordLanes then "VV_IEEE_LANES" else toString lanes

/-- When even half the record exceeds a natural batch, work in squares.
    Otherwise leave the compiler a full group to vectorize. -/
def mapLanes (plan : Plan p) : Nat := Id.run do
  let batch := Thunk.mk fun _ => plan.naturalBatch
  for read in plan.body.reads do
    if !read.contiguous then
      if let some (stream,_) := read.field? then
        if stream.fields > 2 * batch.get then return PackedTranspose.tileLanes
  return PackedTranspose.recordLanes

private def reg (first stage field : Nat) := s!"record{first}_{stage}_{field}"

/-- The fitted prefix and its separation tests cover every cell. Once every
    field is present, the same bytes form a contiguous block of records. -/
private def loadRecords (ty ptr : String) (first cols lanes block : Nat) : Array String := Id.run do
  let mut lines := #[]
  for col in [:cols] do
    let v := reg first 0 col
    lines := lines.push s!"      {ty} {v};"
    lines := lines.push s!"      (memcpy)(&{v}, {ptr} + {col} * sizeof {v}, sizeof {v});"
  return lines ++ PackedTranspose.unzipFields cols lanes block (reg first) ("      " ++ ty)

private def byteOrder (s : Span) (name size : String) : Array String :=
  if s.layout.bytes == 1 then #[] else
  let cell := name ++ "[i]"
  #[s!"      for (unsigned i = 0; i < {size}; ++i) {cell} = {orderedWord s.layout cell};"]

private def expression (plan : Plan p) (exactWords : Bool) (place : Nat → String) (arg : Arg → String)
    (r : WordRep) : Term → Option String
  | .imageRead .. | .read _ | .gather .. | .zeros .. | .trunc .. | .fromInt32 .. => none
  | .extent v => some (literal r (place v ++ ".len"))
  | .scalar op => scalar plan exactWords arg op
  | .select t yes no => Id.run do
    if let some taken := plan.decideTest? t then
      return some (inWidth plan arg r (if taken then yes else no))
    -- A narrowed result may depend on comparing wider Core words.
    if r == .word || plan.ranges.get.compare32 t then
      if let some value := t.cExtremum? yes no (ctype r) (inWidth plan arg r) then return some value
    return some s!"({compare plan arg t r} ? {inWidth plan arg r yes} : {inWidth plan arg r no})"
  | .magnitude x =>
    if plan.wordCap x < 2^63 then some (inWidth plan arg r x)
    else
      let width := if plan.signed32 x then WordRep.unsigned32 else .word
      let a := inWidth plan arg width x
      let neg := s!"((({ctype width})0) - {a})"
      some (convert s!"({a} <= {neg} ? {a} : {neg})" (ctype r))
  | .binary op a b => binary plan arg r op a b

private def exponentMask := (IEEE.infinity .binary32 false).toNat

/-- Reuse exponent fields needed by the lane calculation. Their maximum is
    all ones exactly when a checked result is nonfinite. -/
private def sharedExponents (body : Body) (used frontier : Array Bool) : Std.HashSet Nat := Id.run do
  let mut values : Std.HashSet Nat := {}
  for h : i in [:body.terms.size] do
    unless used[i]! do continue
    match body.terms[i] with
    | .binary .band (.term src) (.literal mask)
    | .binary .band (.literal mask) (.term src) =>
      if mask.toNat == exponentMask && frontier[src]! then values := values.insert src
    | _ => pure ()
  return if values.size > 1 then values else {}

private def nonfinite (width : WordRep) (n : String) :=
  if width == .word then
    convert s!"(({n} & UINT64_C(0x7fffffffffffffff)) >= UINT64_C(0x7ff0000000000000))" "vv_ieee_lane_u32"
  else s!"(vv_ieee_lane_u32)(({n} & UINT32_C(0x7fffffff)) >= UINT32_C(0x7f800000))"

/-- Packed hardware math can differ from scalar libm at NaNs and domain or
    range boundaries. Inspect raw bits, preserving signalling-NaN behavior. -/
private def replayTest (plan : Plan p) (arg : Arg → String) (n : String) : ScalarOp Value Value → List String
  | .fma p a b c =>
    let word := fun (v : Nat) => s!"UINT{p.width}_C({v})"
    let mask := word (2^(p.width-1)-1)
    let mag := fun x => s!"({inWidth plan arg (bitWidth p) x} & {mask})"
    -- Keep results in the first and last normal binades on the libm path.
    let edge := s!"(({n} & {mask}) - {word (2*p.unit)} >= {word ((p.special-3)*p.unit)})"
    let exactZero := s!"((({mag a} == 0) | ({mag b} == 0)) & ({mag c} == 0))"
    let test := convert s!"({edge} & !{exactZero})" "vv_ieee_lane_u32"
    ["#if !defined(__NO_MATH_ERRNO__)",
     s!"      if (math_errhandling & MATH_ERRNO) replay |= {test};", "#endif"]
  | _ => []

/-- Casts and basic arithmetic can affect floating status but do not call
    libm. Keep errno for sqrt, FMA and unclassified scalar operations. -/
private def maySetErrno : ScalarOp Value Value → Bool
  | .ofWord .. | .neg .. | .convert .. | .binary .. => false
  | _ => true

/-- Test the raw encoding before casting. Both word destinations use
    a signed native conversion. Values above its range and negative
    fractions outside an unsigned guard replay in the checked leaf. -/
def validTrunc (p : IEEE.Precision) (kind : IEEE.Ambient.IntKind) (x : String) : String :=
  let literal := fun (v : Nat) => s!"UINT{p.width}_C({v})"
  let limit := p.integerLimit (min kind.power 63)
  if !kind.signed then s!"({x} < {literal limit})" else
    let sign := 2^(p.width-1)
    s!"((({x} & {literal (sign-1)}) < {literal limit}) | ({x} == {literal (sign+limit)}))"

/-- Only the last replay condition can postpone a potentially invalid
    conversion until it is known to succeed on every lane. -/
private inductive LastCheck where
  | beforeFP (position : Nat)
  | none
  | predicate
  | cast (position : Nat) (direct : String)

/-- The fitted prefix covers every memory access. Restore speculative effects before
    replaying an exceptional group in order, then resume packed execution. -/
def group? (plan : Plan p) (writes : Array (Nat × Value)) (place : Nat → String) (arg : Arg → String)
    (replay : Unit → Array String) (share := false) (lanes := PackedTranspose.recordLanes)
    (checkedFirst := false) :
    Option (String × Array String) := do
  guard (plan.fittedMap && plan.reductions.isEmpty)
  let size := extent lanes
  let fields := plan.body.fields
  let outputs ← fields.mapM fun (dst,_) => streamType? dst
  let ⟨initial, source, floating⟩ := inputs plan place arg "packed_env" share
  let address := fun (s : Span) => s!"{source s.view} + {s.indexExpr arg}"
  let fitted := Thunk.mk fun _ => plan.body.upperBounds plan.body.fittedSpans
  let used := plan.usedTerms false
  let foldsWord := needsWordLiteral plan used
  let direct := plan.body.directBinary
  if foldsWord then
    guard direct
    let first := fields[0]!.1
    guard (plan.spans.all (first.sameStride ·))
  -- Keep scalar NaN payload selection when folding admits a new packed group.
  let early? := plan.conversionPreflight? used writes
  let checks := if early?.isSome || direct && !foldsWord then none else some (plan.body.nonfiniteChecks used)
  let wideChecks := Thunk.mk fun _ => plan.body.nonfiniteChecks used .binary64
  let shared := (checks.map (sharedExponents plan.body used)).getD {}
  let records := Thunk.mk fun _ => (plan.body.recordReads used).filterMap fun stream reads => do
    guard (reads.complete stream)
    return (reads.first, PackedTranspose.firstBlock stream.fields lanes reads.little reads.big)
  let mut body := initial
  if !shared.isEmpty then body := body.push "      vv_ieee_lane_u32 exponent = 0;"
  let mut fma := false
  let mut shuffle := false
  let mut lastCheck := LastCheck.none
  let mut saveErrno := false
  for h : i in [:plan.body.terms.size] do
    unless used[i]! do continue
    if let some preflight := early? then
      if i == preflight.first && !preflight.tests.isEmpty then
        for test in preflight.tests do body := body.push (s!"      replay |= {compare plan arg test .unsigned32};")
        lastCheck := .beforeFP body.size
    let node := plan.body.terms[i]
    let arg := if node.changesFPStatus then floating else arg
    let n := s!"lv{i}"
    let width := representation plan (.term i)
    if let .fromInt32 p signed a := node then
      if plan.checkConversion node then
        let x := inWidth plan arg .word a
        let offset := if signed then signed32Offset x else x
        body := body.push s!"      replay |= {convert s!"({offset} > UINT32_MAX)" "vv_ieee_lane_u32"};"
        lastCheck := .predicate
      let raw := floatingWord plan arg .unsigned32 a
      let x := if signed then s!"((vv_ieee_lane_i32){raw})" else raw
      let result := bits p (convert x (floatType p))
      -- A synthesized unsigned vector conversion can produce -0 under
      -- downward rounding. The scalar integer cast is always nonnegative.
      let value := if signed then result else s!"({result} & UINT{p.width}_C({2^(p.width-1)-1}))"
      body := body.push s!"      const {ctype width} {n} = {value};"
      continue
    if let .trunc p kind a := node then
      let x := floatingWord plan arg (bitWidth p) a
      let ty := match kind with
        | .i32 => "vv_ieee_lane_i32"
        | .u32 => "vv_ieee_lane_u32"
        | .i64 | .u64 => "vv_ieee_lane_i64"
      let cast := fun raw : String =>
        let val := s!"(({floatType p})({raw}))"
        s!"      const {ctype width} {n} = ({ctype width}){convert val ty};"
      if early?.isSome then
        body := body.push (cast x)
        continue
      let valid := validTrunc p kind x
      body := body.push s!"      replay |= {convert ("!" ++ valid) "vv_ieee_lane_u32"};"
      lastCheck := .cast body.size (cast x)
      body := body.push (cast s!"{valid} ? {x} : ({ctype (bitWidth p)})0")
      continue
    if let .zeros side x := node then
      let narrow := plan.wordCap x < UInt32.size
      let value := inWidth plan arg (if narrow then .unsigned32 else .word) x
      let count := C.countZeros side narrow s!"({value})[j]"
      body := body ++ #[s!"      {ctype width} {n};",
        s!"      for (unsigned j = 0; j < {size}; ++j) {n}[j] = {count};"]
      continue
    if let .gather view layout index := node then
      let offset := s!"({inWidth plan arg .word index})[j]"
      body := body ++ #[s!"      {ctype width} {n};", s!"      for (unsigned j = 0; j < {size}; ++j) " ++ "{"] ++
        (readElement layout s!"{source view} + {offset}").toArray ++ #[s!"        {n}[j] = value;", "      }"]
      continue
    if let .read src := node then
      let ty ← cellType? src.layout.bytes
      let raw := s!"raw{i}"
      if src.contiguous then
        body := body ++ #[s!"      {ty} {raw};", s!"      (memcpy)(&{raw}, {address src}, sizeof {raw});"]
      else
        let (stream,col) ← src.field?
        let (first,block) ← records.get[stream]?
        if first == i then
          shuffle := true
          let ptr := s!"{address src} - {col * stream.bytes}"
          body := body ++ loadRecords ty ptr first stream.fields lanes block
        let position := PackedTranspose.fieldRegister block col
        body := body.push s!"      {ty} {raw} = {reg first stream.fields.log2 position};"
      body := body ++ byteOrder src raw size
      body := body.push s!"      const {ctype width} {n} = {convert raw (ctype width)};"
      continue
    let rhs ← expression plan (early?.any (·.exactWords)) place arg width node <|> do
      -- A fitted zero bound includes the final lane used for writeback.
      guard (node matches .binary ..)
      guard (StoredWord.argBound fitted.get (.reg i) == 0)
      return literal width "0"
    body := body.push s!"      const {ctype width} {n} = {rhs};"
    if let .scalar op := node then
      saveErrno := saveErrno || maySetErrno op
      fma := fma || (op matches .fma ..)
      if let some finite := checks then
        let mut tests := (replayTest plan arg n op).toArray
        -- Each frontier covers one precision. Check conversions at the boundary.
        if (op matches .convert ..) || (if width == .word then wideChecks.get[i]! else finite[i]!) then
          let test := if shared.contains i then
              s!"      exponent = VV_LANE_MAX(vv_ieee_lane_u32, exponent, ({n} & UINT32_C({exponentMask})));"
            else s!"      replay |= {nonfinite width n};"
          tests := tests.push test
        if !tests.isEmpty then lastCheck := .predicate
        body := body ++ tests
  if !shared.isEmpty then
    lastCheck := .predicate
    body := body.push s!"      replay |= (vv_ieee_lane_u32)(exponent == UINT32_C({exponentMask}));"
  let target := if fma then "defined(VV_IEEE_LANES) && defined(VV_IEEE_LANES_FMA)" else "defined(VV_IEEE_LANES)"
  let target := if plan.spans.any (·.layout.bytes > 1) then
    target ++ " && defined(VV_LITTLE_WORD) && defined(VV_BIG_WORD)" else target
  let mut lines := #[]
  let mayReplay := !(lastCheck matches .none)
  if mayReplay then
    -- Delay the last checked cast and its users until every lane passed
    -- the range test. Earlier casts may feed subsequent tests.
    let mut success := #[]
    if let .beforeFP i := lastCheck then
      success := body.extract i body.size
      body := body.extract 0 i
    else if let .cast i cast := lastCheck then
      success := #[cast] ++ body.extract (i+1) body.size
      body := body.extract 0 i
    let save := if saveErrno then " const int saved_errno = errno;" else ""
    let restore := if saveErrno then " errno = saved_errno;" else ""
    let speculative := early?.isNone && !(checkedFirst && (lastCheck matches .cast ..))
    if speculative then lines := lines.push ("      const vv_ieee_status status = vv_ieee_status_read();" ++ save)
    lines := lines ++ #["      vv_ieee_lane_u32 replay = 0;"] ++ body ++ #["      if (__builtin_reduce_or(replay)) {"]
    if speculative then lines := lines.push ("        vv_ieee_status_restore(status);" ++ restore)
    lines := lines ++ replay () ++ #["      } else {"] ++ success
  else lines := lines ++ body
  for (dst,result) in fields, outType in outputs do
    if fields.size > 1 then lines := lines.push "      {"
    let width := if dst.layout.bytes == 8 then WordRep.word else .unsigned32
    lines := lines.push s!"      {outType} output = {convert (inWidth plan arg width result) outType};"
    lines := lines ++ byteOrder dst "output" size
    -- Keep replay results packed until commit. Direct maps can issue the
    -- low and high halves in order without extracting individual lanes.
    if mayReplay then lines := lines.push s!"      (memcpy)({address dst}, &output, sizeof output);"
    else
      lines := lines ++ #["      const unsigned char *cells = (const unsigned char *)&output;",
        s!"      uint8_t *dest = {address dst};",
        "      const size_t half = sizeof output / 2;",
        "      (memcpy)(dest, cells, half);",
        "      (memcpy)(dest + half, cells + half, sizeof output - half);"]
    if fields.size > 1 then lines := lines.push "      }"
  for (i,v) in writes do lines := lines.push s!"      {place i} = ({inWidth plan arg .word v})[{size} - 1];"
  if mayReplay then lines := lines.push "      }"
  let target := if !shuffle then target else
    s!"{target} && VV_IEEE_LANES == {PackedTranspose.recordLanes} && VV_HAS_BUILTIN(__builtin_shufflevector)"
  return (target,lines)

def render? (plan : Plan p) (writes : Array (Nat × Value)) (place : Nat → String) (arg : Arg → String)
    (admittedByteLoans admittedFP : Bool) (replay : Nat → Array String) (check : ConversionCheck)
    (share := false) : Option (String × String) := do
  let lanes := mapLanes plan
  let size := extent lanes
  let (target,body) ← group? plan writes place arg (fun () => replay lanes) share lanes (check == .beforeEffects)
  let guards := plan.cSeparationTests "lane_count" place arg admittedByteLoans
  -- A deterministic entry admits its controls before any source effect
  -- and restores them across foreign calls, including protected links.
  let controls := if plan.body.ambient then ["vv_ieee_ambient_lanes()"]
      else if admittedFP then [] else ["vv_ieee_admitted()"]
  let test := String.intercalate " && " (s!"lane_count >= {size}" :: controls ++ guards)
  let mut lines := #[s!"  if ({test})" ++ " {"]
  if lanes != PackedTranspose.recordLanes then
    let offsets := String.intercalate ", " ((List.range lanes).map toString)
    lines := lines.push s!"    VV_IEEE_PACK({size}, {offsets});"
  lines := lines.push "    do {" ++ body
  for i in plan.cursors do lines := lines.push s!"      {place i} += {size};"
  return (target, String.intercalate "\n" ((lines ++ #[s!"      lane_count -= {size};",
    "    } while (lane_count >= " ++ size ++ ");", "  }"]).toList))

end Vive.Core.Native.PackedLanes
