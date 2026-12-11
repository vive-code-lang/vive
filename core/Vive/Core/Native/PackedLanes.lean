-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.PackedLanes.Expressions
import Vive.Core.Native.LaneSchedule
import Vive.Core.Native.Scalar
import Vive.Core.CByteIO

namespace Vive.Core.Native.PackedLanes

open Loops.Lanes

private def cellType? : Nat → Option String
  | 1 => some "vv_ieee_lane_bytes"
  | 2 => some "vv_ieee_lane_u16"
  | 4 => some "vv_ieee_lane_u32"
  | 8 => some "vv_ieee_lane_words"
  | _ => none

private structure Store where
  span : Span
  value : Value
  vector : String
  deriving Inhabited

private def store? (field : Span × Value) : Option Store := do
  let (span, value) := field
  guard span.contiguous
  return ⟨span, value, ← cellType? span.layout.bytes⟩

private def extent (lanes : Nat) :=
  if lanes == PackedTranspose.recordLanes then "VV_IEEE_LANES" else toString lanes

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
private def replayTest (frame : LaneFrame p) (n : String) : ScalarOp Value Value → Array String
  | .fma p a b c =>
    let word := fun (v : Nat) => s!"UINT{p.width}_C({v})"
    let mask := word (2^(p.width-1)-1)
    let mag := fun x => s!"({inWidth frame (bitWidth p) x} & {mask})"
    -- Keep results in the first and last normal binades on the libm path.
    let edge := s!"(({n} & {mask}) - {word (2*p.unit)} >= {word ((p.special-3)*p.unit)})"
    let exactZero := s!"((({mag a} == 0) | ({mag b} == 0)) & ({mag c} == 0))"
    let test := convert s!"({edge} & !{exactZero})" "vv_ieee_lane_u32"
    #["#if !defined(__NO_MATH_ERRNO__)",
     s!"      if (math_errhandling & MATH_ERRNO) replay |= {test};", "#endif"]
  | _ => #[]

/-- Casts and basic arithmetic can affect floating status but do not call
    libm. Keep errno for sqrt, FMA and unclassified scalar operations. -/
private def maySetErrno : ScalarOp Value Value → Bool
  | .ofWord .. | .neg .. | .convert .. | .binary .. => false
  | _ => true

/-- Only the last replay condition can postpone a potentially invalid
    conversion until it is known to succeed on every lane. -/
private inductive LastCheck where
  | beforeFP (position : Nat)
  | none
  | predicate
  | cast (position : Nat) (direct : String)

/-- The last checked cast can run unmasked after all lanes pass. Earlier
    casts can feed later checks and must keep their safe operands. -/
private def LastCheck.finish (check : LastCheck) (body commit : Array String)
    (replay : Unit → Array String) (speculative saveErrno : Bool) : Array String := Id.run do
  if check matches .none then return body ++ commit
  let (attempt, success) := match check with
    | .beforeFP i => (body.extract 0 i, body.extract i body.size)
    | .cast i direct => (body.extract 0 i, #[direct] ++ body.extract (i+1) body.size)
    | _ => (body, #[])
  let mut lines := #[]
  if speculative then
    let save := if saveErrno then " const int saved_errno = errno;" else ""
    lines := lines.push ("      const vv_ieee_status status = vv_ieee_status_read();" ++ save)
  lines := lines.push "      vv_ieee_lane_u32 replay = 0;" ++ attempt
  lines := lines.push "      if (__builtin_reduce_or(replay)) {"
  if speculative then
    let restore := if saveErrno then " errno = saved_errno;" else ""
    lines := lines.push ("        vv_ieee_status_restore(status);" ++ restore)
  lines := (lines ++ replay ()).push "      } else {"
  return (lines ++ success ++ commit).push "      }"

private def target (plan : Plan p) (fma shuffle : Bool) : String :=
  let target := if fma then "defined(VV_IEEE_LANES) && defined(VV_IEEE_LANES_FMA)" else "defined(VV_IEEE_LANES)"
  let target := if plan.spans.any (·.layout.bytes > 1) then
    target ++ " && defined(VV_LITTLE_WORD) && defined(VV_BIG_WORD)" else target
  if !shuffle then target else
    s!"{target} && VV_IEEE_LANES == {PackedTranspose.recordLanes} && VV_HAS_BUILTIN(__builtin_shufflevector)"

private def publication (frame : LaneFrame p) (source : Nat → String) (size : String)
    (outputs : Array Store) (mayReplay : Bool) : Array String := Id.run do
  let mut lines := #[]
  for ⟨dst, result, outType⟩ in outputs do
    if outputs.size > 1 then lines := lines.push "      {"
    let width := if dst.layout.bytes == 8 then WordRep.word else .unsigned32
    lines := lines.push s!"      {outType} output = {convert (inWidth frame width result) outType};"
    lines := lines ++ byteOrder dst "output" size
    -- Keep replay results packed until commit. Direct maps can issue the
    -- low and high halves in order without extracting individual lanes.
    if mayReplay then lines := lines.push s!"      (memcpy)({dst.cAddress source frame.arg}, &output, sizeof output);"
    else
      lines := lines ++ #["      const unsigned char *cells = (const unsigned char *)&output;",
        s!"      uint8_t *dest = {dst.cAddress source frame.arg};",
        "      const size_t half = sizeof output / 2;",
        "      (memcpy)(dest, cells, half);",
        "      (memcpy)(dest + half, cells + half, sizeof output - half);"]
    if outputs.size > 1 then lines := lines.push "      }"
  for (i,v) in frame.writes do lines := lines.push s!"      {frame.place i} = ({inWidth frame .word v})[{size} - 1];"
  return lines

/-- The fitted prefix covers every memory access. Restore speculative effects before
    replaying an exceptional group in order, then resume packed execution. -/
def group? (frame : LaneFrame p) (replay : Unit → Array String) (share := false)
    (lanes := PackedTranspose.recordLanes) (checkedFirst := false) : Option (String × Array String) := do
  let plan := frame.plan
  guard (plan.fittedMap && plan.reductions.isEmpty)
  let size := extent lanes
  let outputs ← plan.body.fields.mapM store?
  let used := plan.usedTerms false
  let foldsWord := needsWordLiteral plan used
  let direct := plan.body.directBinary
  if foldsWord then
    guard direct
    let first := outputs[0]!.span
    guard (plan.spans.all (first.sameStride ·))
  -- Keep scalar NaN payload selection when folding admits a new packed group.
  let facts := plan.castFacts
  let early? := plan.conversionPreflight? used frame.writes
  let checks := if early?.isSome || direct && !foldsWord then none else some (plan.body.nonfiniteChecks used)
  let wideChecks := Thunk.mk fun _ => plan.body.nonfiniteChecks used .binary64
  let shared := (checks.map (sharedExponents plan.body used)).getD {}
  let records := Thunk.mk fun _ => (plan.body.recordReads used).filterMap fun stream reads => do
    guard (reads.complete stream)
    return (reads.first, PackedTranspose.firstBlock stream.fields lanes reads.little reads.big)
  let inputs := LaneInputs.bind frame "packed_env" share
  let floating := {frame with arg := inputs.word}
  let address := fun (s : Span) => s.cAddress inputs.source frame.arg
  let fitted := Thunk.mk fun _ => plan.body.upperBounds plan.body.fittedSpans
  let mut body := inputs.lines
  if !shared.isEmpty then body := body.push "      vv_ieee_lane_u32 exponent = 0;"
  let mut fma := false
  let mut shuffle := false
  let mut lastCheck := LastCheck.none
  let mut saveErrno := false
  for h : i in [:plan.body.terms.size] do
    unless used[i]! do continue
    if let some preflight := early? then
      if i == preflight.first && !preflight.tests.isEmpty then
        for test in preflight.tests do body := body.push (s!"      replay |= {compare frame test .unsigned32};")
        lastCheck := .beforeFP body.size
    let node := plan.body.terms[i]
    let args := if node.changesFPStatus then floating else frame
    let n := s!"lv{i}"
    let width := plan.laneRep (.term i)
    if let .fromInt32 p signed a := node then
      if plan.checkConversion node then
        let x := inWidth args .word a
        let offset := if signed then signed32Offset x else x
        body := body.push s!"      replay |= {convert s!"({offset} > UINT32_MAX)" "vv_ieee_lane_u32"};"
        lastCheck := .predicate
      let raw := floatingWord args .unsigned32 a
      let x := if signed then s!"((vv_ieee_lane_i32){raw})" else raw
      let result := bits p (convert x (floatType p))
      -- A synthesized unsigned vector conversion can produce -0 under
      -- downward rounding. The scalar integer cast is always nonnegative.
      let value := if signed then result else s!"({result} & UINT{p.width}_C({2^(p.width-1)-1}))"
      body := body.push s!"      const {ctype width} {n} = {value};"
      continue
    if let .trunc p kind a := node then
      let x := floatingWord args (bitWidth p) a
      let ty := match facts.kind p kind a with
        | .i32 => "vv_ieee_lane_i32"
        | .u32 => "vv_ieee_lane_u32"
        | .i64 => "vv_ieee_lane_i64"
        | .u64 => "vv_ieee_lane_words"
      let cast := fun raw : String =>
        let val := s!"(({floatType p})({raw}))"
        s!"      const {ctype width} {n} = ({ctype width}){convert val ty};"
      if early?.isSome then
        body := body.push (cast x)
        continue
      let valid := LaneInputs.validTrunc p kind x
      body := body.push s!"      replay |= {convert ("!" ++ valid) "vv_ieee_lane_u32"};"
      lastCheck := .cast body.size (cast x)
      body := body.push (cast s!"{valid} ? {x} : ({ctype (bitWidth p)})0")
      continue
    if let .zeros side x := node then
      let narrow := plan.wordCap x < UInt32.size
      let value := inWidth args (if narrow then .unsigned32 else .word) x
      let count := C.countZeros side narrow s!"({value})[j]"
      body := body ++ #[s!"      {ctype width} {n};",
        s!"      for (unsigned j = 0; j < {size}; ++j) {n}[j] = {count};"]
      continue
    if let .gather view layout index := node then
      let offset := s!"({inWidth args .word index})[j]"
      body := body ++ #[s!"      {ctype width} {n};", s!"      for (unsigned j = 0; j < {size}; ++j) " ++ "{"]
      body := body.appendList (readElement layout s!"{inputs.source view} + {offset}")
      body := (body.push s!"        {n}[j] = value;").push "      }"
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
    let rhs ← expression? args (early?.any (·.exactWords)) width node <|> do
      -- A fitted zero bound includes the final lane used for writeback.
      guard (node matches .binary ..)
      guard (StoredWord.argBound fitted.get (.reg i) == 0)
      return literal width "0"
    body := body.push s!"      const {ctype width} {n} = {rhs};"
    if let .scalar op := node then
      saveErrno := saveErrno || maySetErrno op
      fma := fma || (op matches .fma ..)
      if let some finite := checks then
        let mut tests := replayTest args n op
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
  let commit := publication frame inputs.source size outputs (!(lastCheck matches .none))
  let speculative := early?.isNone && !(checkedFirst && (lastCheck matches .cast ..))
  let lines := lastCheck.finish body commit replay speculative saveErrno
  return (target plan fma shuffle, lines)

def render? (frame : LaneFrame p) (admittedFP : Bool) (replay : Nat → Array String)
    (check : ConversionCheck) (share := false) : Option (String × Array String) := do
  let plan := frame.plan
  let lanes := mapLanes plan
  let size := extent lanes
  let (target,body) ← group? frame (fun () => replay lanes) share lanes (check == .beforeEffects)
  let guards := plan.cSeparationTests "lane_count" frame.place frame.arg frame.admittedByteLoans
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
  for i in plan.cursors do lines := lines.push s!"      {frame.place i} += {size};"
  return (target, lines ++ #[s!"      lane_count -= {size};",
    "    } while (lane_count >= " ++ size ++ ");", "  }"])

end Vive.Core.Native.PackedLanes
