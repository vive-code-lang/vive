import Vive.Values.Native.ContextCalls
import Vive.Values.Native.WordBlocks
import Vive.Values.CLayout.Types
import Vive.Values.Native.Emitter
import Vive.Values.Parallel.Site
import Vive.Values.Native.Instructions
import Vive.Values.Native.RecordValidation
import Vive.Values.Native.LinearByteFold
import Vive.Values.Native.WorkerPrototype
import Vive.Values.Native.Target
import Vive.C.Statement
import Vive.Values.Native.ForeignWorker
import Vive.Values.PackedLane
import Vive.Values.Native.CountedMap
import Vive.Values.BytePrefix
import Vive.Values.Check.CallAccess
import Vive.Values.WindowBounds
import Vive.Values.RangeBounds
import Vive.Values.WordInputs.Select
import Vive.Values.FixedBytePlan
import Vive.Values.StoredWordPlan
import Vive.Values.Optimize.CountedAccess
import Vive.Values.SignedProductPlan
import Vive.Values.StripLoop
import Vive.Values.Optimize.ShiftRuns
import Vive.Values.Optimize.ByteMoveRuns
import Vive.Values.Optimize.RepeatedStores
import Vive.Values.Optimize.IndexedFill
import Vive.Values.Optimize.BytePredicateRun
import Vive.Values.SlotUse.DiscardedDivResults
import Vive.Values.Optimize.CounterCycles
import Vive.Values.Optimize.LoadRunPlan
import Vive.Values.CallBounds.Plan
import Vive.Values.CursorBounds
import Vive.Values.Optimize.Compaction.Close
import Vive.Values.Optimize.Compaction.Vacancy

/-! Render planned workers as C functions, including their loops and tables. -/
open Vive.C (Statement)

namespace Vive.Values
namespace Native

open Instructions
open Target (clangX86Speed gccX86Speed)

abbrev TableWords := String → TableSpec → Result (Array UInt64)

private def Emitter.tabulation (e : Emitter) (tableWords : TableWords) : Result (List String) := do
  let some spec := e.proc.decl.tabulate | return []
  let words ← tableWords e.proc.decl.name spec
  let slot := e.place 0
  return ["  " ++ tableDeclaration words spec.width,
    "  if (" ++ slot ++ " < UINT64_C(" ++ toString spec.count ++ ")) { " ++ slot ++ " = table[" ++ slot ++ "]; return true; }"]

private def Emitter.fastLoads (e : Emitter) {failure : Nat} (group : LoadRuns.Group e.proc source failure pc)
    (fallback : Statement) : Result Statement := do
  let words ← e.contents source
  if let r :: _ := group.reads then
    let first := r.index.toNat
    if LoadRuns.consecutive r.dst first group.reads then
      let dst := e.place r.dst
      let last := "UINT64_C(" ++ toString (first + group.reads.length - 1) ++ ")"
      let begin := e.arg (.lit r.index)
      return "if (!(" ++ begin ++ " < " ++ words ++ ".len)) " ++ go failure ++
        " if (" ++ last ++ " < " ++ words ++ ".len) { " ++ dst ++ " = " ++ words ++
        ".data[" ++ last ++ "]; " ++ go group.finish ++ " } " ++ dst ++ " = " ++ words ++
        ".data[" ++ words ++ ".len - 1]; " ++ go failure
  let assignments := group.reads.map fun read =>
    e.place read.dst ++ " = " ++ words ++ ".data[" ++ e.arg (.lit read.index) ++ "];"
  let test := "UINT64_C(" ++ toString (LoadRuns.maximum group.reads) ++ ") < " ++ words ++ ".len"
  return "if (" ++ test ++ ") { " ++ Statement.join " " (assignments.map Statement.text ++ [go group.finish]) ++ " } " ++ fallback

private def fillBytes (dest value count : String) : String :=
  "(memset)(" ++ dest ++ ", (uint8_t)(" ++ value ++ "), (size_t)(" ++ count ++ "));"

/-- Lower the admitted stores together, retaining the scalar instructions for partial runs. -/
private def Emitter.repeatedStore (e : Emitter) (loop : RepeatedStores.Loop p head) (scalar : Statement) : Statement :=
  let view := e.place loop.view
  let index := e.place loop.index
  let count := e.place loop.count
  let width := toString loop.layout.bytes
  let packed := loop.layout.bytes == 3
  let address := view ++ ".data + start + " ++ width ++ "*i"
  let bounds := ["count != 0", "start <= " ++ view ++ ".len",
    "count <= (" ++ view ++ ".len - start) / " ++ width]
  let fits := if e.storedWords.admits head loop.value loop.layout then [] else
    (oversizedElement loop.layout).toList.map fun test => "!(" ++ test ++ ")"
  let header := "for (uint64_t i = 0; i < count; ++i) {"
  let scalarStores := [header] ++ writeElement loop.layout address ++ ["}"]
  let stores := if loop.layout == .u8 then
      ["#if " ++ gccX86Speed ++ " && defined(__SANITIZE_ADDRESS__)",
        fillBytes (view ++ ".data + start") "value" "count", "#else"] ++ scalarStores ++ ["#endif"]
    else if packed then
      ["uint8_t pattern[3];"] ++ writeElement loop.layout "pattern" ++
        [header, "    (memcpy)(" ++ address ++ ", pattern, sizeof pattern);", "}"]
    else scalarStores
  let fast := Statement.join "\n" <| (["{",
    "const uint64_t start = " ++ index ++ ", count = " ++ count ++ ", value = " ++ e.arg loop.value ++ ";",
    "if (" ++ String.intercalate " && " (bounds ++ fits) ++ ") {"] ++ stores).map Statement.text ++
    ([index ++ " = start + " ++ width ++ "*count;", count ++ " = 0;", go loop.finish, "}", "}"] : List Statement)
  (if packed then Statement.whenTarget clangX86Speed fast else fast) ++ "\n" ++ scalar

/-- Cover the complete nonempty interval once. A zero or partial span keeps
    the source guard and all its original successors. -/
private def Emitter.indexedFill (e : Emitter) (loop : IndexedFill.Loop p head) (scalar : Statement) : Statement :=
  let view := e.place loop.view
  let index := e.place loop.index
  let value := e.arg loop.value
  let tests := ["first < stop", "stop <= " ++ view ++ ".len"] ++
    (if e.storedWords.admits head loop.value .u8 then [] else [value ++ " <= UINT8_MAX"])
  Statement.join "\n" <| (["{", "const uint64_t first = " ++ index ++ ", stop = " ++ e.arg loop.bound ++ ";",
    "if (" ++ String.intercalate " && " tests ++ ") {",
    fillBytes (view ++ ".data + first") value "stop - first",
    index ++ " = stop;"].map Statement.text) ++ [go loop.finish, "}", "}", scalar]

/-- Emit one private helper per specialized unit. The caller has at least
    eight input bytes before its limit. -/
private def boundedCopyHelper (name : String) := String.intercalate "\n" [
  "#if " ++ Target.boundedCopySpeed,
  "static size_t " ++ name ++ "(const uint8_t *src, size_t size, uint64_t i, uint64_t read_stop,",
  "    uint8_t *dst, size_t capacity, uint64_t j, uint64_t write_stop, bool check_overlap) {",
  "  uint64_t src_end = read_stop < size ? read_stop : size;",
  "  uint64_t dst_end = write_stop < capacity ? write_stop : capacity;",
  "  if (i >= src_end || j >= dst_end) return 0;",
  "  size_t n = (size_t)(src_end - i), room = (size_t)(dst_end - j);",
  "  if (room < n) n = room;",
  "  src += (size_t)i; dst += (size_t)j;",
  "  if (check_overlap && vv_byte_ranges_overlap(src, n, dst, n)) return 0;",
  "  (memcpy)(dst, src, n);",
  "  return n;", "}", "#endif"]

private def Emitter.separateArgs (e : Emitter) (src dst : Nat) : Bool :=
  e.admittedByteLoans && ByteRanges.separateArgs e.proc.decl src dst

/-- Copy up to the first limit or view boundary. After a short view, the
    scalar header performs the original failing read or write. -/
private def Emitter.boundedCopy (e : Emitter) (site : BoundedCopy.Site e.proc) (scalar : Statement) : Statement :=
  let loop := site.loop
  let srcView := e.place loop.src
  let dstView := e.place loop.dst
  let i := e.place loop.read
  let j := e.place loop.written
  let checkOverlap := if e.separateArgs loop.src loop.dst then "false" else "true"
  let fast := Statement.join "\n" [
    "{", s!"const uint64_t read_stop = {e.arg loop.readStop}, write_stop = {e.arg loop.writeStop};",
    s!"if ({i} < read_stop && read_stop - {i} >= 8) " ++ "{",
    s!"  const size_t n = {e.copySymbol}({srcView}.data, {srcView}.len, {i}, read_stop,",
    s!"      {dstView}.data, {dstView}.len, {j}, write_stop, {checkOverlap});",
    "  if (n) {",
    s!"    {i} += n; {j} += n;",
    s!"    {e.place loop.byte} = {srcView}.data[{i} - 1];",
    "    if (" ++ j ++ " == write_stop) " ++ go loop.writeExit ++ " " ++ .jump (label site.head ++ "_copy_scalar"),
    "  }", "}", "}"]
  let fallback := Statement.whenTarget Target.boundedCopySpeed fast ++ "\n" ++
    Statement.mark (label site.head ++ "_copy_scalar") ++ " " ++ scalar
  (e.blockStreams.lookup site.head).elim fallback fun plan => e.blockStream site plan ++ "\n" ++ fallback

private def Emitter.stripStatement (e : Emitter) (index : String) : StripLoop.Statement → String
  | .set d a => e.place d ++ " = " ++ e.arg a ++ ";"
  | .bin f d a b => e.place d ++ " = " ++ binExpr e.layout.namePrefix f (e.arg a) (e.arg b) ++ ";"
  | .read d v layout => String.intercalate "\n" (["{"] ++
      readElement layout (e.place v ++ ".data + " ++ index) ++ [e.place d ++ " = value;", "}"])

private def Emitter.strip (e : Emitter) (loop : StripLoop.Loop e.proc) (fallback : Statement) : Statement :=
  let index := e.place loop.counter
  let stride := e.arg (.lit loop.stride)
  let guards := ["first <= last", "last <= UINT64_MAX - " ++ stride] ++ loop.views.map fun v =>
    let len := e.place v ++ ".len"
    len ++ " >= " ++ stride ++ " && last <= " ++ len ++ " - " ++ stride
  let operations := String.intercalate "\n" (loop.body.map (e.stripStatement index))
  let fast := Statement.join "\n" ["{",
    "const uint64_t first = " ++ index ++ ", last = " ++ e.place loop.limit ++ ";",
    "if (" ++ String.intercalate " && " guards ++ ") {",
    "const uint64_t trips = (last - first) / " ++ stride ++ " + 1, full = trips - trips % 8;",
    "uint64_t j = 0;", "for (; j < full; j += 8) {", "#pragma GCC unroll 1", "for (unsigned lane = 0; lane < 8; ++lane) {",
    index ++ " = first + (j + lane) * " ++ stride ++ ";", operations, "}", "}", "for (; j < trips; ++j) {",
    index ++ " = first + j * " ++ stride ++ ";", operations, "}", index ++ " = first + trips * " ++ stride ++ ";",
    go loop.finish, "}", "}", .mark (label loop.header ++ "_scalar")]
  Statement.whenTarget gccX86Speed fast ++ "\n" ++ fallback

/-- A certified sequential scan can use a snapshot move only in the matching
    direction and only when every source and destination access will succeed.
    Other cases execute the original CFG, including its partial refusal state. -/
private def Emitter.byteMove (e : Emitter) (scan : ByteMoveRuns.Loop p head) (scalar : Statement) : Statement := Id.run do
  let view := e.place scan.data
  let src := e.place scan.src
  let dst := e.place scan.dst
  let left := e.place scan.left
  let value := e.place scan.value
  let (guards, firstSrc, firstDst, lastRead, change) := match scan.direction with
    | .forward =>
      ([s!"{dst} <= {src}", s!"{src} <= {view}.len", s!"{left} <= {view}.len - {src}"],
        src, dst, s!"{src} + {left} - 1", "+=")
    | .backward =>
      ([s!"{src} <= {dst}", s!"{dst} <= {view}.len", s!"{left} <= {src}"],
        s!"({src} - {left})", s!"({dst} - {left})", s!"{src} - {left}", "-=")
  let checks := String.intercalate " && " (s!"{left} != 0" :: guards)
  let work : List Statement := [s!"{value} = {view}.data[{lastRead}];",
    s!"memmove({view}.data + {firstDst}, {view}.data + {firstSrc}, (size_t){left});",
    s!"{src} {change} {left};", s!"{dst} {change} {left};", s!"{left} = 0;", go scan.finish]
  return "if (" ++ checks ++ ") { " ++ Statement.join " " work ++ " } " ++ scalar

private def Emitter.overlapGuard (e : Emitter) (src dst : Nat) (read written : String) : List String :=
  if e.separateArgs src dst then [] else
    [s!"!vv_byte_ranges_overlap({e.place src}.data, {read}, {e.place dst}.data, {written})"]

/-- Leave the final word to the checked CFG so its private temporaries and both
    cursors reach their original continuation. -/
private def Emitter.swapWordPrefix (e : Emitter) (spec : MapSpec) (b : IdentityMap.Body)
    (scalar : Statement) : Statement :=
  let src := e.place b.source
  let dst := e.place b.dest
  let read := e.place b.read
  let written := e.place b.written
  let length := e.place b.length
  let width := spec.input.bytes
  let tests := [s!"{read} == 0", s!"{written} == 0", s!"{length} > {width}", s!"{length} % {width} == 0",
    s!"{length} == {src}.len", s!"{length} <= {dst}.len"] ++ e.overlapGuard b.source b.dest length length
  let steps := [s!"const size_t stop = (size_t){length} - {width};",
    s!"const uint8_t *restrict from = {src}.data;", s!"uint8_t *restrict to = {dst}.data;",
    s!"for (size_t pos = 0; pos < stop; pos += {width}) " ++ "{"] ++
    readElement spec.input "from + pos" ++ writeElement spec.output "to + pos" ++
    ["}", s!"{read} = stop;", s!"{written} = stop;"]
  Statement.text ("if (" ++ String.intercalate " && " tests ++ ") {\n" ++
    String.intercalate "\n" steps ++ "\n} ") ++ scalar

private def Emitter.packedPrefix (e : Emitter) (b : IdentityMap.Body) (layout : ByteLayout)
    (scalar : Statement) : Statement :=
  let src := e.place b.source
  let dst := e.place b.dest
  let read := e.place b.read
  let written := e.place b.written
  let length := e.place b.length
  let selector := e.place (b.dest+1)
  let w := layout.bytes
  let guards := [s!"{read} == 0", s!"{written} == 0", s!"{length} > {w}", s!"{length} == {src}.len",
    s!"{length} % {w} == 0", s!"{length} / {w} <= {dst}.len", s!"({selector} & 7) == 0",
    s!"{selector} < {w*8}"] ++ e.overlapGuard b.source b.dest length s!"{length} / {w}"
  let byte := if layout.bigEndian then s!"{w-1} - ({selector} >> 3)" else s!"({selector} >> 3)"
  let steps := [s!"const size_t last = (size_t){length} / {w} - 1;",
    s!"const uint8_t *restrict lane = {src}.data + ({byte});", s!"uint8_t *restrict out = {dst}.data;",
    s!"for (size_t i = 0; i < last; ++i) out[i] = lane[i * {w}];",
    s!"{read} = last * {w};", s!"{written} = last;"]
  Statement.text ("\n#ifndef __OPTIMIZE_SIZE__\nif (" ++ String.intercalate " && " guards ++ ") {\n" ++
    String.intercalate "\n" steps ++ "\n}\n#endif\n") ++ scalar

private def countedLabel (head pc : Nat) := label pc ++ "_bounded_" ++ toString head
private def countedScalar (head : Nat) := label head ++ "_bounded_scalar"
private def countedSpeed := "defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

private def Emitter.loopHeader (e : Emitter) (loop : StructuredLoop.Loop e.proc) (scalar : Statement) : Statement :=
  let test := e.arg (.reg loop.index) ++ " < " ++ e.arg loop.limit
  -- A body can reset its counter. C11 permits some loops with nonconstant
  -- controlling expressions to be assumed terminating.
  .target Target.clangX86Speed ("#pragma clang loop unroll_count(8)\nfor (;;) {\nif (!(" ++ test ++ ")) break;") scalar

private def loopBack (loop : StructuredLoop.Loop p) (scalar : Statement) : Statement :=
  .target Target.clangX86Speed ("continue;\n}\n" ++ go loop.finish) scalar

private def shortLabel (head copy pc : Nat) := s!"{label pc}_short_{head}_{copy}"
private def shortScalar (head : Nat) := label head ++ "_long"

private def Emitter.shortGate (e : Emitter) (trip : StructuredLoop.ShortTrip e.proc)
    (scalar : Statement) : Statement :=
  let index := e.place trip.index
  let bound := e.place trip.bound
  "if (!(" ++ index ++ " < " ++ bound ++ ")) " ++ go trip.finish ++
    " if (" ++ bound ++ " - " ++ index ++ " <= UINT64_C(2)) " ++
    Statement.jump (shortLabel trip.head 0 (trip.head+1)) ++ " " ++ go (trip.head+1) ++
    "\n" ++ Statement.mark (shortScalar trip.head) ++ " " ++ scalar

private def Emitter.shortBody (e : Emitter) (p : Checked) (plans : List (List Nat))
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool)
    (trip : StructuredLoop.ShortTrip e.proc) : Result Statement := do
  let mut copies := #[]
  let steps ← (List.range' (trip.head+1) (trip.finish-trip.head-2)).mapM fun pc => do
    let .step op yes no := e.proc.code[pc]! | throw "expected an instruction inside the short loop"
    return (pc,yes,← emitOp p e plans pc op yes no window ranges hot)
  for copy in [:2] do
    let name := shortLabel trip.head copy
    for (pc,yes,step) in steps do
      copies := copies.push (Statement.mark (name pc) ++ " " ++ step.retarget (label yes) (name yes))
    let next := if copy == 0 then
      "if (" ++ e.place trip.index ++ " < " ++ e.place trip.bound ++ ") " ++
        Statement.jump (shortLabel trip.head 1 (trip.head+1)) ++ " " ++ go trip.finish
      else go trip.finish
    copies := copies.push (Statement.mark (name (trip.finish-1)) ++ " " ++ next)
  return Statement.whenTarget countedSpeed (Statement.join "\n" copies.toList)

private def Emitter.countedGate (e : Emitter) (loop : CountedAccess.Loop e.proc e.storedWords)
    (scalar : Statement) : Statement := Id.run do
  let count := "(" ++ e.arg loop.bound ++ " - " ++ e.place loop.control ++ ")"
  let active := e.place loop.control ++ " < " ++ e.arg loop.bound
  let checks := ((loop.fields.map (·.need)).eraseDups).flatMap fun need =>
    match need with
    | .extent view bytes => [e.place view ++ ".len >= UINT64_C(" ++ toString bytes ++ ")"]
    | .cursor view index stride =>
      let len := e.place view ++ ".len"
      let base := e.place index
      [base ++ " <= " ++ len, count ++ " <= (" ++ len ++ " - " ++ base ++ ") / UINT64_C(" ++ toString stride ++ ")"]
  let rows := loop.rows.toList.flatMap fun plan => plan.needs.map fun need =>
    let cap := match need.capacity with
      | .bytes view => e.place view ++ ".len"
      | .word arg => e.arg arg
    s!"{e.arg loop.bound} <= {cap} / UINT64_C({need.stride})"
  return "if (" ++ String.intercalate " && " (active :: (checks ++ rows)) ++ ") " ++
    Statement.jump (countedLabel loop.head loop.head) ++ "\n" ++ Statement.mark (countedScalar loop.head) ++ " " ++ scalar

private def Emitter.countedBody (e : Emitter) (p : Checked) (plans : List (List Nat))
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool)
    (loop : CountedAccess.Loop e.proc e.storedWords) : Result Statement := do
  let fast := countedLabel loop.head
  let test := "if (" ++ e.place loop.control ++ " < " ++ e.arg loop.bound ++ ") " ++
    Statement.jump (fast (loop.head+1)) ++ " " ++ go loop.exit
  let steps ← loop.body.mapM fun pc => do
    let stmt ← match e.proc.code[pc]! with
      | .jump dst => pure (Statement.jump (fast dst))
      | .step op yes no => do
        if loop.rows.any (·.tests.contains pc) then pure (Statement.jump (fast yes))
        else
          let read := loop.fields.any (·.pc == pc) || loop.rows.any (·.reads.contains pc)
          let narrow := loop.rows.any (·.narrow.contains pc)
          let step ← emitOp p e plans pc op yes no window ranges hot read narrow
          pure (step.retarget (label yes) (fast yes))
      | _ => throw "unexpected terminal in a counted byte loop"
    return Statement.mark (fast pc) ++ " " ++ stmt
  return Statement.whenTarget countedSpeed (Statement.join "\n" ((Statement.mark (fast loop.head) ++ " " ++ test) :: steps))

private def Emitter.finitePrelude (e : Emitter) (c : FiniteFma.Caller) : Statement := Id.run do
  let n := e.place c.bound
  let views := [e.place c.left, e.place c.right]
  let affordable := views.map fun v => v ++ ".len / 256 <= " ++ n
  let scans := views.map fun v => "vv_finite_f32_view(" ++ v ++ ".data, " ++ v ++ ".len)"
  let test := String.intercalate " && " ([n ++ " >= 8"] ++ affordable ++ scans)
  return .whenTarget finiteFmaTarget ("  const bool vv_finite_inputs = " ++ test ++ ";")

private def Emitter.finiteLoop (e : Emitter) (row : FiniteFma.Row) (original : Statement) : Statement := Id.run do
  let left := e.place row.left
  let right := e.place row.right
  let first := e.place row.first
  let second := e.place row.second
  let n := e.place row.count
  let variables := row.accumulators.map e.place
  let interval := fun (i v : String) =>
    i ++ " <= " ++ v ++ ".len && " ++ n ++ " <= (" ++ v ++ ".len - " ++ i ++ ") / 32"
  let test := String.intercalate " && " [n ++ " != 0", "((" ++ first ++ " | " ++ second ++ ") & 3) == 0",
    interval first left, interval second right]
  let gather := "uint32_t vv_acc[8] = { " ++ String.intercalate ", " variables ++ " };"
  let run := "vv_finite_fma_row(vv_acc, " ++ left ++ ".data + " ++ first ++ ", " ++ right ++
    ".data + " ++ second ++ ", " ++ n ++ ")"
  let stores := variables.zipIdx.map fun (v,k) => v ++ " = vv_acc[" ++ toString k ++ "];"
  let advance := [first ++ " += 32 * " ++ n ++ ";", second ++ " += 32 * " ++ n ++ ";", n ++ " = 0;"]
  let fast : Statement := "if (" ++ test ++ ") { " ++ gather ++ " if (" ++ run ++ ") { " ++
    String.intercalate " " (stores ++ advance) ++ " " ++ go row.finish ++ " } } "
  return fast ++ Statement.mark (label row.head ++ "_scalar") ++ " " ++ original

private def Emitter.bytePredicateRun (e : Emitter) (p : BytePredicateRun.Plan) (original : Statement) : Statement := Id.run do
  let index := e.place p.index
  let view := e.place p.view
  let bound := e.arg p.limit
  let byte := e.place p.byte
  let data := view ++ ".data[(size_t)" ++ index ++ "]"
  let constant := fun (x : Nat) => "UINT64_C(" ++ toString x ++ ")"
  let mask := p.mask.bits
  let val := p.mask.value
  let wide := fun b => constant (BytePredicateRun.broadcast b).toNat
  -- Enter only from the accepting edge. One scalar iteration keeps a lone
  -- accepted byte between two other classes off the wide path.
  let target := label p.head ++ "_predicate"
  let path := original.retarget (label p.head) target ++ "\n" ++ Statement.mark target ++ " {\n"
  let path := path ++ "  if (" ++ index ++ " >= " ++ bound ++ " || " ++ index ++ " >= " ++ view ++ ".len) " ++ go p.head ++ "\n"
  let path := path ++ "  " ++ byte ++ " = " ++ data ++ ";\n"
  let advance : Statement := "  ++" ++ index ++ ";\n"
  let path := if p.bumpFirst then path ++ advance else path
  let path := path ++ "  if ((" ++ byte ++ " & " ++ constant mask.toNat ++ ") != " ++ constant val.toNat ++ ") " ++ go p.mismatch ++ "\n"
  let path := if p.bumpFirst then path else path ++ advance
  let mut path := path ++ "  const uint64_t stop = " ++ bound ++ " < " ++ view ++ ".len ? " ++ bound ++ " : " ++ view ++ ".len;\n"
  for words in [8,1] do
    let bytes := toString (8*words)
    let mismatch := (List.range words).map fun i =>
      "((q[" ++ toString i ++ "] & " ++ wide mask ++ ") ^ " ++ wide val ++ ")"
    let loop := String.intercalate "\n" [
      "  while (stop - " ++ index ++ " >= " ++ bytes ++ ") {",
      "    uint64_t q[" ++ toString words ++ "]; (memcpy)(q, " ++ view ++ ".data + (size_t)" ++ index ++ ", sizeof q);",
      "    if (" ++ String.intercalate " | " mismatch ++ ") break;",
      "    " ++ index ++ " += " ++ bytes ++ "; " ++ byte ++ " = " ++ view ++ ".data[(size_t)" ++ index ++ " - 1];",
      "  }"]
    path := path ++ loop ++ "\n"
  return .target countedSpeed (path ++ "} " ++ go p.head) original

/-- The fast copy uses the same instruction renderer as its fallback. Its
    additional bounds facts hold only after the lowering plan's guard. -/
private def Emitter.ownerLoop (e : Emitter) (p : Checked) (v : WordFlow.Version)
    (code : List (Instr × Nat)) (plans : List (List Nat)) : Result (List Statement) := do
  let n := e.proc.code.size
  let (gate, pass, test, distinct) := match v.guard with
    | .iteration g =>
      let i := e.place g.index
      let tests := (i ++ " < " ++ e.arg g.limit) :: g.owners.map (fun s => i ++ " < " ++ e.place s ++ ".len")
      let distinct := match g.owners with | [a,b] => if a != b then some (a,b) else none | _ => none
      (n + v.header, n + v.region.first, String.intercalate " && " tests, distinct)
    | .entry g =>
      let limit := e.arg g.limit
      (2*n + v.header, n + v.header, e.place g.index ++ " <= " ++ limit ++ " && " ++ limit ++ " < " ++ e.place g.owner ++ ".len", none)
  let assume := distinct.elim "" fun (a,b) =>
    "\n#if defined(__has_builtin)\n#if __has_builtin(__builtin_assume_separate_storage)\n" ++
    s!"__builtin_assume_separate_storage({e.place a}.data, {e.place b}.data);" ++ "\n#endif\n#endif\n"
  let mut hot := [Statement.mark (label gate) ++ " if (" ++ test ++ ") { " ++ assume ++ go pass ++ " } " ++ go v.header]
  for (ins,pc) in code do
    unless v.region.contains pc do continue
    let stmt ← match ins.retarget (v.region.target v.header n (gate != n+v.header) true pc) with
      | .step op yes no => emitOp p e plans pc op yes no none {} false (ownerInBounds := v.unchecked pc)
      | .jump dst => pure (go dst)
      | .ret ok => pure (Statement.text s!"return {ok};")
      | .fault => e.faultJump plans pc []
    hot := (Statement.mark (label (n+pc)) ++ " " ++ stmt) :: hot
  return hot.reverse

private def WordFlow.Version.gate (v : WordFlow.Version) (n : Nat) : Nat :=
  (match v.guard with | .iteration _ => n | .entry _ => 2*n) + v.header

private def Emitter.emitBody (e : Emitter) (p : Checked) (tableWords : TableWords) (code : List (Instr × Nat))
    (folds : List LinearByteFold.Plan) (sites : List Parallel.Site)
    (plans : List (List Nat)) (window : Option (Window.Plan e.proc))
    (ranges : Range.Plan e.proc) (hot : Bool) (declaration : String) (entry : List String := [])
    (finiteWorker : Bool := false) : Result String := do
  let entry := entry.map Statement.text
  let entry := (e.wordBlock.map fun plan => wordBlockEntry (e.place 0) plan).toList ++ entry
  let entry := (e.finiteCaller.map e.finitePrelude).toList ++ entry
  let entry := match BytePrefix.entry? e.proc with
    | none => entry
    | some fields =>
      let test := match byteExtent? fields.fields.need with
        | some extent => "if (" ++ e.place fields.source ++ ".len < UINT64_C(" ++ toString extent ++ ")) "
        | none => ""
      entry ++ ["  " ++ test ++ go fields.failure]
  let identity := IdentityMap.analyze p e.proc
  let packed := PackedLane.analyze p e.proc
  let captured := if e.banked || identity.isSome || packed.isSome then none else
    CountedMap.render? p e plans window ranges hot
  let byteRuns := code.filterMap fun (ins,pc) => match ins with
    | .step (.cmp .lt (.reg _) _) .. | .step (.cmp .eq (.reg _) _) .. => BytePredicateRun.find? e.proc pc
    | _ => none
  let recordWords := e.recordWords
  -- The joined site's reserved PCs are calls. A record lap only reads bytes,
  -- assigns words and jumps, so it never consumes a worker call or dispatch.
  let records := if e.recordFields.isEmpty then
    RecordValidation.plans e.proc (fun _ => recordWords) else {}
  let cycles := CounterCycles.analyze e.proc
  let counted := (CountedAccess.select e.proc e.storedWords).filter fun loop =>
    loop.rows.isSome || loop.fields.any fun field =>
      !e.byteFits field.pc field.view field.index field.layout.bytes &&
      !(field.layout == .u8 && ranges.admits hot field.pc field.view field.index)
  let recovered := e.structuredLoops.filter fun loop =>
    !counted.any (·.head == loop.head) && !e.strips.any (·.header == loop.head)
  let structured := recovered.filter fun loop => loop.limit matches .lit _
  let short := recovered.filterMap (·.short?)
  let mut body := #[]
  let mut next := 0
  for (ins,i) in code do
    if sites.any (fun s => s.inside i) then continue
    let stmt : Statement ← match ins with
      | .ret ok => pure (Statement.text (if ok then "return true;" else "return false;"))
      | .fault => e.faultJump plans i []
      | .jump pc =>
        if e.strips.any (fun l => l.finish-1 == i) then
          pure (.target gccX86Speed (.jump (label pc ++ "_scalar")) (go pc))
        else pure (go pc)
      | .step op yes no =>
        match cycles.rewrite? i op yes no with
        | some (.advance key) =>
          let index := e.place key.index
          let limit := e.arg key.limit
          pure (Statement.text s!"if ({index} < {limit}) {index} = {limit}; " ++ go key.finish)
        | some (.jump target) => pure (go target)
        | none => emitOp p e plans i op yes no window ranges hot
    let stmt := (e.strips.find? (·.header == i)).elim stmt fun loop => e.strip loop stmt
    let stmt := (folds.find? (·.head == i)).elim stmt fun loop =>
      Statement.whenTarget countedSpeed (e.linearByteFold loop) ++ "\n" ++ stmt
    let stmt := match ins with
      | .step (.cmp .lt (.reg _) _) .. | .step (.cmp .eq (.reg _) _) .. =>
        (IndexedFill.find? e.proc i).elim stmt fun loop => e.indexedFill loop stmt
      | _ => stmt
    let stmt := (byteRuns.find? (·.latch == i)).elim stmt fun run => e.bytePredicateRun run stmt
    let stmt := match packed with
      | some plan => if plan.head == i then e.packedPrefix plan.body plan.spec.input stmt else stmt
      | none => stmt
    let stmt := match identity with
      | some map => Id.run do
        let b := map.body
        if map.head != i then return stmt
        if map.action == .swapWord then return e.swapWordPrefix map.spec b stmt
        let src := e.place b.source
        let dst := e.place b.dest
        let index := e.place b.read
        let written := e.place b.written
        let length := e.place b.length
        let mut guards := [index ++ " == 0", written ++ " == 0", length ++ " == " ++ src ++ ".len"]
        let mut work : List Statement := []
        if b.dest != b.source then
          guards := guards ++ [length ++ " <= " ++ dst ++ ".len"] ++
            e.overlapGuard b.source b.dest (src ++ ".len") (dst ++ ".len")
          work := [s!"vv_copy_disjoint({dst}.data, {src}.data, {length});"]
        work := work ++ ([index ++ " = " ++ length ++ ";", written ++ " = " ++ length ++ ";", go b.finish] : List Statement)
        return "if (" ++ String.intercalate " && " guards ++ ") { " ++ Statement.join " " work ++ " } " ++ stmt
      | none => stmt
    let (text, after) ← match ins with
      | .step (.cmp .lt (.reg _) _) .. =>
        let stmt := (e.boundedCopies.find? (·.loop.postTest == i)).elim stmt fun site =>
          .target Target.boundedCopySpeed (stmt.retarget (label site.head) (label site.head ++ "_copy_scalar")) stmt
        let stmt := (e.boundedCopies.find? (·.head == i)).elim stmt fun site => e.boundedCopy site stmt
        pure (stmt, next)
      | .step (.byteStore _ (.reg _) _ _) .. =>
        match RepeatedStores.find? e.proc i with
        | some loop => pure (e.repeatedStore loop stmt, next)
        | none => pure (stmt, next)
      | .step (.cmp .eq (.reg _) (.lit 0)) .. =>
        match ShiftRuns.find? e.proc i with
        | none =>
          match ByteMoveRuns.find? e.proc i with
          | some scan => pure (e.byteMove scan stmt, next)
          | none => pure (stmt, next)
        | some loop =>
          let word := e.place loop.word
          let acc := e.place loop.accumulator
          let count := "(UINT64_C(64) - vv_clz64(" ++ word ++ "))"
          let step := e.arg (.lit loop.increment)
          let counted := "if (" ++ word ++ " != 0) { " ++ acc ++ " += " ++ count ++ " * " ++ step ++ "; " ++
            word ++ " = 0; } " ++ go loop.finish
          -- GCC's x86 backend already recognizes the scalar recurrence. Keeping
          -- its input also preserves its branch layout for the enclosing code.
          let select := Statement.target "defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__)" stmt counted
          pure (select, next)
      | .step (.load _ source (.lit _)) _ failure =>
        match if i < next then none else LoadRuns.atPC? e.proc source i failure with
        | some group => pure (← e.fastLoads group stmt, i + group.reads.length)
        | none => pure (stmt, next)
      | _ => pure (stmt, next)
    next := after
    -- Keep the original labelled body, including entry from outside the loop.
    -- Only its comparison and latch acquire structured C syntax.
    let text := match ins with
      | .step (.cmp .lt (.reg _) (.lit _)) .. =>
        (structured.find? (·.head == i)).elim text fun l => e.loopHeader l text
      | .jump _ =>
        (structured.find? (fun l => l.finish-1 == i)).elim text fun l => loopBack l text
      | _ => text
    let text := captured.elim text fun (head, fast) =>
      if head == i then Statement.whenTarget countedSpeed fast ++ "\n" ++ text else text
    let text := (counted.find? (fun l => l.finish-1 == i)).elim text fun l =>
      .target countedSpeed (text.retarget (label l.head) (countedScalar l.head)) text
    let text := (counted.find? (·.head == i)).elim text fun l =>
      .target countedSpeed (e.countedGate l text) text
    let text := (short.find? (·.head == i)).elim text fun trip =>
      .target countedSpeed (e.shortGate trip text) text
    let text := (short.find? (fun trip => trip.finish-1 == i)).elim text fun trip =>
      .target countedSpeed (text.retarget (label trip.head) (shortScalar trip.head)) text
    let text := if finiteWorker then (e.finiteRow.elim text fun row =>
      if row.head == i then e.finiteLoop row text
      else if row.back == i then text.retarget (label row.head) (label row.head ++ "_scalar")
      else text) else text
    let text := match ins with
      | .jump dst => if (records[dst]?).any (·.back == i) then text.retarget (label dst) (recordScalar dst) else text
      | _ => text
    let text := (records[i]?).elim text fun plan =>
      Statement.text (e.recordGate recordWords plan) ++ .mark (recordScalar i) ++ " " ++ text
    let text := e.flow.version.elim text fun v =>
      if i != v.header && !v.region.contains i then text.retarget (label v.header) (label (v.gate e.proc.code.size)) else text
    body := body.push (Statement.mark (label i) ++ " " ++ text)
  let exits ← plans.zipIdx.mapM fun (plan,i) => do
    let drops ← plan.mapM fun slot => do return e.layout.drop (← e.typeAt slot) (e.place slot)
    return Statement.mark ("F" ++ toString i) ++ " " ++ String.intercalate " " (drops ++ ["return -1;"])
  let locals := e.proc.decl.locals.zipIdx.filterMap fun (s,j) => do
    let i := e.argumentCount + j
    if let some (.literal b) := s.byteSource then some (e.byteLiteralDecl i b)
    else if s.byteSource.isSome then none
    else if e.discardedDivResults.contains i || e.recordFields.any (fun p => (p.field? i).isSome) then none else
      let ordinary := "  " ++ e.layout.ctype s.ty ++ " " ++ e.place i ++ ";"
      if e.lowWords.contains i then some ("#if " ++ gccX86Speed ++ "\n  uint32_t " ++ e.place i ++ ";\n#else\n" ++ ordinary ++ "\n#endif")
      else some ordinary
  let prelude := ((← e.tabulation tableWords) ++ locals).map Statement.text
  let countedBodies ← counted.mapM (e.countedBody p plans window ranges hot)
  let shortBodies ← short.mapM (e.shortBody p plans window ranges hot)
  let fast ← e.flow.version.elim (pure []) fun v => e.ownerLoop p v code plans
  let first := e.flow.version.elim 0 fun v => if v.header == 0 then v.gate e.proc.code.size else 0
  let lines := prelude ++ entry ++ ["  " ++ go first] ++ body.toList ++ fast ++ countedBodies ++ shortBodies ++ exits
  return C.function declaration lines

private def Emitter.emitWorker (e : Emitter) (p : Checked) (read : LinearByteFold.ReadTable)
    (prototype : String) (code : List (Instr × Nat)) (folds : List LinearByteFold.Plan)
    (sites : List Parallel.Site) : Result String := do
  let plans ← e.cleanups code
  let window := Window.select e.proc
  let plan := e.ranges
  let ordinary := {e with stores := none}
  if plan.guarded.isEmpty then
    let base ← ordinary.emitBody p read code folds sites plans window plan false prototype
    if e.finiteRow.isNone then return base
    let finite ← ordinary.emitBody p read code folds sites plans window plan false (e.prototype "_finite") [] true
    return base ++ "\n\n#if " ++ finiteFmaTarget ++ "\n" ++ finite ++ "\n#endif"
  let fast ← ordinary.emitBody p read code folds sites plans window plan true (e.prototype "_range")
  let guards := plan.guards
  let gate := String.intercalate " && " <| guards.map fun (owner,n) =>
    e.place n ++ " <= " ++ e.place owner ++ ".len"
  let call := fun (suffix : String) (values : List Nat) =>
    let args := (List.range e.argumentCount).map fun i =>
      (if values.contains i && !ordinary.valueInputs.contains i then "*a" else "a") ++ toString i
    procName e.layout.namePrefix e.names e.proc.decl.name ++ suffix ++ "(" ++ String.intercalate ", " ((if e.banked then ["banks"] else []) ++ args) ++ ")"
  let dispatch := "  if (" ++ gate ++ ") return " ++ call "_range" [] ++ ";"
  if !Range.outlinesFallback guards then
    let body ← ordinary.emitBody p read code folds sites plans window plan false prototype [dispatch]
    return String.intercalate "\n\n" [fast,body]
  let localWords := if e.proc.decl.body.any (·.tailCall) then [] else WordInputs.select e.proc
  let fallback := {ordinary with valueInputs := ordinary.valueInputs ++ localWords}
  let checked ← fallback.emitBody p read code folds sites plans window plan false (fallback.prototype "_checked" true)
  let wrapper := prototype ++ " {\n" ++ dispatch ++ "\n  return " ++ call "_checked" localWords ++ ";\n}"
  let mut bodies := [fast,checked,wrapper]
  if e.stores.isSome then
    bodies := bodies ++ [← e.emitBody p read code folds sites plans window plan true (e.prototype "_full")]
  return String.intercalate "\n\n" bodies

-- A checked resident procedure returns the selected item on both ordinary
-- exits. Lend its initialized C slot directly. A fault may instead discharge
-- the other parked owners, so faulting workers retain the cursor/unwind body.
private def Emitter.residentBody? (e : Emitter) (p : Checked) (prototype : String) :
    Result (Option String) := do
  if e.banked then return none
  let some edit := p.residentEdits.lookup e.proc.decl.name | return none
  if e.faulty.contains e.proc.decl.name then return none
  let .buf elem ← e.typeAt edit.root | return none
  let root := e.place edit.root
  let first := e.place edit.first
  let count := e.place edit.count
  let index := e.place edit.index
  let cell := e.layout.typedCell elem root (first ++ " + " ++ index)
  let values := e.inputsByName[edit.target]?.getD []
  let actual := fun pos value => (if values.contains pos then "" else "&") ++ value
  let arguments := actual 0 cell :: edit.stateArgs.zipIdx.map (fun (i,j) => actual (j+1) (e.place i))
  let symbol := procName e.layout.namePrefix e.names edit.target
  return some (prototype ++ " {\n  if (" ++ first ++ " > " ++ root ++ ".len || " ++ count ++
    " > " ++ root ++ ".len - " ++ first ++ " || " ++ index ++ " >= " ++ count ++
    ") return false;\n  return " ++ symbol ++ "(" ++ String.intercalate ", " arguments ++ ");\n}")

/-- Private banks are owned by this activation. The body borrows their
    addresses, so ordinary returns and fault returns use the same disposal. -/
private def Emitter.activation (e : Emitter) (prototype body : String) (count : Nat) : String :=
  let args := List.range e.argumentCount
  let rows := args.map e.bank ++ (List.range count).map (fun i => s!"&locals[{i}]")
  let target := procName e.layout.namePrefix e.names e.proc.decl.name ++ "_body"
  let call := target ++ "(" ++ String.intercalate ", " ("frame" :: args.map (fun i => s!"a{i}")) ++ ")"
  body ++ "\n\n" ++ C.function prototype [
    s!"  struct vive_row locals[{count}]" ++ " = {0};", s!"  vive_init_private(locals, {count});",
    "  struct vive_row *frame[] = {" ++ String.intercalate ", " rows ++ "};",
    s!"  int status = {call};", s!"  vive_dispose(locals, {count});", "  return status;"]

private def Emitter.emit (e : Emitter) (p : Checked) (read : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) (prototype : String) (sites : List Parallel.Site) :
    Result (String × Option FoldSymbols) := do
  if let some symbol := e.proc.decl.foreignSymbol then
    return (e.foreignBody (procName e.layout.namePrefix e.names e.proc.decl.name) symbol p.records,none)
  if let some body ← e.residentBody? p prototype then return (body,none)
  let e := {e with discardedDivResults := SlotUse.discardedDivResults e.proc}
  let code ← e.proc.reachable
  let folds := LinearByteFold.plans p read prepared e.proc code
  let symbols := if folds.any (·.kernel.usesProducts) then some e.foldSymbols.get else none
  let privateBanks := e.frames.privateBanks[e.proc.decl.name]?
  let body ← e.emitWorker p read (if privateBanks.isSome then e.prototype "_body" else prototype) code folds sites
  return (privateBanks.elim body (e.activation prototype body), symbols)

def WorkerBody.render (p : Checked) (emitters : List Emitter) (inlineRoot : Option String)
    (tableWords : TableWords) (prepared : LinearByteFold.PreparedKernels) : Result (List String) := do
  let contexts := ContextCalls.plan p
  let emitters := if contexts.isEmpty then emitters else emitters.map fun e =>
    { e with inlineCalls := (contexts.lookup e.proc.decl.name).getD [] }
  let wordMaps := CountedMap.plan p
  let emitters := if wordMaps.isEmpty then emitters else emitters.map fun e =>
    let selection := wordMaps.find? (·.name == e.proc.decl.name)
    { e with
      countedWordMap := selection.isSome
      guardWordMapCapture := selection.any (·.guardCapture)
      narrowWordExtrema := wordMaps.any (·.orderedHelper == some e.proc.decl.name) }
  let signatures := workerPrototypes p emitters inlineRoot
  let declarations := signatures.flatMap fun (e, prototype) =>
    [prototype ++ ";"] ++ (if e.stores.isSome then [e.prototype "_full" ++ ";"] else []) ++
      (if e.finiteRow.isSome then ["#if " ++ finiteFmaTarget ++ "\n" ++ e.prototype "_finite" ++ ";\n#endif"] else [])
  let read := LinearByteFold.reader p tableWords
  let definitions ← signatures.mapM fun (e, prototype) => do
    let sites ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
    let (body,products) ← e.emit p read prepared prototype sites
    if sites.isEmpty then return (body,products)
    let helpers ← sites.mapM (e.joinTrampoline p)
    return (String.intercalate "\n\n" (helpers ++ [body]),products)
  let helpers := (emitters.find? (fun e => !e.boundedCopies.isEmpty)).toList.map fun e => boundedCopyHelper e.copySymbol
  let headers := if emitters.any (·.finiteRow.isSome) then
    ["#if " ++ finiteFmaTarget ++ "\n#include \"finite_fma.h\"\n#endif"] else []
  let headers := headers ++ ((definitions.findSome? (·.2)).map FoldSymbols.header).toList
  let headers := headers ++ wordBlockHeaders (emitters.filterMap (·.wordBlock))
  return String.intercalate "\n" (headers ++ declarations ++ helpers) :: definitions.map (·.1)

end Native
end Vive.Values
