import Vive.Values.CLayout
import Vive.Values.Native.Workers
import Vive.Values.Native.Instructions
import Vive.Values.Native.LinearByteFold
import Vive.Values.Native.CSignatures
import Vive.Values.Native.Target
import Vive.Values.Native.Statement
import Vive.Values.Native.ForeignWorker
import Vive.Values.PackedLane
import Vive.Values.BytePrefix
import Vive.Values.Check.CallAccess
import Vive.Values.WindowBounds
import Vive.Values.RangeBounds
import Vive.Values.WordInputs.Select
import Vive.Values.RemainingPlan
import Vive.Values.FixedBytePlan
import Vive.Values.StoredWordPlan
import Vive.Values.Optimize.CountedAccess
import Vive.Values.SignedProductPlan
import Vive.Values.StripLoop
import Vive.Values.WordNarrow
import Vive.Values.Optimize.ShiftRuns
import Vive.Values.Optimize.ByteMoveRuns
import Vive.Values.Optimize.RepeatedStores
import Vive.Values.Optimize.IndexedFill
import Vive.Values.Optimize.BytePredicateRun
import Vive.Values.SlotUse
import Vive.Values.Optimize.CounterCycles
import Vive.Values.Optimize.LoadRunPlan
import Vive.Values.CallBounds.Plan
import Vive.Values.CursorBounds
import Vive.Values.Optimize.Compaction.Close
import Vive.Values.Optimize.Compaction.Vacancy

/-! Assemble instruction statements, optimized loops and tables into C worker functions. -/
namespace Vive.Values
namespace Native

open HostABI (cParameters)
open Instructions
open Target (clangX86Speed gccX86Speed)

abbrev TableWords := String → TableSpec → Result (Array UInt64)

private def Sha256Plan.header (plan : Sha256Plan) : String :=
  String.intercalate "\n" ["#if " ++ clangX86Speed, "#define VV_SHA256_TRY " ++ plan.attempt,
    "#define VV_SHA256_BLOCK " ++ plan.block, "#include \"vive_sha256_block.h\"",
    "#undef VV_SHA256_BLOCK", "#undef VV_SHA256_TRY", "#endif"]

private def Sha256Plan.entry (plan : Sha256Plan) (view : String) : Statement :=
  let words := String.intercalate "," (plan.constants.toList.map (toString ·.toNat))
  .whenTarget clangX86Speed <| Statement.text <| "  if (" ++ view ++ ".len >= 104) {\n" ++
    "    static const uint32_t constants[64] = {" ++ words ++ "};\n" ++
    "    if (" ++ plan.attempt ++ "(" ++ view ++ ".data, constants)) return true;\n  }"

private def Emitter.prototype (e : Emitter) (suffix : String := "") (outlined : Bool := false)
    (inlineRoot : Bool := false) (outlineTargets : List String := []) : String :=
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    if e.valueInputs.contains i then
      (if s.ty.isByteView then "const " else "") ++ e.layout.ctype s.ty ++ " a" ++ toString i else
    (if s.ty.isBorrowed && s.live then "const " else "") ++ e.layout.ctype s.ty ++
      (if s.ty.isByteView then " *a" else " *restrict a") ++ toString i
  let qualifier := if outlined then "static __attribute__((noinline)) "
    else if !e.strips.isEmpty then "static\n#if " ++ gccX86Speed ++ "\n__attribute__((noinline,optimize(\"tree-loop-vectorize\",\"vect-cost-model=very-cheap\")))\n#else\ninline\n#endif\n"
    else if inlineRoot then "static inline\n#if (defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n__attribute__((always_inline))\n#endif\n"
    else if !outlineTargets.isEmpty then "static\n#if " ++ String.intercalate " || " outlineTargets ++
      "\n__attribute__((noinline))\n#else\ninline\n#endif\n"
    else "static inline "
  qualifier ++ (if e.faulty.contains e.proc.decl.name then "int " else "bool ") ++ procName e.layout.namePrefix e.names e.proc.decl.name ++ suffix ++ "(" ++
    cParameters params ++ ")"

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
  "static __attribute__((noinline)) size_t " ++ name ++ "(const uint8_t *src, size_t size, uint64_t i, uint64_t read_stop,",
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
  Statement.whenTarget Target.boundedCopySpeed fast ++ "\n" ++
    Statement.mark (label site.head ++ "_copy_scalar") ++ " " ++ scalar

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

/-- Leave the final pair to the checked CFG so the private scalar temporaries,
    both cursors and the result assignment reach their real continuation. -/
private def Emitter.swapPairPrefix (e : Emitter) (b : IdentityMap.Body) (scalar : Statement) : Statement :=
  let src := e.place b.source
  let dst := e.place b.dest
  let read := e.place b.read
  let written := e.place b.written
  let length := e.place b.length
  let tests := [s!"{read} == 0", s!"{written} == 0", s!"{length} > 2", s!"{length} % 2 == 0",
    s!"{length} == {src}.len", s!"{length} <= {dst}.len"] ++ e.overlapGuard b.source b.dest length length
  let steps := [s!"const size_t stop = (size_t){length} - 2;",
    s!"const uint8_t *restrict from = {src}.data;", s!"uint8_t *restrict to = {dst}.data;",
    "for (size_t pos = 0; pos < stop; pos += 2) {",
    "  uint16_t word;", "  (memcpy)(&word, from + pos, sizeof word);",
    "  word = (uint16_t)((word << 8) | (word >> 8));",
    "  (memcpy)(to + pos, &word, sizeof word);", "}",
    s!"{read} = stop;", s!"{written} = stop;"]
  Statement.text ("if (" ++ String.intercalate " && " tests ++ ") {\n" ++
    String.intercalate "\n" steps ++ "\n} ") ++ scalar

/-- The selector is constant across the map, but can change between calls. The
    original final element restores all private temporaries before the continuation. -/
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
  let test := e.arg (.reg loop.index) ++ " < " ++ e.arg (.lit loop.limit)
  -- A body can reset its counter. C11 permits some loops with nonconstant
  -- controlling expressions to be assumed terminating.
  .target Target.clangX86Speed ("#pragma clang loop unroll_count(8)\nfor (;;) {\nif (!(" ++ test ++ ")) break;") scalar

private def loopBack (loop : StructuredLoop.Loop p) (scalar : Statement) : Statement :=
  .target Target.clangX86Speed ("continue;\n}\n" ++ go loop.finish) scalar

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
  return "if (" ++ String.intercalate " && " (active :: checks) ++ ") " ++
    Statement.jump (countedLabel loop.head loop.head) ++ "\n" ++ Statement.mark (countedScalar loop.head) ++ " " ++ scalar

private def Emitter.countedBody (e : Emitter) (p : Checked) (plans : List (List Nat))
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool)
    (loop : CountedAccess.Loop e.proc e.storedWords) : Result Statement := do
  let fast := countedLabel loop.head
  let test := "if (" ++ e.place loop.control ++ " < " ++ e.arg loop.bound ++ ") " ++
    Statement.jump (fast (loop.head+1)) ++ " " ++ go loop.finish
  let steps ← loop.body.mapM fun pc => do
    let stmt ← match e.proc.code[pc]! with
      | .jump dst => pure (Statement.jump (fast dst))
      | .step op yes no => do
        let step ← emitOp p e plans pc op yes no window ranges hot (loop.fields.any (·.pc == pc))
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

private def Emitter.emitBody (e : Emitter) (p : Checked) (tableWords : TableWords) (code : List (Instr × Nat))
    (folds : List LinearByteFold.Plan)
    (plans : List (List Nat)) (window : Option (Window.Plan e.proc))
    (ranges : Range.Plan e.proc) (hot : Bool) (declaration : String) (entry : List String := [])
    (finiteWorker : Bool := false) : Result String := do
  let entry := entry.map Statement.text
  let entry := (e.sha256.map (·.entry (e.place 0))).toList ++ entry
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
  let byteRuns := code.filterMap fun (ins,pc) => match ins with
    | .step (.cmp .lt (.reg _) _) .. | .step (.cmp .eq (.reg _) _) .. => BytePredicateRun.find? e.proc pc
    | _ => none
  let cycles := CounterCycles.analyze e.proc
  let counted := (CountedAccess.select e.proc e.storedWords).filter fun loop =>
    loop.fields.any fun field =>
      !e.byteFits field.pc field.view field.index field.layout.bytes &&
      !(field.layout == .u8 && ranges.admits hot field.pc field.view field.index)
  let joined ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
  let structured := e.structuredLoops.filter fun loop =>
    !counted.any (·.head == loop.head) && !e.strips.any (·.header == loop.head)
  let mut body := #[]
  let mut next := 0
  for (ins,i) in code do
    if joined.any (fun s => s.inside i) then continue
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
        if map.action == .swapPair then return e.swapPairPrefix b stmt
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
    let text := (counted.find? (fun l => l.finish-1 == i)).elim text fun l =>
      .target countedSpeed (text.retarget (label l.head) (countedScalar l.head)) text
    let text := (counted.find? (·.head == i)).elim text fun l =>
      .target countedSpeed (e.countedGate l text) text
    let text := if finiteWorker then (e.finiteRow.elim text fun row =>
      if row.head == i then e.finiteLoop row text
      else if row.back == i then text.retarget (label row.head) (label row.head ++ "_scalar")
      else text) else text
    body := body.push (Statement.mark (label i) ++ " " ++ text)
  let exits ← plans.zipIdx.mapM fun (plan,i) => do
    let drops ← plan.mapM fun slot => do return e.layout.drop (← e.typeAt slot) (e.place slot)
    return Statement.mark ("F" ++ toString i) ++ " " ++ String.intercalate " " (drops ++ ["return -1;"])
  let locals := e.proc.decl.locals.zipIdx.filterMap fun (s,j) => do
    let i := e.argumentCount + j
    if let some literal := s.byteLiteral then some (e.byteLiteralDecl i literal)
    else if e.discardedDivResults.contains i || e.recordFields.any (fun p => (p.field? i).isSome) then none else
      let ordinary := "  " ++ e.layout.ctype s.ty ++ " " ++ e.place i ++ ";"
      if e.lowWords.contains i then some ("#if " ++ gccX86Speed ++ "\n  uint32_t " ++ e.place i ++ ";\n#else\n" ++ ordinary ++ "\n#endif")
      else some ordinary
  let prelude := ((← e.tabulation tableWords) ++ locals).map Statement.text
  let countedBodies ← counted.mapM (e.countedBody p plans window ranges hot)
  let lines := prelude ++ entry ++ ["  " ++ go 0] ++ body.toList ++ countedBodies ++ exits
  return declaration ++ " {\n" ++ Statement.renderLines lines ++ "\n}"

private def Emitter.emitWorker (e : Emitter) (p : Checked) (read : LinearByteFold.ReadTable)
    (prototype : String) (code : List (Instr × Nat)) (folds : List LinearByteFold.Plan) : Result String := do
  let plans ← e.cleanups code
  let window := Window.select e.proc
  let plan := e.ranges
  let ordinary := {e with stores := none}
  if plan.guarded.isEmpty then
    let base ← ordinary.emitBody p read code folds plans window plan false prototype
    if e.finiteRow.isNone then return base
    let finite ← ordinary.emitBody p read code folds plans window plan false (e.prototype "_finite") [] true
    return base ++ "\n\n#if " ++ finiteFmaTarget ++ "\n" ++ finite ++ "\n#endif"
  let fast ← ordinary.emitBody p read code folds plans window plan true (e.prototype "_range")
  let guards := plan.guards
  let gate := String.intercalate " && " <| guards.map fun (owner,n) =>
    e.place n ++ " <= " ++ e.place owner ++ ".len"
  let call := fun (suffix : String) (values : List Nat) =>
    let args := (List.range e.argumentCount).map fun i =>
      (if values.contains i && !ordinary.valueInputs.contains i then "*a" else "a") ++ toString i
    procName e.layout.namePrefix e.names e.proc.decl.name ++ suffix ++ "(" ++ String.intercalate ", " args ++ ")"
  let dispatch := "  if (" ++ gate ++ ") return " ++ call "_range" [] ++ ";"
  if !Range.outlinesFallback guards then
    let body ← ordinary.emitBody p read code folds plans window plan false prototype [dispatch]
    return String.intercalate "\n\n" [fast,body]
  let localWords := WordInputs.select e.proc
  let fallback := {ordinary with valueInputs := ordinary.valueInputs ++ localWords}
  let checked ← fallback.emitBody p read code folds plans window plan false (fallback.prototype "_checked" true)
  let wrapper := prototype ++ " {\n" ++ dispatch ++ "\n  return " ++ call "_checked" localWords ++ ";\n}"
  let mut bodies := [fast,checked,wrapper]
  if e.stores.isSome then
    bodies := bodies ++ [← e.emitBody p read code folds plans window plan true (e.prototype "_full")]
  return String.intercalate "\n\n" bodies

private def Emitter.emit (e : Emitter) (p : Checked) (read : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) (prototype : String) : Result (String × Option FoldSymbols) := do
  if let some symbol := e.proc.decl.foreignSymbol then
    return (e.foreignBody (procName e.layout.namePrefix e.names e.proc.decl.name) symbol,none)
  let e := {e with discardedDivResults := SlotUse.discardedDivResults e.proc}
  let code ← e.proc.reachable
  let folds := LinearByteFold.plans p read prepared e.proc code
  let symbols := if folds.any (·.kernel.usesProducts) then some e.foldSymbols.get else none
  return (← e.emitWorker p read prototype code folds, symbols)

/-- Keep the capacity test inline when a worker can succeed without reserving. -/
private def Emitter.relocatesStorage (e : Emitter) : Bool := Id.run do
  let some (.step (.reserve store _) _ _) := (e.proc.code[0]? : Option Instr) | return false
  let some arg := e.proc.decl.args[store]? | return false
  return arg.live && (arg.ty matches .buf _ | .slots _) && e.proc.code.any fun
    | .step (.copyWithin dst ..) .. | .step (.smoveWithin dst ..) .. => dst == store
    | .step (.smove src _ dst _) .. => src == store && dst == store
    | _ => false

def renderWorkers (p : Checked) (layout : Layout) (names faulty : List String)
    (fpEnvironment : Bool) (workers : List CallBounds.Worker) (inputsByName : InputPlan)
    (inlineRoot : Option String) (admittedByteLoans : Bool) (tableWords : TableWords)
    (prepared : LinearByteFold.PreparedKernels := fun _ => none) : Result (List String) := do
  let emitters := Emitter.plan p layout names faulty fpEnvironment admittedByteLoans workers inputsByName
  -- A large block handler runs only after the destination fills. Keeping it
  -- separate avoids carrying its register pressure into a GCC x86 copy loop.
  let boundaries : List String := emitters.flatMap fun (e : Emitter) => e.boundedCopies.filterMap fun site =>
    match (e.proc.code[site.loop.writeExit]? : Option Instr) with
    | some (.step (.call name _ _ _) _ _) => some name
    | _ => none
  -- The specialization contains only this root and its dependencies. A call back
  -- to the root could recurse, which GCC cannot promise to inline.
  let selected := inlineRoot.filter fun root => !p.procs.any fun proc => proc.code.any fun
    | .step (.call name ..) .. => name == root
    | _ => false
  let signatures := emitters.map fun e =>
    let copyBoundary := boundaries.contains e.proc.decl.name && BoundedCopy.outlineBoundary e.proc
    let targets := (if e.relocatesStorage then [clangX86Speed] else []) ++
      (if copyBoundary then [gccX86Speed] else [])
    (e, e.prototype (inlineRoot := selected == some e.proc.decl.name && e.proc.decl.foreignSymbol.isNone)
      (outlineTargets := targets))
  let declarations := signatures.flatMap fun (e, prototype) =>
    [prototype ++ ";"] ++ (if e.stores.isSome then [e.prototype "_full" ++ ";"] else []) ++
      (if e.finiteRow.isSome then ["#if " ++ finiteFmaTarget ++ "\n" ++ e.prototype "_finite" ++ ";\n#endif"] else [])
  let read := LinearByteFold.reader p tableWords
  let definitions ← signatures.mapM fun (e, prototype) => do
    let sites ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
    let (body,products) ← e.emit p read prepared prototype
    if sites.isEmpty then return (body,products)
    let helpers ← sites.mapM e.joinTrampoline
    return (String.intercalate "\n\n" (helpers ++ [body]),products)
  let helpers := (emitters.find? (fun e => !e.boundedCopies.isEmpty)).toList.map fun e => boundedCopyHelper e.copySymbol
  let headers := if emitters.any (·.finiteRow.isSome) then
    ["#if " ++ finiteFmaTarget ++ "\n#include \"finite_fma.h\"\n#endif"] else []
  let headers := headers ++ ((definitions.findSome? (·.2)).map FoldSymbols.header).toList
  let headers := headers ++ ((emitters.findSome? (·.sha256)).map Sha256Plan.header).toList
  return String.intercalate "\n" (headers ++ declarations ++ helpers) :: definitions.map (·.1)

end Native
end Vive.Values
