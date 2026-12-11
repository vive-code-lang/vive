-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.CByteIO
import Vive.Core.Native.Target
import Vive.Core.StripLoop
import Vive.Core.Optimize.ByteMoveRuns
import Vive.Core.Optimize.ExchangeRuns
import Vive.Core.Optimize.RepeatedStores
import Vive.Core.Optimize.LoadRunPlan

/-! Memory loop emission consumes admitted bounds, layouts and alias facts. -/
namespace Vive.Core.Native
open Vive.C (Statement label go)

def Emitter.fastLoads (e : Emitter) {failure : Nat} (group : LoadRuns.Group e.proc source failure pc)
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
def Emitter.repeatedStore (e : Emitter) (loop : RepeatedStores.Loop p head) (scalar : Statement) : Statement :=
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
      [fillBytes (view ++ ".data + start") "value" "count"]
    else if packed then
      ["uint8_t pattern[3];"] ++ writeElement loop.layout "pattern" ++
        [header, "    (memcpy)(" ++ address ++ ", pattern, sizeof pattern);", "}"]
    else scalarStores
  let fast := Statement.join "\n" <| (["{",
    "const uint64_t start = " ++ index ++ ", count = " ++ count ++ ", value = " ++ e.arg loop.value ++ ";",
    "if (" ++ String.intercalate " && " (bounds ++ fits) ++ ") {"] ++ stores).map Statement.text ++
    ([index ++ " = start + " ++ width ++ "*count;", count ++ " = 0;", go loop.finish, "}", "}"] : List Statement)
  fast ++ "\n" ++ scalar

/-- Emit one private helper per specialized unit. The caller has at least
    eight input bytes before its limit. -/
def boundedCopyHelper (name : String) := String.intercalate "\n" [
  "#if " ++ Target.speed,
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
def Emitter.boundedCopy (e : Emitter) (site : BoundedCopy.Site e.proc) (scalar : Statement) : Statement :=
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
  Statement.whenTarget Target.speed fast ++ "\n" ++
    Statement.mark (label site.head ++ "_copy_scalar") ++ " " ++ scalar

private def Emitter.stripStatement (e : Emitter) (index : String) : StripLoop.Statement → String
  | .set d a => e.place d ++ " = " ++ e.arg a ++ ";"
  | .bin f d a b => e.place d ++ " = " ++ C.binary f (e.arg a) (e.arg b) e.layout.namePrefix ++ ";"
  | .read d v layout => String.intercalate "\n" (["{"] ++
      readElement layout (e.place v ++ ".data + " ++ index) ++ [e.place d ++ " = value;", "}"])

def Emitter.strip (e : Emitter) (loop : StripLoop.Loop e.proc) (fallback : Statement) : Statement :=
  let index := e.place loop.counter
  let stride := e.arg (.lit loop.stride)
  let guards := ["first <= last", "last <= UINT64_MAX - " ++ stride] ++ loop.views.map fun v =>
    let len := e.place v ++ ".len"
    len ++ " >= " ++ stride ++ " && last <= " ++ len ++ " - " ++ stride
  let operations := String.intercalate "\n" (loop.body.map (e.stripStatement index))
  let fast := Statement.join "\n" ["{",
    "const uint64_t first = " ++ index ++ ", last = " ++ e.place loop.limit ++ ";",
    "if (" ++ String.intercalate " && " guards ++ ") {",
    "const uint64_t trips = (last - first) / " ++ stride ++ " + 1;",
    "for (uint64_t j = 0; j < trips; ++j) {", index ++ " = first + j * " ++ stride ++ ";",
    operations, "}", index ++ " = first + trips * " ++ stride ++ ";",
    go loop.finish, "}", "}", .mark (label loop.header ++ "_scalar")]
  fast ++ "\n" ++ fallback

/-- A certified sequential scan can use a snapshot move only in the matching
    direction and only when every source and destination access will succeed.
    Other cases execute the original CFG, including its partial refusal state. -/
def Emitter.byteMove (e : Emitter) (scan : ByteMoveRuns.Loop p head) (scalar : Statement) : Statement := Id.run do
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

/-- Rotate the carrier through a complete interval. Its last resident goes
    back into the carrier while the overlapping move advances the prefix. -/
def Emitter.exchangeRun (e : Emitter) (run : ExchangeRuns.Loop p head) : Statement := Id.run do
  let storage := e.place run.store
  let some (len,ty) := (match (e.slots[run.store]!).ty with
    | .buf t => some (storage ++ ".len",t)
    | .array n t => some (toString n,t)
    | _ => none) | return ""
  let pos := e.place run.cursor
  let limit := e.arg run.limit
  let item := e.place run.item
  let tyName := e.layout.ctype ty
  let first := e.layout.typedCell ty storage pos
  let copy := e.layout.transfer ty
  let finish : Statement := s!"{pos} = {limit}; " ++ go run.finish
  let work : List Statement := [
    s!"{tyName} *p = &({first});",
    s!"const size_t n = {limit} - {pos} - 1;",
    s!"{tyName} carry;",
    "if (!n) {",
    copy "carry" "*p", copy "*p" item, copy item "carry", finish, "}",
    "const size_t width = sizeof(*p) < sizeof(size_t) ? sizeof(size_t) : sizeof(*p);",
    "const size_t cells = VV_SMALL_COPY_BYTES / width;",
    "if (n > cells) {",
    copy "carry" item, copy item "p[n]",
    "(memmove)(p+1, p, n * sizeof(*p));",
    copy "*p" "carry", finish, "}",
    copy "carry" "*p", copy "*p" item,
    "for (size_t j = 1; j <= cells; ++j) {",
    s!"{tyName} next;",
    copy "next" "p[j]", copy "p[j]" "carry",
    "if (j == n) {", copy item "next", "break; }",
    copy "carry" "next", "}",
    finish]
  return "if (" ++ pos ++ " >= " ++ limit ++ ") " ++ go run.finish ++
    " if (" ++ limit ++ " <= " ++ len ++ ") { " ++ Statement.join " " work ++ " }"

end Vive.Core.Native
