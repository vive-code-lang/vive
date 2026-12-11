-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.CByteIO
import Vive.Core.Native.Target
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

end Vive.Core.Native
