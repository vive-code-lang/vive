import Vive.Core.Native.Operands
import Vive.Core.Native.Target

/-! Render the hardware entry and complete-block consumer for an accepted word circuit. -/
open Vive.C (Statement)

namespace Vive.Core.Native

open Instructions
open Target (clangX86Speed)
open Vive.Core.Native.WordBlocks (StreamPlan)

def streamTableDefinition (plan : StreamPlan) : String :=
  let words := String.intercalate "," (plan.constants.toList.map (toString ·.toNat))
  "#if " ++ clangX86Speed ++ "\nstatic const uint32_t " ++ plan.table ++ "[" ++ toString plan.constants.size ++ "] = {" ++ words ++ "};\n#endif"

def streamEntry (plan : StreamPlan) (view : String) : Statement :=
  .whenTarget clangX86Speed <| Statement.text <| "  if (" ++ view ++ ".len >= " ++ toString plan.stop ++ ") {\n" ++
    "    if (" ++ plan.symbols.attempt ++ "(" ++ view ++ ".data, " ++ plan.table ++ ", " ++ view ++
    ".data + " ++ toString plan.start ++ ", 1)) return true;\n  }"

/-- The input and the complete observable context are disjoint for this run.
    A partial input or leading partial block uses the ordinary copy loop. -/
def Emitter.blockStream (e : Emitter) (site : BoundedCopy.Site e.proc) (plan : StreamPlan) : Statement :=
  let loop := site.loop
  let src := e.place loop.src
  let dst := e.place loop.dst
  let i := e.place loop.read
  let j := e.place loop.written
  let width := plan.stop - plan.start
  .whenTarget clangX86Speed <| Statement.join "\n" [
    "{", s!"const uint64_t read_stop = {e.arg loop.readStop};",
    s!"const uint64_t end = read_stop < {src}.len ? read_stop : {src}.len;",
    s!"if ({j} == {plan.start} && {dst}.len >= {plan.stop} && {i} < end && end - {i} >= {width}) " ++ "{",
    s!"  const size_t blocks = (size_t)((end - {i}) / {width});",
    s!"  const uint8_t *input = {src}.data + {i};",
    s!"  if (!vv_byte_ranges_overlap({dst}.data, {plan.stop}, input, blocks * {width}) &&",
    s!"      {plan.symbols.attempt}({dst}.data, {plan.table}, input, blocks)) " ++ "{",
    s!"    {i} += blocks * {width};",
    s!"    {e.place loop.byte} = {src}.data[{i} - 1];",
    "    " ++ go site.head, "  }", "}", "}"]

end Vive.Core.Native
