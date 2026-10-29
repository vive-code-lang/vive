import Vive.Values.Native.Instructions

/-! Render the hardware entry and complete-block consumer for an accepted word circuit. -/
namespace Vive.Values.Native

open Instructions
open Target (clangX86Speed)

def Sha256Plan.header (plan : Sha256Plan) : String :=
  String.intercalate "\n" ["#if " ++ clangX86Speed, "#define VV_SHA256_TRY " ++ plan.attempt,
    "#define VV_SHA256_BLOCK " ++ plan.block, "#include \"vive_sha256_block.h\"",
    "#undef VV_SHA256_BLOCK", "#undef VV_SHA256_TRY", "#endif"]

def Sha256Plan.tableDefinition (plan : Sha256Plan) : String :=
  let words := String.intercalate "," (plan.constants.toList.map (toString ·.toNat))
  "#if " ++ clangX86Speed ++ "\nstatic const uint32_t " ++ plan.table ++ "[64] = {" ++ words ++ "};\n#endif"

def Sha256Plan.entry (plan : Sha256Plan) (view : String) : Statement :=
  .whenTarget clangX86Speed <| Statement.text <| "  if (" ++ view ++ ".len >= 104) {\n" ++
    "    if (" ++ plan.attempt ++ "(" ++ view ++ ".data, " ++ plan.table ++ ", " ++ view ++
    ".data + 40, 1)) return true;\n  }"

/-- The input and the complete observable context are disjoint for this run.
    A partial input or leading partial block uses the ordinary copy loop. -/
def Emitter.blockStream (e : Emitter) (site : BoundedCopy.Site e.proc) (plan : Sha256Plan) : Statement :=
  let loop := site.loop
  let src := e.place loop.src
  let dst := e.place loop.dst
  let i := e.place loop.read
  let j := e.place loop.written
  .whenTarget clangX86Speed <| Statement.join "\n" [
    "{", s!"const uint64_t read_stop = {e.arg loop.readStop};",
    s!"const uint64_t end = read_stop < {src}.len ? read_stop : {src}.len;",
    s!"if ({j} == 40 && {dst}.len >= 104 && {i} < end && end - {i} >= 64) " ++ "{",
    s!"  const size_t blocks = (size_t)((end - {i}) / 64);",
    s!"  const uint8_t *input = {src}.data + {i};",
    s!"  if (!vv_byte_ranges_overlap({dst}.data, 104, input, blocks * 64) &&",
    s!"      {plan.attempt}({dst}.data, {plan.table}, input, blocks)) " ++ "{",
    s!"    {i} += blocks * 64;",
    s!"    {e.place loop.byte} = {src}.data[{i} - 1];",
    "    " ++ go site.head, "  }", "}", "}"]

end Vive.Values.Native
