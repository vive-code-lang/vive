import Vive.Values.Optimize.LinearByteFold
import Vive.Values.Native.Instructions

namespace Vive.Values.Native

/-- Leave at least one ordinary iteration. It writes the final octet and table
    temporary exactly as the source does, including any following refusal. -/
def Emitter.linearByteFold (e : Emitter) (loop : LinearByteFold.Plan) : Statement := Id.run do
  let width := LinearByteFold.width
  let stride := toString width
  let view := e.place loop.view
  let state := e.place loop.state
  let index := e.place loop.index
  let terms := (List.range width).map fun i =>
    let byte := if i < 4 then "((q >> " ++ toString (8*i) ++ ") & 255)" else "p[" ++ toString i ++ "]"
    "table[" ++ toString (256*(width-1-i)) ++ " + " ++ byte ++ "]"
  return Statement.text (String.intercalate "\n" [
    "{", "uint64_t at = " ++ index ++ "; const uint64_t stop = " ++ e.arg loop.bound ++ ";",
    "if (at < stop && stop <= " ++ view ++ ".len && stop - at > " ++ stride ++ " && " ++ state ++ " <= UINT32_MAX) {",
    Instructions.tableDeclaration loop.words .u32,
    "uint32_t acc = (uint32_t)" ++ state ++ ";",
    "do {", "  const uint8_t *p = " ++ view ++ ".data + (size_t)at;",
    "  const uint32_t q = acc ^ ((uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24);",
    "  acc = " ++ String.intercalate " ^ " terms ++ ";", "  at += " ++ stride ++ ";",
    "} while (stop - at > " ++ stride ++ ");",
    index ++ " = at; " ++ state ++ " = acc;", "}", "}"])

end Vive.Values.Native
