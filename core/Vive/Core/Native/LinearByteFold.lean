import Vive.Core.Optimize.LinearByteFold
import Vive.Core.Native.Instructions

open Vive.C (Statement)

namespace Vive.Core.Native

def Emitter.linearByteFold (e : Emitter) (loop : LinearByteFold.Plan) : Statement := Id.run do
  let width := LinearByteFold.width
  let stride := toString width
  let view := e.place loop.view
  let state := e.place loop.state
  let index := e.place loop.index
  let fits := if loop.maxStop == 0xffffffffffffffff then "" else s!"stop <= UINT64_C({loop.maxStop}) && "
  let terms := (List.range width).map fun i =>
    let byte := if i < 4 then "((q >> " ++ toString (8*i) ++ ") & 255)" else "p[" ++ toString i ++ "]"
    "table[" ++ toString (256*(width-1-i)) ++ " + " ++ byte ++ "]"
  let scalarReplay := loop.exit matches .replay
  let enough := if scalarReplay then " && stop - at > " ++ stride else ""
  let another := if scalarReplay then ">" else ">="
  let tail : Statement := match loop.exit with
    | .complete exit => Statement.join "\n" [
        "  while (at < stop) {", "    acc = (acc >> 8) ^ table[((uint8_t)acc) ^ " ++ view ++ ".data[at++]];",
        "  }", index ++ " = at; " ++ state ++ " = acc;", Vive.C.go exit]
    | .replay => Statement.text (index ++ " = at; " ++ state ++ " = acc;")
  return Statement.join "\n" [
    "{", "uint64_t at = " ++ index ++ "; const uint64_t stop = " ++ e.arg loop.bound ++ ";",
    "if (at < stop && " ++ fits ++ "stop <= " ++ view ++ ".len" ++ enough ++ " && " ++ state ++ " <= UINT32_MAX) {",
    Instructions.tableDeclaration loop.kernel .u32,
    "uint32_t acc = (uint32_t)" ++ state ++ ";",
    "while (stop - at " ++ another ++ " " ++ stride ++ ") {",
    "  const uint8_t *p = " ++ view ++ ".data + (size_t)at;",
    "  const uint32_t q = acc ^ ((uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24);",
    "  acc = " ++ String.intercalate " ^ " terms ++ ";", "  at += " ++ stride ++ ";",
    "}", tail, "}", "}"]

end Vive.Core.Native
