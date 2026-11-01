import Vive.Values.Optimize.LinearByteFold
import Vive.Values.Native.Instructions

open Vive.C (Statement)

namespace Vive.Values.Native

def linearProductTarget := "defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && " ++
  "defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

def FoldSymbols.header (names : FoldSymbols) : String := String.intercalate "\n" [
  "#if " ++ linearProductTarget,
  "#define VV_FOLD_PRODUCTS " ++ names.products, "#define VV_FOLD_LANE " ++ names.lane,
  "#include \"linear_byte_fold.h\"", "#undef VV_FOLD_LANE", "#undef VV_FOLD_PRODUCTS", "#endif"]

private def Emitter.linearSlices (e : Emitter) (loop : LinearByteFold.Plan) (words : Array UInt64) : Statement := Id.run do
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
    Instructions.tableDeclaration words .u32,
    "uint32_t acc = (uint32_t)" ++ state ++ ";",
    "do {", "  const uint8_t *p = " ++ view ++ ".data + (size_t)at;",
    "  const uint32_t q = acc ^ ((uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24);",
    "  acc = " ++ String.intercalate " ^ " terms ++ ";", "  at += " ++ stride ++ ";",
    "} while (stop - at > " ++ stride ++ ");",
    index ++ " = at; " ++ state ++ " = acc;", "}", "}"])

/-- The full block may take the source exit when both scratch words are private
    to its recurrence. Otherwise leave a scalar iteration to write them. -/
def Emitter.linearByteFold (e : Emitter) (loop : LinearByteFold.Plan) : Statement :=
  match loop.kernel with
  | .slices words => e.linearSlices loop words
  | .products p =>
    let view := e.place loop.view
    let state := e.place loop.state
    let index := e.place loop.index
    let constants := [p.next.lo,p.next.hi,p.stripe.lo,p.stripe.hi,p.k4,p.k5,p.modulus,p.reciprocal]
    let values := String.intercalate ", " (constants.map fun n => "UINT64_C(" ++ toString n ++ ")")
    let reserve := if loop.finish.isSome then "" else " - 1"
    let minimum := if loop.finish.isSome then ">= 64" else "> 64"
    let body := Statement.text (String.intercalate "\n" [
      "{", "const uint64_t at = " ++ index ++ ", stop = " ++ e.arg loop.bound ++ ";",
      "if (at < stop && stop <= " ++ view ++ ".len && stop - at " ++ minimum ++ " && " ++ state ++
        " <= UINT32_MAX && __builtin_cpu_supports(\"pclmul\")) {",
      "  const size_t span = (size_t)(stop - at" ++ reserve ++ ") & ~(size_t)15;",
      "  " ++ state ++ " = " ++ e.foldSymbols.get.products ++ "((uint32_t)" ++ state ++ ", " ++ view ++
        ".data + (size_t)at, span, " ++ values ++ ");",
      "  " ++ index ++ " = at + span;"])
    let exit := loop.finish.elim (Statement.text "") fun pc => "\n  if (at + span == stop) " ++ Instructions.go pc
    .whenTarget linearProductTarget (body ++ exit ++ "\n}\n}")

end Vive.Values.Native
