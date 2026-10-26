import Vive.Values.ByteMap

namespace Vive.Values.Native

private def cell (ptr : String) (layout : ByteLayout) (lane : Nat) : String :=
  if layout.bytes == 1 then ptr ++ "[i]"
  else ptr ++ "[i * " ++ toString layout.bytes ++ " + " ++ toString lane ++ "]"

/-- Fixed-size memcpy permits an unaligned native load or store. Targets with
    the opposite or an unspecified byte order use explicit byte assembly. -/
private def nativeOrder (layout : ByteLayout) (native portable : List String) : List String :=
  if layout.bytes == 1 then portable else
    let order := if layout.bigEndian then "__ORDER_BIG_ENDIAN__" else "__ORDER_LITTLE_ENDIAN__"
    ["#if defined(__BYTE_ORDER__) && defined(" ++ order ++ ") && __BYTE_ORDER__ == " ++ order] ++
      native ++ ["#else"] ++ portable ++ ["#endif"]

private def wordType (layout : ByteLayout) := "uint" ++ toString (layout.bytes * 8) ++ "_t"

private def readElement (layout : ByteLayout) : List String :=
  let lanes := (List.range layout.bytes).map fun lane =>
    let b := "(uint64_t)" ++ cell "input" layout lane
    let shift := layout.shiftAt lane
    if shift == 0 then b else "(" ++ b ++ " << " ++ toString shift ++ ")"
  nativeOrder layout ["    " ++ wordType layout ++ " in_element;",
    "    memcpy(&in_element, input + i * " ++ toString layout.bytes ++ ", sizeof in_element);",
    "    uint64_t value = in_element;"]
    ["    uint64_t value = " ++ String.intercalate " | " lanes ++ ";"]

private def writeElement (layout : ByteLayout) : List String :=
  let lanes := (List.range layout.bytes).map fun lane =>
    let shift := layout.shiftAt lane
    let byte := if shift == 0 then "value" else "(value >> " ++ toString shift ++ ")"
    "    " ++ cell "output" layout lane ++ " = (uint8_t)" ++ byte ++ ";"
  nativeOrder layout ["    " ++ wordType layout ++ " out_element = (" ++ wordType layout ++ ")value;",
    "    memcpy(output + i * " ++ toString layout.bytes ++ ", &out_element, sizeof out_element);"] lanes

/-- The two caller-owned ranges are disjoint. Every access is within an
    already validated complete element; byte assembly also permits unaligned
    buffers and specifies the same order on little- and big-endian hosts. -/
def byteMapBody (spec : MapSpec) (target : String) (mayFault : Bool) : String :=
  let a := toString spec.input.bytes
  let b := toString spec.output.bytes
  let misaligned := if spec.input.bytes == 1 then "" else "a0->len % " ++ a ++ " || "
  let call := if mayFault then
    ["    int status = " ++ target ++ "(&value);", "    if (status != 1) return status;"]
  else ["    if (!" ++ target ++ "(&value)) return false;"]
  let fits := if spec.output.bytes == 8 then [] else
    ["    if (value > UINT" ++ toString (spec.output.bytes * 8) ++ "_MAX) return false;"]
  String.intercalate "\n" <|
    ["  const size_t count = a0->len / " ++ a ++ ";",
     "  if (" ++ misaligned ++ "count > a1->len / " ++ b ++ ") return false;",
     "  const uint8_t *restrict input = a0->data;",
     "  uint8_t *restrict output = a1->data;",
     "  for (size_t i = 0; i < count; ++i) {"] ++
    readElement spec.input ++ call ++ fits ++ writeElement spec.output ++
    ["  }", "  *a2 = count * " ++ b ++ ";", "  return true;"]

end Vive.Values.Native
