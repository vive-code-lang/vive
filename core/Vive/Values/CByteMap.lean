import Vive.Values.ByteMap

namespace Vive.Values.Native

/-- Fixed-size memcpy permits an unaligned native load or store. Three-byte
    integers have no matching C type; assemble exactly their three bytes. -/
private def nativeOrder (layout : ByteLayout) (native portable : List String) : List String :=
  if layout.bytes == 1 || layout.bytes == 3 then portable else
    let order := if layout.bigEndian then "__ORDER_BIG_ENDIAN__" else "__ORDER_LITTLE_ENDIAN__"
    ["#if defined(__BYTE_ORDER__) && defined(" ++ order ++ ") && __BYTE_ORDER__ == " ++ order] ++
      native ++ ["#else"] ++ portable ++ ["#endif"]

private def wordType (layout : ByteLayout) := "uint" ++ toString (layout.bytes * 8) ++ "_t"

/-- Read a complete element at a previously checked byte address. Parenthesizing
    `memcpy` calls the C function directly; the macOS SDK macro adds a second
    size check that prevents Clang from vectorizing these preflighted loops. -/
def readElement (layout : ByteLayout) (address : String) : List String :=
  let lanes := (List.range layout.bytes).map fun lane =>
    let b := "(uint64_t)(" ++ address ++ ")[" ++ toString lane ++ "]"
    let shift := layout.shiftAt lane
    if shift == 0 then b else "(" ++ b ++ " << " ++ toString shift ++ ")"
  nativeOrder layout ["    " ++ wordType layout ++ " in_element;",
    "    (memcpy)(&in_element, " ++ address ++ ", sizeof in_element);",
    "    uint64_t value = in_element;"]
    ["    uint64_t value = " ++ String.intercalate " | " lanes ++ ";"]

def oversizedElement (layout : ByteLayout) : Option String :=
  if layout.bytes == 8 then none else some s!"value > UINT64_C({layout.maxValue})"

/-- Store a representable word at a previously checked complete byte address. -/
def writeElement (layout : ByteLayout) (address : String) : List String :=
  let lanes := (List.range layout.bytes).map fun lane =>
    let shift := layout.shiftAt lane
    let byte := if shift == 0 then "value" else "(value >> " ++ toString shift ++ ")"
    "    (" ++ address ++ ")[" ++ toString lane ++ "] = (uint8_t)" ++ byte ++ ";"
  nativeOrder layout ["    " ++ wordType layout ++ " out_element = (" ++ wordType layout ++ ")value;",
    "    (memcpy)(" ++ address ++ ", &out_element, sizeof out_element);"] lanes

/-- An in-place map uses one writable pointer. A map with a separate
    destination receives two disjoint ranges. Every access is inside a
    complete element, including when the buffer is unaligned. -/
def byteMapBody (spec : MapSpec) (target : String) (mayFault : Bool) : String :=
  let a := toString spec.input.bytes
  let b := toString spec.output.bytes
  let checks := (if spec.input.bytes == 1 then [] else ["a0->len % " ++ a]) ++
    (if spec.inPlace then [] else ["count > a1->len / " ++ b])
  let guard := if checks.isEmpty then [] else ["  if (" ++ String.intercalate " || " checks ++ ") return false;"]
  let (src, dst, pointers, viewCount) := if spec.inPlace then
    ("plane", "plane", ["  uint8_t *restrict plane = a0->data;"], 1)
  else ("input", "output", ["  const uint8_t *restrict input = a0->data;",
    "  uint8_t *restrict output = a1->data;"], 2)
  let capture := if spec.capturesWord then ["  const uint64_t context = *a" ++ toString viewCount ++ ";"] else []
  let reload := if spec.capturesWord then ["    uint64_t arg = context;"] else []
  let args := if spec.capturesWord then "(&value, &arg)" else "(&value)"
  let call := if mayFault then ["    int status = " ++ target ++ args ++ ";", "    if (status != 1) return status;"]
    else ["    if (!" ++ target ++ args ++ ") return false;"]
  let fits := (oversizedElement spec.output).toList.map fun test => "    if (" ++ test ++ ") return false;"
  let index := if spec.reverseInput then "(count - 1 - i)" else "i"
  String.intercalate "\n" <|
    ["  const size_t count = a0->len / " ++ a ++ ";"] ++ guard ++ pointers ++ capture ++
    ["  for (size_t i = 0; i < count; ++i) {"] ++ readElement spec.input (src ++ " + " ++ index ++ " * " ++ a) ++ reload ++
    call ++ fits ++ writeElement spec.output (dst ++ " + i * " ++ b) ++
    ["  }", "  *a" ++ toString (viewCount + (if spec.capturesWord then 1 else 0)) ++
      " = count * " ++ b ++ ";", "  return true;"]

end Vive.Values.Native
