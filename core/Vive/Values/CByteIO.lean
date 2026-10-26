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

end Vive.Values.Native
