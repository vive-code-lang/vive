import Vive.Core.ByteLayout

namespace Vive.Core.Native

def orderMacro (layout : ByteLayout) :=
  if layout.bigEndian then "VV_BIG_WORD" else "VV_LITTLE_WORD"

/-- Convert between a native unsigned integer and its wire representation. -/
def orderedWord (layout : ByteLayout) (value : String) :=
  if layout.bytes == 1 then value else s!"{orderMacro layout}({layout.bytes * 8}, {value})"

/-- Use an unaligned copy for native integer widths and assemble other widths
    from exactly the bytes in the field. -/
private def nativeOrder (layout : ByteLayout) (native : (String → String) → List String)
    (portable : List String) : List String :=
  if ![2, 4, 8].contains layout.bytes then portable else
    ["#ifdef " ++ orderMacro layout] ++ native (orderedWord layout) ++ ["#else"] ++ portable ++ ["#endif"]

private def wordType (layout : ByteLayout) := "uint" ++ toString (layout.bytes * 8) ++ "_t"

/-- Assemble an element in its specified byte order. -/
def readValue (layout : ByteLayout) (address : String) : String :=
  let lanes := (List.range layout.bytes).map fun lane =>
    let b := "(uint64_t)(" ++ address ++ ")[" ++ toString lane ++ "]"
    let shift := layout.shiftAt lane
    if shift == 0 then b else "(" ++ b ++ " << " ++ toString shift ++ ")"
  String.intercalate " | " lanes

/-- Read a complete element at a previously checked byte address. Parenthesizing
    `memcpy` calls the C function directly; the macOS SDK macro adds a second
    size check that prevents Clang from vectorizing these preflighted loops. -/
def readElement (layout : ByteLayout) (address : String) : List String :=
  nativeOrder layout (fun convert => ["    " ++ wordType layout ++ " in_element;",
    "    (memcpy)(&in_element, " ++ address ++ ", sizeof in_element);",
    "    uint64_t value = " ++ convert "in_element" ++ ";"])
    ["    uint64_t value = " ++ readValue layout address ++ ";"]

def oversizedElement (layout : ByteLayout) : Option String :=
  if layout.bytes == 8 then none else some s!"value > UINT64_C({layout.maxValue})"

/-- Store a representable word at a previously checked complete byte address. -/
def writeElement (layout : ByteLayout) (address : String) : List String :=
  let lanes := (List.range layout.bytes).map fun lane =>
    let shift := layout.shiftAt lane
    let byte := if shift == 0 then "value" else "(value >> " ++ toString shift ++ ")"
    "    (" ++ address ++ ")[" ++ toString lane ++ "] = (uint8_t)" ++ byte ++ ";"
  nativeOrder layout (fun convert => ["    " ++ wordType layout ++ " out_element = " ++
    convert ("(" ++ wordType layout ++ ")value") ++ ";",
    "    (memcpy)(" ++ address ++ ", &out_element, sizeof out_element);"]) lanes

end Vive.Core.Native
