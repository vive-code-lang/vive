-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Native.PackedTranspose
import Vive.Core.Optimize.Loops.StreamFold

namespace Vive.Core.Native.StreamFold
open Loops.StreamFold (Plan Stream)

private def ptr (e : Emitter) (s : Stream) := e.place s.span.view ++ ".data + pos * sizeof(cell)"

private def packed (lanes : List String) :=
  "VV_LITERAL(pack){" ++ String.intercalate ", " lanes ++ "}"

private def group (e : Emitter) (op : IEEE.Binary) (ss : List Stream) (width chunk : Nat) : List String :=
  -- Duplicate a live lane to fill the pack. Its result and sticky flags
  -- agree with the original lane, including on exceptional inputs.
  let full := (ss ++ List.replicate (width-ss.length) ss.head!).zipIdx
  let keys := full.map (fun (s,_) => e.place s.state)
  let reg := fun (stage row : Nat) => s!"tile_{stage}_{row}"
  let read := fun (dest : Nat → String) (ty : String) => full.map fun (s,i) =>
    s!"{ty} {dest i}; (memcpy)(&{dest i}, {ptr e s}, sizeof({ty}));"
  let update := fun (v : String) => s!"acc = acc {op.symbol} (vec){v};"
  let tile := (List.range width).map (fun i => update (reg width.log2 (PackedTranspose.column width.log2 i)))
  let scalar := fun (i : Nat) => s!"t{i}"
  let tail := packed ((List.range width).map scalar)
  [s!"pack result{chunk};", "{", "size_t pos = initial;", "pack keys = " ++ packed keys ++ ";",
   "vec acc = VV_IEEE_HOLD(VV_IEEE_FLOAT_REGISTER, env, (vec)keys);",
   s!"for (; stop - pos >= {width}; pos += {width}) " ++ "{"] ++ read (reg 0) "pack" ++
  (PackedTranspose.zip width reg).toList ++ tile ++ ["}", "for (; pos < stop; ++pos) {"] ++
  read scalar "cell" ++ [update tail, "}", s!"result{chunk} = (pack)VV_IEEE_EVAL(acc);", "}"]

def render (e : Emitter) (p : Plan e.effects e.proc region) : Vive.C.Statement := Id.run do
  let bits := p.precision.width
  let real := if bits == 32 then "float" else "double"
  let width := 128/bits
  let index := e.place p.index
  let fits := (Std.HashSet.ofList (p.streams.map (·.span.view)).toList).toList.map
    fun v => s!"stop <= {e.place v}.len / sizeof(cell)"
  let checks := ["initial < stop",s!"stop - initial >= {width}"] ++ fits ++
    if e.admittedFP then [] else ["vv_ieee_admitted()"]
  let mut groups := #[]
  let mut masks := #[]
  let magnitude := if bits == 32 then "0x7fffffffu" else "0x7fffffffffffffffull"
  let infinity := if bits == 32 then "0x7f800000u" else "0x7ff0000000000000ull"
  for chunk in [:(p.streams.size+width-1)/width] do
    let i := chunk*width
    groups := groups ++ (group e p.op (p.streams.extract i (i+width)).toList width chunk).toArray
    masks := masks.push s!"(pack)((result{chunk} & {magnitude}) > {infinity})"
  -- All binary operators propagate NaNs. If the final state is a NaN,
  -- let the ordered loop resolve its sign and payload before any commit.
  let stores := p.streams.toList.zipIdx.map fun (s,i) =>
    s!"{e.place s.state} = result{i/width}[{i%width}];"
  -- GNU's per-operation environment markers prevent its scalar loop
  -- from combining the updates. Clang uses constrained operations.
  let code := String.intercalate "\n" ([
    "#if " ++ Target.speed ++ " && !defined(__clang__) && defined(VV_IEEE_FLOAT_REGISTER) && VV_HAS_BUILTIN(__builtin_shufflevector) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__",
    "{", s!"typedef uint{bits}_t cell;",
    "typedef cell pack __attribute__((vector_size(16)));",
    s!"typedef {real} vec __attribute__((vector_size(16)));",
    s!"const uint64_t initial = {index}, stop = {e.arg p.limit};",
    "if (" ++ String.intercalate " && " checks ++ ") {",
    "const uint64_t env = vv_ieee_group();"] ++ groups.toList ++
    ["pack exceptional = " ++ String.intercalate " | " masks.toList ++ ";",
     "pack clear = {0};",
     "if (!__builtin_memcmp(&exceptional, &clear, sizeof(pack))) {"] ++ stores ++
    [s!"{index} = stop; goto {Vive.C.label p.finish};", "}", "}", "}", "#endif"])
  return .text ("\n" ++ code)

end Vive.Core.Native.StreamFold
