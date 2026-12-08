-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.PackedWord
import Vive.Core.CByteIO
import Vive.C.Word

namespace Vive.Core.Native

open Loops.Lanes

private def rotate (word offset : String) (left : Bool) : String :=
  let (a,b) := if left then ("<<",">>") else (">>","<<")
  s!"(((uint64_t)({word}) {a} (({offset}) & 63)) | ((uint64_t)({word}) {b} ((0 - ({offset})) & 63)))"

/-- Starting at a nonzero cursor rotates each complete word. A short piece
    can also straddle bit 63, so it uses the same rotation before folding.
    Each transfer touches exactly its own bytes in the fitted prefix. -/
def packedWord (p : PackedWord) (address first count : String) (arg : Arg → String) : Array String := Id.run do
  let w := p.span.layout.bytes
  let mut lines := #[s!"const uint64_t word_bytes = ({count}) * {w};",
    s!"const uint64_t word_start = (uint64_t)({first}) * {8*w};"]
  let layouts : List ByteLayout := [.u64le,.u32le,.u16le,.u8]
  for layout in layouts do
    let size := layout.bytes
    if size < w then break
    let (head,byte,offset) := if size == 8 then
      ("for (uint64_t k = 0; k < word_bytes / 8; ++k)", "k * 8", "word_start")
    else
      (s!"if (word_bytes & {size})", s!"(word_bytes & ~UINT64_C({2*size-1}))",
        s!"word_start + 8 * (word_bytes & {8-2*size})")
    lines := lines.push (head ++ " {")
    let ptr := s!"({address}) + {byte}"
    match p.action with
    | .fold r =>
      let part := s!"part{r.slot}"
      let value := rotate "value" offset true
      let update := r.op.apply (fun op => C.binary op part value) part part
      lines := lines ++ (readElement layout ptr).toArray ++ #[s!"    {part} = {update};"]
    | .emit word =>
      lines := lines.push s!"    const uint64_t value = {rotate (arg word) offset false};"
      lines := lines ++ (writeElement layout ptr).toArray
    lines := lines.push "}"
  return lines

end Vive.Core.Native
