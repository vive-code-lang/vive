-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Scan

namespace Vive.Scan

def emitOps : List Op → String → String
  | [], _ => ""
  | .bindByte dst :: rest, onShort =>
    s!"    if (remaining == 0) {onShort}\n" ++
    s!"    const uint8_t b{dst} = *cursor++;\n" ++
    "    --remaining;\n" ++ emitOps rest onShort
  | .skip src :: rest, onShort =>
    s!"    if (b{src} > remaining) {onShort}\n" ++
    s!"    cursor += b{src};\n    remaining -= b{src};\n" ++ emitOps rest onShort

/-- The target uses an immutable C byte array of the supplied length. The pointer
    may be null on empty input. The caller supplies a live array and a length at
    most SIZE_MAX / 2. C rendering and the native compiler are the trust boundary. -/
def emit (name : String) (body : Fields 1) : String :=
  "#include <stddef.h>\n#include <stdint.h>\n\n" ++
  "size_t " ++ name ++ "(const uint8_t *data, size_t length) {\n" ++
  "  const uint8_t *cursor = data;\n" ++
  "  size_t remaining = length, count = 0;\n" ++
  "  while (remaining != 0) {\n" ++
  "    const size_t start = length - remaining;\n" ++
  "    const uint8_t b0 = *cursor++;\n" ++
  "    --remaining;\n" ++
  emitOps (frameOps body) "return ~start;" ++
  "    ++count;\n  }\n  return count;\n}\n"

def translationUnit : String := emit "vive_scan" framedBytes

end Vive.Scan
