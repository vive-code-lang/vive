import scanner.Rendering
import Vive.Pipeline

namespace Vive.Pipeline
open Vive.Scan

/-- C11 rendering of the same loop and field instructions as Loop.run.
    Metadata outputs must be valid, writable size_t values. Inputs can be null
    for an empty byte slice or an empty output slice. -/
def Loop.emit (loop : Loop) : String :=
  "#include <stddef.h>\n#include <stdint.h>\n\n" ++
  "uint32_t vive_index(const uint8_t *restrict src, size_t n,\n" ++
  "    size_t *restrict offsets, size_t capacity, size_t *restrict written, size_t *restrict offset) {\n" ++
  "  const uint8_t *cursor = src;\n" ++
  "  size_t remaining = n, count = 0, stop = n;\n  uint32_t status = 0;\n" ++
  "  while (remaining != 0) {\n" ++
  "    const size_t start = n - remaining;\n    const uint8_t b0 = *cursor++;\n    --remaining;\n" ++
  emitOps loop.fields "{ status = 1; stop = start; break; }" ++
  "    if (count == capacity) { status = 2; stop = start; break; }\n" ++
  "    offsets[count++] = start;\n  }\n" ++
  "  *written = count;\n  *offset = stop;\n  return status;\n}\n"

def translationUnit : String := (lower framedBytes).emit

end Vive.Pipeline

def main : IO Unit := IO.print Vive.Pipeline.translationUnit
