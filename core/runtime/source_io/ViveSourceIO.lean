-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.LoadDynlib
import Lean.Util.Path

namespace Vive.Source

/-- Read an opened regular file, including at most the requested number of bytes.
    Zero requests the whole file. Opening a FIFO cannot wait for a writer. -/
@[extern "vive_read_regular_file"] opaque readRegularFile (path : @& System.FilePath) (bytes : USize := 0) : IO ByteArray

-- Compiled executables link this module. Direct `lean --run` invocations need
-- the same native symbol registered in Lean's interpreter.
initialize
  if (← IO.appPath).fileStem == some "lean" then
    let obj ← Lean.findOLean `ViveSourceIO
    let dir := (obj.parent.getD ".").parent.getD "."
    Lean.loadDynlib (dir / (if System.Platform.isOSX then "libViveSourceIO.dylib" else "libViveSourceIO.so"))

end Vive.Source
