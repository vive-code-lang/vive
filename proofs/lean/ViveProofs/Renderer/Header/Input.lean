-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace ViveProofs.Renderer.Header

/-- Expand the local includes listed in `vive_core.h` in source order.
    Each names a guarded header whose prerequisites appear earlier.
    Leave target macros and conditionals intact for the profile readers. -/
def readRuntime (directory : System.FilePath) : IO String := do
  let root ← IO.FS.readFile (directory / "vive_core.h")
  let parts ← (root.splitOn "\n").mapM fun line => do
    let ["#include ", name, ""] := line.splitOn "\"" | return line
    IO.FS.readFile (directory / name)
  return String.intercalate "\n" parts

end ViveProofs.Renderer.Header
