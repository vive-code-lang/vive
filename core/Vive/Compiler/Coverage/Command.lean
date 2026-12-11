-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Compiler.Coverage

def usage := "vive coverage FILE [PROCEDURE [--waits | --without PASS ...] | --typing | --entries] [--core-library PROVIDER] [--host-types METADATA]" ++
  "\n       vive coverage PROJECT [PROCEDURE [--waits] | --typing | --entries] [--feature NAME]..."

/-- Keep the certificate readers out of ordinary compiler builds. -/
def launch (args : List String) : IO UInt32 := do
  let reader := (← IO.appDir) / "viveCoverage"
  unless ← reader.pathExists do
    IO.eprintln "Build the proof reader with './dev build viveCoverage' or use './dev coverage' from the repository root."
    return 1
  let child ← IO.Process.spawn {cmd := reader.toString, args := args.toArray}
  child.wait

end Vive.Compiler.Coverage
