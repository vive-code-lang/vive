-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Checks
import Vive.Compiler.Entries
import Vive.Compiler.CommandSource
import Vive.JsonOutput

namespace Vive.Compiler.Coverage

def usage := "vive coverage FILE [PROCEDURE [--waits | --without PASS ...] | --typing | --entries] [--core-library PROVIDER] [--host-types METADATA]" ++
  "\n       vive coverage PROJECT [PROCEDURE [--waits] | --typing | --entries] [--feature NAME]..."

def isProject (path : System.FilePath) : IO Bool := do
  return (← path.isDir) || path.extension == some "toml" || path.extension == some "vpkg"

private def checkFile (path : System.FilePath) (check : CheckQuery) : IO UInt32 := do
  let files := (← CommandSource.capture path).files
  let p ← IO.ofExcept (Compiler.fromFiles files)
  let root := files.texts.head!.1
  let resolve := fun name => Entries.inFile p root name (Entries.published files root)
  IO.println (← IO.ofExcept (check.run p resolve)).compress
  return 0

/-- Plain file checks use the admitted graph directly. Other requests
    can need the project resolver or the full set of proof readers. -/
def launch (args : List String) : IO UInt32 := do
  if let path :: flags := args then
    if let some check := CheckQuery.parse? flags then
      try
        unless ← isProject path do return ← checkFile path check
      catch err => IO.eprintln (toString err); return 1
  let reader := (← IO.appDir) / "viveCoverage"
  unless ← reader.pathExists do
    IO.eprintln "Build the proof reader with './dev build viveCoverage' or use './dev coverage' from the repository root."
    return 1
  let child ← IO.Process.spawn {cmd := reader.toString, args := args.toArray}
  child.wait

end Vive.Compiler.Coverage
