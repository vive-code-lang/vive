-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Core

/-- A package stores portable source identities. Only the native image needs
    the local directory of each source dependency. -/
structure DebugInfo where
  sourceDirs : List (String × String) := []
  stepping : Bool := false
  deriving Inhabited

/-- Decode a checked PC's location from the right so paths can contain colons. -/
def sourceLine? (location : String) : Option (String × Nat) := do
  let n :: path := (location.splitOn ":").reverse | none
  let line ← n.toNat?
  guard (line > 0 && !path.isEmpty)
  return (String.intercalate ":" path.reverse, line)

def DebugInfo.sourcePath (d : DebugInfo) (file : String) : String := Id.run do
  for (identity,dir) in d.sourceDirs do
    if file.startsWith (identity ++ "/") then return dir ++ file.drop identity.length
  return file

end Vive.Core
