-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive

namespace Vive.Surface.Package
open Lean

/-- One public spelling and the checked definition it selects, including reexports. -/
structure ExportedName where
  source : Interface
  localName : String
  symbol : String

def ExportedName.name (e : ExportedName) : String :=
  if e.source.name.isEmpty then e.localName else e.source.name ++ "." ++ e.localName

def exportedNames (identity : String) (modules : List Interface)
    (select : Interface → Std.HashMap String String := Interface.core) : List ExportedName :=
  (modules.filter (·.package == identity)).flatMap fun m =>
    (select m).toList.map fun (label,symbol) => ⟨m,label,symbol⟩

/-- Each symbol uses its shortest qualified public spelling. A sibling
    module in the current package needs only its module prefix. -/
def frameTypeNames (modules : List Interface) (package? : Option String := none) : Frame.TypeNames := Id.run do
  let mut names : Frame.TypeBindings := {}
  for m in modules do
    let qualifier := if package? == some m.package && !m.name.isEmpty then m.name else m.qualifiedName
    let pre := qualifier ++ "."
    for (name,symbol) in m.nominals do
      names := names.insert symbol (Source.preferredSpelling (pre ++ name) names[symbol]?)
  return {bindings := names}

/-- Decode one logical map entry with its package identity. -/
def signatureModule (pair : String × Json) : Result Interface := do
  let m ← Interface.fromApi pair.2
  unless pair.1 == m.origin do throw "package signature key disagrees with its canonical module origin"
  return m

def signatureModules (logical : Json) : Result (List Interface) := do
  (← jsonPairs logical).mapM signatureModule

end Vive.Surface.Package
