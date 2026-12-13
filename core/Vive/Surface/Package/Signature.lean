-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive
import Vive.Surface.Driver.SignatureJson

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

/-- Prefer the module’s own public aliases. Break ties by spelling so that
    importing the same type through two paths cannot make the display unstable. -/
def frameTypeNames (scope : Scope) (here? : Option Interface := none) : Frame.TypeNames := Id.run do
  let add := fun (types : Frame.TypeBindings) (qualifier : String) (m : Interface) =>
    m.nominals.fold (init := types) fun acc name symbol =>
      let label := qualifier ++ name
      acc.insert symbol ((acc[symbol]?).elim label (Driver.preferredSpelling label))
  let own := here?.elim {} (add {} "")
  let mut others : Frame.TypeBindings := {}
  for (_,m) in scope.modules do
    if here?.any (·.origin == m.origin) then continue
    let qualifier := if here?.any (·.package == m.package) && !m.name.isEmpty then m.name else m.qualifiedName
    others := add others (qualifier ++ ".") m
  return {bindings := others.insertMany own}

/-- Decode one logical map entry with its package identity. -/
def signatureModule (pair : String × Json) : Result Interface := do
  let m ← Interface.fromApi pair.2
  unless pair.1 == m.origin do throw "package signature key disagrees with its canonical module origin"
  return m

def signatureModules (logical : Json) : Result (List Interface) := do
  (← jsonPairs logical).mapM signatureModule

def signatureScope (identity : String) (modules : List Interface) : Scope :=
  modules.foldl (fun scope m => scope.add m (m.package == identity)) {}

end Vive.Surface.Package
