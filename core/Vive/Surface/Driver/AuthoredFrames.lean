-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Surface.Driver.FrameSignature

namespace Vive.Surface.Driver
open Frame

/-- Prefer the caller's alias. A type reached only through an imported
    field or signature keeps its declaring module's name. -/
def fileTypeNames (files : Source.Files) (scope : Callables) (published : TypeNames := {}) : TypeNames := Id.run do
  let mut names := sourceTypeNames scope
  for (file,local_) in files.names do
    let header := files.preambles[file]?.bind (·.owner?)
    let owner := header.getD ((System.FilePath.mk file).fileStem.getD file)
    for (name,id) in local_.types.bindings do
      if names.bindings.contains id || (header.isNone && published.bindings.contains id) then continue
      if (scope.typeOrigins.getD id []).any (·.file == some file) then
        names := names.insert id (owner ++ "." ++ name)
  return published.insertMany names

/-- A module can export one procedure under several source qualifiers.
    Its linker symbol is not an additional authored spelling. -/
private def linkedNames (files : Source.Files) : Std.HashSet String := Id.run do
  let mut out := {}
  for (path,names) in files.names do
    let some unit := files.preparedFrames[path]? | continue
    for (name,_) in unit.scope.calls.own do
      let symbol := names.symbol name
      if symbol != name then out := out.insert symbol
  return out

/-- Source spellings shared by file signatures and editor navigation.
    Keep the full scope for explicit frame calls and type specialization. -/
structure AuthoredFrames where
  scope : Callables
  linked : Thunk (Std.HashSet String)

namespace AuthoredFrames

def ofFiles (files : Source.Files) (scope : Callables) : AuthoredFrames :=
  ⟨scope,Thunk.mk fun _ => linkedNames files⟩

def visible (index : AuthoredFrames) (name : String) : Bool :=
  index.scope.own.contains name || !index.linked.get.contains name

def entries (index : AuthoredFrames) : List (String × Callable) :=
  index.scope.toList.filter fun (name,_) => index.visible name

end AuthoredFrames
end Vive.Surface.Driver
