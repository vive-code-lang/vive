-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.TypeNames
import Vive.Surface.Driver.FrameSignature

namespace Vive.Surface.Driver
open Frame

/-- Prefer lexical names. A type without a declared source module
    keeps its published package spelling when available. -/
def fileTypeNames (files : Source.Files) (scope : Callables) (published : TypeNames := {}) : TypeNames :=
  let bindings := files.hiddenTypeNames ((files.texts.head?.map Prod.fst).getD "") published.bindings
  { published with bindings }.insertMany (sourceTypeNames scope)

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
