-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frontend

namespace Vive.Surface.Driver
open Frame

/-- Prefer the caller's alias. A type reached only through an imported
    field or signature keeps its declaring module's name. -/
def fileTypeNames (files : Source.Files) (scope : Callables) : TypeNames := Id.run do
  let mut names := sourceTypeNames scope
  for (file,local_) in files.names do
    let some owner := files.frames[file]?.bind (·.sourceModule) | continue
    for (name,id) in local_.types.bindings do
      if names.bindings.contains id then continue
      if (scope.typeOrigins.getD id []).any (·.file == some file) then
        names := names.insert id (owner ++ "." ++ name)
  return names

/-- Several generated workers can point to one value declaration, including
    a private name from a dependency. Expose only its lexical spellings. -/
private def valueSites (p : Frontend) : Std.HashSet (String × Nat × Nat) := Id.run do
  let mut sites := {}
  for unit in p.graph.modules do
    for d in unit.parsed.declarations do
      let .function fn := d.value | continue
      if fn.body matches .framed .. then continue
      sites := sites.insert (unit.path,d.name.line,d.name.column)
  return sites

/-- A module can export one procedure under several source qualifiers.
    Its linker symbol is not an additional authored spelling. -/
private def linkedNames (files : Source.Files) : Std.HashSet String := Id.run do
  let mut out := {}
  for (path,names) in files.names do
    let some unit := files.declaredModule? path | continue
    for d in unit.declarations do
      let some p := d.procedure | continue
      let name := Source.Targets.name p.name
      let symbol := names.symbol name
      if symbol != name then out := out.insert symbol
  return out

/-- Source spellings shared by file signatures and editor navigation.
    Keep the full scope for explicit frame calls and type specialization. -/
structure AuthoredFrames where
  scope : Callables
  path : String
  values : Thunk (Std.HashSet (String × Nat × Nat))
  linked : Thunk (Std.HashSet String)

namespace AuthoredFrames

def ofFiles (files : Source.Files) (frontend? : Option Frontend) (path : String) (scope : Callables) :
    AuthoredFrames :=
  ⟨scope,path,Thunk.mk fun _ => (frontend?.map valueSites).getD {},Thunk.mk fun _ => linkedNames files⟩

def visible (index : AuthoredFrames) (name : String) (c : Callable) : Bool :=
  !index.values.get.contains (c.origin.file.getD index.path,c.origin.number,c.origin.column) &&
  (index.scope.own.contains name || !index.linked.get.contains name)

def entries (index : AuthoredFrames) : List (String × Callable) :=
  index.scope.toList.filter fun (name,c) => index.visible name c

end AuthoredFrames
end Vive.Surface.Driver
