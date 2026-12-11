-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic

namespace Vive.Source

/-- Build-selected implementations retain their own canonical origin and import directory. -/
abbrev Implementations := Std.HashMap String String

/-- A path is distinct from a protocol or a dotted module name. -/
def FileImport.isPath (name : String) := name.endsWith ".vive" || name.contains '/'

/-- Strip the namespace directories that actually contain the selected file. -/
private def namespaceRoot (dir : System.FilePath) (parts : List String) : System.FilePath := Id.run do
  let mut root := dir
  for part in parts.reverse.drop 1 do
    if root.fileName != some part then break
    root := root.parent.getD "."
  return root

def moduleRoot (dir : System.FilePath) (owner : Option String) : System.FilePath :=
  owner.elim dir fun name => namespaceRoot dir (name.splitOn ".")

/-- The entry label in a captured lexical graph is relative to its project. -/
def labelRoot (file : System.FilePath) (label : String) : System.FilePath :=
  namespaceRoot (file.parent.getD ".") (System.FilePath.mk label).components

/-- An emitted Core import resolves from the output directory, including for CLI
    typed units and ordinary procedure exports. -/
def relativeImport (path dir : System.FilePath) : String := Id.run do
  let mut origin := dir.components
  let mut target := path.components
  while !origin.isEmpty && !target.isEmpty && origin.head! == target.head! do
    origin := origin.tail!
    target := target.tail!
  return (System.mkFilePath (List.replicate origin.length ".." ++ target)).toString

def siblingFile (name : String) : Bool :=
  name.endsWith ".vive" && (System.FilePath.mk name).fileName == some name

end Vive.Source
