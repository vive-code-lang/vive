-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors
import Vive.SourceSlots.Names

namespace Vive.Core.Naming

abbrev workerPrefix := "vive_pkg_"

/-- Keep the source spelling as the native label for ordinary type names.
    Constructor tags and argument separators have distinct encodings
    when a programmatic declaration uses them as a nominal name. -/
def literalTag (name : String) : Bool :=
  !reservedTypeName name && name != "slice.str" && !name.isEmpty && !name.startsWith "!" &&
    !name.startsWith workerPrefix &&
    name.all fun c => !c.isWhitespace && c != ',' && c != '<' && c != '>'

def symbolEscape (tag : Char) (s : String) := "!".push tag ++ Identifier.component s

def symbolSpellings : Ty.Spellings := {
  integer := fun
    | .structural d => if d == .octet then symbolEscape 'i' "" else d.spelling
    | .fixed n r => symbolEscape 'd' n ++ "<" ++ r.spelling ++ ">"
    | .interval n a b => symbolEscape 'r' n ++ s!"<{a},{b}>"
  nominal := fun n => if literalTag n then n else symbolEscape 'n' n
  parameter := fun n => symbolEscape 'v' n
  host := fun
    | .record n => symbolEscape 'h' n
    | .slice (.record n) => symbolEscape 's' n
    | .slice .text => "slice.str"
    | .text => "str"
}

def typeLabel := Ty.spell symbolSpellings

def linkedLabel (s : String) :=
  s.front == 'm' && (s.startsWith "module_" || s.startsWith "mixed_")

/-- Preserve imported C object labels. A local type with that spelling
    receives the usual length-delimited escape. -/
def publicSpelling (s : String) :=
  if SourceSlots.marked s then
    let label := s.drop 2
    if linkedLabel label then label else s
  else if linkedLabel s then "#`" ++ s else s

/-- Exposed C names preserve ordinary identifiers. Escaped components
    start with a decimal length. -/
def exposed (s : String) :=
  let label := publicSpelling s
  if Identifier.valid label then label else Identifier.component label

end Vive.Core.Naming
