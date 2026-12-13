-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors
import Vive.Identifier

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
    | h => h.spelling
}

def typeLabel := Ty.spell symbolSpellings

/-- Exposed C names preserve ordinary identifiers. Escaped components
    start with a decimal length. -/
def exposed (s : String) := if Identifier.valid s then s else Identifier.component s

end Vive.Core.Naming
