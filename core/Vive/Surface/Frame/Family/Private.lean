-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Std.Data.TreeSet

namespace Vive.Surface.Frame

/-- A return without a label occupies a new typed slot. As with family
    bindings, an authored symbol cannot include an unescaped backtick. -/
def anonymousResult := "#`result"

def privateStem := "vvlocal_"
abbrev privateName := Identifier.privateName

def placeName (text : String) := Identifier.valid text || privateName text

/-- Only marked tokens use this lexical namespace. An unescaped
    backtick cannot occur in a quoted symbol. The letter ends the
    numeric address before any static suffix. Tokens keep their
    original width for adjacency. -/
def privateSymbol (text : String) := Identifier.privatePrefix ++ text.drop privateStem.length ++ "i"

/-- The enclosing private symbols, indexed only for a repeated body. -/
abbrev PrivateRoots := Thunk (Std.TreeSet String)
instance : Inhabited PrivateRoots := ⟨.pure {}⟩

/-- The two spellings name the same parameter at declaration. -/
def Family.unbraced (key : String) :=
  if key.front == '{' then (key.drop 1).dropRight 1 else key

end Vive.Surface.Frame
