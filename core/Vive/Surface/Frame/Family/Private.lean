-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots.Names
import Std.Data.TreeSet

namespace Vive.Surface.Frame

export SourceSlots (anonymousResult)

def privateStem := "vvlocal_"
abbrev privateName := Identifier.privateName

def placeName (text : String) := Identifier.valid text || privateName text
def placeWord (word : String) := placeName word || word.front == '`'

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
  if key.front == '{' then Identifier.inside key else key

/-- Inside an explicit hole, both input spellings name the same role. -/
@[inline] def Family.explicit? (inputs : Std.HashMap String α) (name : String) :=
  inputs[name]? <|> inputs["`" ++ name ++ "`"]?

end Vive.Surface.Frame
