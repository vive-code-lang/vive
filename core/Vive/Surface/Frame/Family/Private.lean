-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots.Names
import Std.Data.TreeSet

namespace Vive.Surface.Frame

export SourceSlots (anonymousResult)

def privateStem := "vvlocal_"
abbrev privateName := Identifier.privateName

def placeName (text : String) := Identifier.valid text || privateName text
def quotedName (word : String) :=
  word.front == '`' && Identifier.valid (Identifier.inside word) true
def placeWord (word : String) := placeName word || quotedName word

/-- Only marked tokens use this lexical namespace. An unescaped
    backtick cannot occur in a quoted symbol. The letter ends the
    numeric address before any static suffix. Tokens keep their
    original width for adjacency. -/
def privateSymbol (text : String) := Identifier.privatePrefix ++ text.drop privateStem.length ++ "i"

/-- Private symbols issued by this invocation and its lexical parents. -/
abbrev PrivateRoots := Thunk (Std.TreeSet String)

instance : Inhabited PrivateRoots := ⟨.pure {}⟩

/-- Registered symbols are prefix-free (see `privateIndexed_address`).
    A symbol may have an interpolated suffix, so check its predecessor. -/
@[inline] def PrivateRoots.owns (roots : PrivateRoots) (key : String) :=
  (roots.get.getLE? key).any (key.startsWith ·)

/-- Extract the name selected by interpolation. -/
def Family.unbraced (key : String) :=
  if key.front == '{' then Identifier.inside key else key

end Vive.Surface.Frame
