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

/-- A fragment with grammatical heads that an enclosing row can still supply. -/
structure CommandScope where
  address : String
  names : Std.HashMap String String → Array String
  commands : Array String

/-- The issuing invocation's pending heads and the enclosing private
    symbols. Only a repeated body needs the symbol index. -/
structure PrivateRoots where
  symbols : Thunk (Std.TreeSet String)
  selected? : Option CommandScope := none

/-- Keep every name this invocation may declare through a selected head.
    A repeated inner body must still refer to the enclosing slot. -/
def PrivateRoots.issue (symbols : Thunk (Std.TreeSet String)) (selected? : Option CommandScope) : PrivateRoots :=
  ⟨selected?.elim symbols (fun cmd => Thunk.mk fun _ => symbols.get.insert cmd.address),selected?⟩

def PrivateRoots.pure (keys : Std.TreeSet String) : PrivateRoots := ⟨.pure keys,none⟩
def PrivateRoots.get (roots : PrivateRoots) := roots.symbols.get
instance : Inhabited PrivateRoots := ⟨.pure {}⟩

/-- The two spellings name the same parameter at declaration. -/
def Family.unbraced (key : String) :=
  if key.front == '{' then Identifier.inside key else key

/-- Inside an explicit hole, both input spellings name the same role. -/
@[inline] def Family.explicit? (inputs : Std.HashMap String α) (name : String) :=
  inputs[name]? <|> inputs["`" ++ name ++ "`"]?

end Vive.Surface.Frame
