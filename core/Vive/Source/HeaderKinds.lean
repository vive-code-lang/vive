-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Vive.Source.LineLexer
import Vive.Source.RowHead

namespace Vive.Source

/-- Match one of the header keywords, including its separator. -/
def RowHead.anyWord (row : Substring) : List String → Bool
  | [] => false
  | key :: rest => (RowHead.after? row key).isSome || RowHead.anyWord row rest

private def startsWord (row : Substring) (word : String) : Bool :=
  (RowHead.dropPrefix? row word).any (fun rest => rest.isEmpty || rest.front.isWhitespace)

def publicImport (row : Substring) : Bool :=
  (RowHead.after? row "pub").any fun tail => startsWord tail "import"

def fileGroupDirective (row : Substring) : Bool :=
  (startsWord row "import" && !RowHead.begins row ["import","proc"]) || publicImport row

@[inline] private def roleHeader (s : Substring) (key : String) :=
  (RowHead.dropPrefix? s key).any fun tail =>
    !tail.isEmpty && (tail.front.isWhitespace || tail.front == ':')

def Bodies.isPlaceDeclaration (s : Substring) := roleHeader s "places"

def Bodies.isSignatureDeclaration (s : Substring) :=
  roleHeader s "signature" || RowHead.begins s ["pub","signature"]

def Bodies.assemblyWords := ["asm","fn"]

/-- Source visibility is explicit. Internal declarations carry a marker
    on private members so generated and authored workers link alike. -/
def visibilityWords : List String → List String
  | "pub" :: rest => rest
  | words => "private" :: words

def usesPublicMarker (words : List String) :=
  words.head?.any (["proc","method","extern","asm","ambient","table","map"].contains ·) ||
    words.take 2 == ["policy","proc"]

def visibleHeader (words : List String) :=
  let bare := if words.head?.any (["pub","private"].contains ·) then words.tail else words
  if usesPublicMarker bare then visibilityWords words else words

def sourceHeader (words : List String) :=
  if words.head? == some "private" && usesPublicMarker words.tail then words.tail
  else if usesPublicMarker words then "pub" :: words else words

@[inline] def callableHead (row : Substring) (kind : String) :=
  let named := fun s => (RowHead.after? s kind).isSome
  named row || (RowHead.after? row "pub").any fun pub =>
    named pub || (RowHead.after? pub "policy").any named

/-- A raw instruction header spells its slot clauses with in/ok/err.
    A structured header carries roles, frame states or parenthesized masks. -/
def structuredSlots (words : List String) : Bool :=
  let args := (words.drop (words.idxOf "proc" + 2)).dropWhile (["cold","deadlock_free"].contains ·)
  match args with
  | "in" :: _ => false
  | "(" :: xs =>
    match xs.dropWhile (· != ")") with
    | ")" :: "ok" :: t :: _ => t == "("
    | _ => true
  | _ => true

def structuredProc (row : Substring) :=
  callableHead row "proc" && structuredSlots (lineTokens row)

namespace Headers

/-- At the start of a field row, write these names with explicit types
    so an indented declaration cannot become a group of bare names. -/
def declarationWord (name : String) :=
  ["proc","pub","codes","bytefields","record","private","host","type","variant","resource",
   "asm","ambient","table","frame","method","import","map","bind","mobile","sealed","opaque",
   "signature","fn","places"].contains name

end Headers

end Vive.Source

namespace Vive.Surface.Frame.Interface

def keywords := ["interface", "impl", "dynamic"]

def starts (s : Substring) :=
  let row := Source.RowHead.bare s
  (Source.RowHead.dropPrefix? row "impl<").isSome || Source.RowHead.anyWord row keywords

end Vive.Surface.Frame.Interface

namespace Vive.Surface.Frame

def placeKeywords := ["fn","signature","extern","host","packed","variant","type","private","mobile","policy"] ++ Interface.keywords

end Vive.Surface.Frame

namespace Vive.Source.Bodies

def ambientWords := ["ambient","fn"]

def namePart (ch : Char) := ch.isAlphanum || ch == '_'

def privateHead (s : Substring) := RowHead.begins s ["fn"]

def functionHead (s : Substring) := callableHead s "fn"

def logicalHead (s : Substring) :=
  functionHead s || structuredProc s || [["extern"],["pub","extern"],assemblyWords].any (RowHead.begins s)

end Vive.Source.Bodies
