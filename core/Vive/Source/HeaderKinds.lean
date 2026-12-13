-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Vive.Source.LineLexer
import Vive.Source.RowHead

namespace Vive.Source

private def startsWord (row : Substring) (word : String) : Bool :=
  (RowHead.dropPrefix? row word).any (fun rest => rest.isEmpty || rest.front.isWhitespace)

def publicImport (row : Substring) : Bool :=
  (RowHead.after? row "pub").any fun tail => startsWord tail "import" || startsWord tail "imports"

def fileGroupDirective (row : Substring) : Bool :=
  startsWord row "imports" || startsWord row "providers" || publicImport row

def Bodies.isPlaceDeclaration (s : Substring) :=
  RowHead.begins s ["places"] || (s.dropPrefix? "places:".toSubstring).isSome

def Bodies.isSignatureDeclaration (s : Substring) :=
  RowHead.begins s ["pub","signature"] || RowHead.begins s ["signature"] || (s.dropPrefix? "signature:".toSubstring).isSome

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

def procHeads := [["proc"],["pub","proc"],["pub","policy","proc"]]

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
  procHeads.any (RowHead.begins row) && structuredSlots (lineTokens row)

namespace Headers

def physicalHeads := procHeads ++
  [["codes"],["layouts"],["bytefields"],["record"],["private","record"],["host"],["type"],["variant"],["resource"],
   ["asm","proc"],["ambient","fn"],["table"],["pub","table"],
   ["frame"],["method"],["pub","method"],["import","proc"]]

def fieldWords := ["map","bind","mobile","sealed","opaque","signature","fn","places","pub"]

/-- At the start of a field row, write these names with explicit types
    so an indented declaration cannot become a group of bare names. -/
def declarationWord (name : String) :=
  physicalHeads.any (fun ks => ks.head? == some name) ||
    fieldWords.contains name

end Headers

end Vive.Source

namespace Vive.Surface.Frame.Interface

def keywords := ["interface", "impl", "dynamic"]

def starts (s : Substring) :=
  let row := (Source.RowHead.after? s "private").getD s
  (row.dropPrefix? "impl<".toSubstring).isSome || keywords.any fun k => Source.RowHead.begins row [k]

end Vive.Surface.Frame.Interface

namespace Vive.Surface.Frame

def placeKeywords := ["fn","signature","extern","host","packed","variant","type","private","mobile","policy"] ++ Interface.keywords

end Vive.Surface.Frame

namespace Vive.Source.Bodies

def ambientWords := ["ambient","fn"]

def namePart (ch : Char) := ch.isAlphanum || ch == '_'

def privateHead (s : Substring) := RowHead.begins s ["fn"]

def functionHead (s : Substring) :=
  privateHead s || RowHead.begins s ["pub","fn"] || RowHead.begins s ["pub","policy","fn"]

def logicalHead (s : Substring) :=
  functionHead s || structuredProc s || [["extern"],["pub","extern"],assemblyWords].any (RowHead.begins s)

end Vive.Source.Bodies
