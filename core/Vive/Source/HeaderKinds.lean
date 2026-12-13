-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Vive.Source.RowHead

namespace Vive.Source

private def startsWord (row : Substring) (word : String) : Bool :=
  (RowHead.dropPrefix? row word).any (fun rest => rest.isEmpty || rest.front.isWhitespace)

def publicImport (row : Substring) : Bool :=
  (RowHead.after? row "pub").any fun tail => startsWord tail "import" || startsWord tail "imports"

def fileGroupDirective (row : Substring) : Bool :=
  startsWord row "imports" || startsWord row "providers" || publicImport row

def Bodies.isPlaceDeclaration (s : Substring) :=
  RowHead.begins s ["defaults"] || RowHead.begins s ["places"] || (s.dropPrefix? "places:".toSubstring).isSome

def Bodies.isSignatureDeclaration (s : Substring) :=
  RowHead.begins s ["pub","signature"] || RowHead.begins s ["signature"] || (s.dropPrefix? "signature:".toSubstring).isSome

def Bodies.assemblyWords := ["private","asm","fn"]

namespace Headers

def physicalHeads :=
  [["codes"],["layouts"],["bytefields"],["record"],["private","record"],["host"],["type"],["variant"],["resource"],
   ["proc"],["private","proc"],["policy","proc"],["foreign"],["private","foreign"],["table"],["private","table"],
   ["frame"],["method"],["private","method"],["import","proc"]]

def fieldWords := ["map","bind","mobile","sealed","opaque","signature","fn","places","struct"]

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

def placeKeywords := ["fn","signature","extern","host","struct","packed","variant","type","private","mobile","policy"] ++ Interface.keywords

end Vive.Surface.Frame

namespace Vive.Source.Bodies

def ambientWords := ["private","ambient"]

def namePart (ch : Char) := ch.isAlphanum || ch == '_'

def privateHead (s : Substring) := RowHead.begins s ["fn"]

def functionHead (s : Substring) :=
  privateHead s || RowHead.begins s ["pub","fn"] || RowHead.begins s ["pub","policy","fn"]

def logicalHead (s : Substring) :=
  functionHead s || [["extern"],["pub","extern"],assemblyWords].any (RowHead.begins s)

end Vive.Source.Bodies
