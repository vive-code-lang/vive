-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

/-! Physical-row dispatch observes the same whitespace boundaries as
    the source reader. Each keyword begins at the current position.
    The next word starts after its whole intervening gap. -/
namespace Vive.Source

namespace RowHead

def after? (s : Substring) (key : String) : Option Substring := do
  guard (key.isEmpty || s.front == key.front)
  let tail ← s.dropPrefix? key.toSubstring
  if !tail.isEmpty && tail.front.isWhitespace then some tail.trimLeft else none

def begins (s : Substring) : List String → Bool
  | [] => true
  | k::ks => (after? s k).any (begins · ks)

end RowHead

private def startsWord (row : Substring) (word : String) : Bool :=
  (row.dropPrefix? word.toSubstring).any (fun rest => rest.isEmpty || rest.front.isWhitespace)

def publicImport (row : Substring) : Bool :=
  (RowHead.after? row "pub").any fun tail => startsWord tail "import" || startsWord tail "imports"

def fileGroupDirective (row : Substring) : Bool :=
  startsWord row "imports" || publicImport row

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

/-- A declaration introducer keeps its existing meaning after `private`.
    An ordinary function name can follow the visibility modifier directly. -/
private def introducers := Std.HashSet.ofList (Headers.physicalHeads.flatten ++ Headers.fieldWords ++
  Surface.Frame.placeKeywords ++ assemblyWords ++ ambientWords)

def implicitName (name : String) := Identifier.valid name && !introducers.contains name

def namePart (ch : Char) := ch.isAlphanum || ch == '_'

def shortHead (s : Substring) :=
  (RowHead.after? s "private").any fun rest => implicitName (rest.takeWhile namePart).toString

def privateHead (s : Substring) := RowHead.begins s ["private","fn"] || shortHead s

def functionHead (s : Substring) :=
  RowHead.begins s ["fn"] || privateHead s ||
    RowHead.begins s ["pub","fn"] || RowHead.begins s ["policy","fn"]

def logicalHead (s : Substring) :=
  functionHead s || [["extern"],["pub","extern"],assemblyWords].any (RowHead.begins s)

end Vive.Source.Bodies
