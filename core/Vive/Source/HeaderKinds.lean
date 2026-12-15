-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Vive.Source.LineLexer
import Vive.Source.RowHead

namespace Vive.Source

/-- Match one of the header keywords, including its separator. -/
def RowHead.anyWord (row : Substring) : List String → Bool
  | [] => false
  | key :: rest => (RowHead.after? row key).isSome || RowHead.anyWord row rest

def RowHead.startsWord (row : Substring) (word : String) : Bool :=
  (RowHead.dropPrefix? row word).any (fun rest => rest.isEmpty || rest.front.isWhitespace)

def publicImport (row : Substring) : Bool :=
  (RowHead.after? row "pub").any fun tail => RowHead.startsWord tail "import"

def fileGroupDirective (row : Substring) : Bool :=
  (RowHead.startsWord row "import" && !RowHead.begins row ["import","proc"]) || publicImport row

@[inline] private def roleHeader (s : Substring) (key : String) :=
  (RowHead.dropPrefix? s key).any fun tail =>
    !tail.isEmpty && (tail.front.isWhitespace || tail.front == ':' || tail.front == '<')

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

namespace Headers

/-- Declaration keywords can follow `pub`. Worker keywords can also
    follow `pub policy`. Read the shared prefixes once. -/
structure Head where
  source : Substring
  bare : Substring
  worker : Substring

@[inline] def Head.read (row : Substring) : Head :=
  let pub := RowHead.after? row "pub"
  let bare := pub.getD row
  ⟨row,bare,(pub.bind fun r => RowHead.after? r "policy").getD bare⟩

@[inline] def Head.fn (h : Head) := (RowHead.after? h.worker "fn").isSome

@[inline] def Head.proc (h : Head) := (RowHead.after? h.worker "proc").isSome

def Head.structured (h : Head) := h.proc && structuredSlots (lineTokens h.source)

@[inline] def Head.foreign (h : Head) :=
  (RowHead.after? h.bare "extern").isSome || RowHead.begins h.source Bodies.assemblyWords

@[inline] def Head.logical (h : Head) := h.fn || h.structured || h.foreign

/-- At the start of a field row, write these names with explicit types
    so an indented declaration cannot become a group of bare names. -/
def declarationWord (name : String) :=
  ["proc","pub","codes","bytefields","record","private","host","type","variant","resource",
   "asm","ambient","table","frame","method","import","map","bind","mobile","sealed","opaque",
   "signature","fn","places"].contains name

end Headers

def structuredProc (s : Substring) := (Headers.Head.read s).structured

end Vive.Source

namespace Vive.Surface.Frame.Interface

def keywords := ["interface", "impl", "dynamic"]

def starts (s : Substring) :=
  let row := Source.RowHead.bare s
  (Source.RowHead.dropPrefix? row "impl<").isSome || Source.RowHead.anyWord row keywords

end Vive.Surface.Frame.Interface

namespace Vive.Source.Bodies

def ambientWords := ["ambient","fn"]

def privateHead (s : Substring) := RowHead.begins s ["fn"]

def functionHead (s : Substring) := (Headers.Head.read s).fn

def logicalHead (s : Substring) := (Headers.Head.read s).logical

end Vive.Source.Bodies
