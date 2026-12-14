-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Document

open Vive.Surface Vive.Surface.Authoring
private def requireCheck (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)
def main : IO Unit := do
  let asciiDoc := Document.ofString "ab\ncd"
  requireCheck (asciiDoc.characterLength == 5) "ASCII length"
  requireCheck (asciiDoc.starts == #[0,3]) "ASCII line starts"
  requireCheck (asciiDoc.characterOffset? {line := 1,column := 3} == some 2) "newline coordinate"
  requireCheck (asciiDoc.characterOffset? {line := 1,column := 4} |>.isNone) "cross-line refusal"
  requireCheck (asciiDoc.characterOffset? {line := 2,column := 3} |>.isNone) "EOF refusal"
  requireCheck (asciiDoc.characterOffset? {line := 0,column := 1} |>.isNone) "zero line"
  requireCheck (asciiDoc.characterOffset? {line := 1,column := 0} |>.isNone) "zero column"
  requireCheck (asciiDoc.extractCharacters 1 4 == "b\nc") "ASCII span"
  let unicodeText := "α𠀀\ncafé"
  let unicodeDoc := Document.ofString unicodeText
  requireCheck (unicodeDoc.characterLength == 7) "Unicode scalar length"
  requireCheck (unicodeDoc.starts == #[0,3]) "Unicode line starts"
  requireCheck (unicodeDoc.characterOffset? {line := 2,column := 4} == some 6) "Unicode position"
  requireCheck (unicodeDoc.characterOffset? {line := 2,column := 5} |>.isNone) "Unicode EOF"
  requireCheck (unicodeDoc.characterOffset? {line := 1,column := 2,part := .grouped 99} == some 1) "ordinal independence"
  requireCheck (unicodeDoc.extractCharacters 0 2 == "α𠀀") "four-byte span"
  requireCheck (unicodeDoc.extractCharacters 0 7 == unicodeText) "complete raw bytes"
  IO.println "indexed document scratch checks: passed"
