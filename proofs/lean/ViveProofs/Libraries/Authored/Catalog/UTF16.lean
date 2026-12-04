-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.UTF16.Hint
import Vive.Core.Reference.Library.UTF16.History

/-! UTF-16 code units and iteration over the corresponding
    units of a validated UTF-8 substring. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.UTF16
open Reference.Library
private def domain := "the UTF-16 encoder of a valid UTF-8 string view"
private def frame := "preserves the supplied text and all memory"
def advance := rule "UTF16.Cursor.spec" domain
  "emits the next code unit, holding a low surrogate between the two halves of a supplementary scalar"
  "refuses at exhaustion and retains the cursor" frame "constant" UTF16.Cursor.spec UTF16.read?
def hint := rule "UTF16.Hint.spec" domain
  "bounds the number of unread units by the byte count and one third of it rounded up, plus the held surrogate"
  "total" "preserves the entire input and memory" "constant" UTF16.Hint.spec UTF16.Hint.read?
def create := rule "UTF16.Units.cast" "an unsigned word" "encodes a 16-bit unit as two octets"
  "refuses words outside 0..65535" "retains input and memory" "constant" UTF16.Units.cast.spec UTF16.Units.cast.certify?
def read (shared : Bool) :=
  let c := UTF16.Units.read shared
  rule "UTF16.Units.read" "a pair of low and high octets" "returns the original unsigned 16-bit value, including surrogates"
    "total" "retains input and memory" "constant" c.spec c.certify?
def registry : Registry
  | "utf16_unit_from_word",[] => some create
  | "utf16_unit_value",[] => some (read false)
  | "utf16_unit_read",[] => some (read true)
  | "utf16_encode_next",[] => some advance
  | "utf16_encode_size_hint",[] => some hint
  | _,_ => none
end Catalog.UTF16

end ViveProofs.Libraries.Authored
