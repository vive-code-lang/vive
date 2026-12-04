-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.UTF8.Characters.Reader

/-! The character and indexed-character interfaces consume
    complete scalar values from either end of the unread view. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Characters
open Reference.Library.UTF8.Characters
def name (idx back : Bool) :=
  (if idx then "utf8_char_indices_next" else "utf8_chars_next") ++ if back then "_back" else ""
def advance (idx back : Bool) :=
  let side := if back then "last" else "first"
  let position := if idx then " with its initial byte offset relative to the original view" else ""
  rule "UTF8.Characters.spec" "a valid UTF-8 interval and its iterator’s initial base"
    ("returns the "++side++" Unicode scalar"++position)
    "refuses exactly when no scalar remains"
    "consumes the selected scalar from the iterator while preserving its base, source and memory"
    "constant" (spec idx back) (read? idx back)
def registry : Registry
  | "utf8_char_indices_next",[] => some (advance true false)
  | "utf8_char_indices_next_back",[] => some (advance true true)
  | "utf8_chars_next",[] => some (advance false false)
  | "utf8_chars_next_back",[] => some (advance false true)
  | _,_ => none
end Catalog.Characters

end ViveProofs.Libraries.Authored
