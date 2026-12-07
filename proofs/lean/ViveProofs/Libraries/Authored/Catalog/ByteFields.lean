-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.ByteFields.Codec
import ViveProofs.Libraries.Authored.ByteFields.Match
import ViveProofs.Libraries.Authored.ByteFields.Prefix
import ViveProofs.Libraries.Authored.Catalog.Collection

/-! Public packed byte I/O and pattern matching. The codecs also
    admit round trips between each corresponding reader and writer. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.ByteFields
open Reference.Library Authored.ByteFields
def identity :=
  let arg := Collection.fill [Collection.bits (Collection.arg "element")]
  Windows.make ⟨arg,Collection.success arg⟩ "success" "a word" "returns the input" "total" "retains memory"
def atOffset := relation "Authored.ByteFields.Match.found" "byte views of representable length and any relative offset"
  "bit iff the full pattern fits and its bytes match beginning at the offset"
  "an out-of-range offset or short remainder returns zero" "retains both views, offset and memory"
  Match.spec (fun _ q => (body? q Match.code 10).map fun b => ⟨Match.matches_ b.down⟩)
def prefixWord := rule "Authored.ByteFields.Prefix.spec" "byte view of representable length and a word index"
  "returns up to eight bytes in big-endian order with trailing zero bytes"
  "refuses an index at or beyond the end" "retains both inputs and memory" "constant"
  Prefix.spec Prefix.check?
def registry : Registry
  | "byte_prefix_word",[] => some prefixWord
  | "word_identity",[] => some identity
  | "bytes_at",[] => some atOffset
  | "read_u16_order",[] => some (readRule ⟨.u16,true⟩)
  | name,[] => Codec.all.findSome? (Codec.rule? name)
  | _,_ => none
end Catalog.ByteFields

end ViveProofs.Libraries.Authored
