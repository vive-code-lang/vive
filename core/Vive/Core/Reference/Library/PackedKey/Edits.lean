-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Grow.Read
import Vive.Core.Reference.Library.PackedKey.SetByte.Read
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Adapter.Forward

namespace Vive.Core.Reference.Library.PackedKey.Edits
open Adapter Adapter.Raw
variable [DecidableEq Instr]
private def profile := "A packed key with exactly ceil(byte count / 8) words"
private def frame := "Preserves all other bytes, padding, length, owner identity and memory"
private def constant := "constant"

private def grow := rule "Vive.Core.Reference.Library.PackedKey.Grow.Request.spec" profile
  "Increases the byte count to the requested size if larger. New words are zeroed. With zero padding, all newly exposed bytes are zero"
  "Refuses denied growth without changing the key"
  "Keeps existing bytes and the modeled owner identity. Requests only additional words" constant
  Grow.Request.spec (Forward.read? 2 (fun _ => ⟨rfl,rfl⟩) Grow.certify?)

private def one := rule "Vive.Core.Reference.Library.PackedKey.SetByte.Input.spec" profile
  "Replaces the indexed byte" "Refuses an out-of-range index or a byte greater than 255 without changing the key"
  frame constant SetByte.Input.spec (Forward.read? 3 (fun _ => ⟨rfl,rfl⟩) SetByte.certify?)

private def many := rule "Vive.Core.Reference.Library.PackedKey.Edit.Request.spec" profile
  "Stores the leading bytes of the supplied big-endian word at the requested offset, including across a word boundary"
  "Refuses a count greater than eight or an out-of-range destination without changing the key"
  frame constant Edit.Request.spec Edit.certify?

def get : Registry
  | "packed_grow",[] => some grow
  | "packed_set",[] => some one
  | "packed_store_prefix",[] => some many
  | _,_ => none
end Vive.Core.Reference.Library.PackedKey.Edits
