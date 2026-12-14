-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Digest.Read
import Vive.Core.Reference.Library.BytePool.Read
import Vive.Core.Reference.Library.BytePool.Create
import Vive.Core.Reference.Library.BytePool.Find
import Vive.Core.Reference.Library.BytePool.Edit
import Vive.Core.Reference.Library.BytePool.Store.Methods
import Vive.Core.Reference.Library.Adapter.Forward

namespace Vive.Core.Reference.Library.BytePool.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

def digest := rule "Vive.Core.Reference.Library.BytePool.Digest.spec"
  "Backed byte view whose length fits a word"
  "Returns the ordinal index digest. Equal bytes give equal digests. On views shorter than eight bytes equality of digests implies equal bytes."
  "Always succeeds" "Preserves the input and memory" "number of complete eight-byte words before the last byte"
  Digest.spec (Forward.total? 2 (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl) Digest.certify?)

def get (roles : List Vive.Core.Slot) : Registry
  | "byte_key_digest",[] => some digest
  | name,types =>
    Read.get roles name types <|>
    Create.get name types <|>
    Find.get roles name types <|>
    Edit.get name types <|>
    Store.get name types

end Vive.Core.Reference.Library.BytePool.Methods
