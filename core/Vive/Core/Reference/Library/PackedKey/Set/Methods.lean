-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Read
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.PackedKey.Set
open Adapter Adapter.Raw
variable [DecidableEq Instr]
private def profile :=
  "A backed byte query with length fitting a word. A valid set of distinct packed keys with " ++
  "ceil(byte count / 8) words each. Matching compares the zero-padded query words and byte counts"
private def work := "2 × query words + (1 + query words) × skipped chain members"

private def member (kind : Member.Kind) (hit : String) : Contract :=
  rule "Vive.Core.Reference.Library.PackedKey.Member.spec" profile hit
    "Refuses an absent key without changing the set or memory"
    "Keeps the byte query, capacity and all other residents" work
    (Member.spec kind) (Member.certify? kind)

def get : Registry
  | "set_get_bytes",[] => some (member .get "Lends the original resident, preserving the set and memory")
  | "set_take_bytes",[] => some (member .take "Transfers the original resident and recycles its slot, preserving memory")
  | "set_erase_bytes",[] => some (member .erase "Releases the original resident and recycles its slot")
  | _,_ => none

end Vive.Core.Reference.Library.PackedKey.Set
