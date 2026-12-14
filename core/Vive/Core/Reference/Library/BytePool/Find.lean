-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Find.Read
import Vive.Core.Reference.Library.Adapter.Lending

namespace Vive.Core.Reference.Library.BytePool.Find
open Adapter Adapter.Raw
variable [DecidableEq Instr]

def lookup (roles : List Vive.Core.Slot) (table cached : Bool) : Contract :=
  let layout := if table then none else loans? roles (if cached then 5 else 4) [0,1]
  let input := "A backed query whose length fits a word and a valid ordinal index. Every occupied bucket refers to a live pool row and stores the mixed digest of its complete spelling." ++
    if cached then " The supplied word is byte_key_digest of this query." else ""
  let success := if table then "Lends the payload indexed by the complete query spelling" else "Returns the ordinal indexed by the complete query spelling"
  let work := if cached then "skipped chain members" else "digest groups + skipped chain members"
  observe layout ⟨"Vive.Core.Reference.Library.BytePool.Index.Find.spec",input,success,
    "Refuses exactly when no indexed spelling matches","Preserves the inputs and memory",work⟩
    (Index.Find.spec table cached) (fun p => (Index.Find.query table cached p).family)

def get (roles : List Vive.Core.Slot) : Registry
  | "byte_table_get",[_] => some (lookup roles true false)
  | "byte_table_get_hashed",[_] => some (lookup roles true true)
  | "byte_index_get",[.named _ [_]] => some (lookup roles false false)
  | "byte_index_get_hashed",[.named _ [_]] => some (lookup roles false true)
  | _,_ => none

end Vive.Core.Reference.Library.BytePool.Find
