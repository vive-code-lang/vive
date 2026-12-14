-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Find.Read
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.BytePool.Find
open Adapter Adapter.Raw
variable [DecidableEq Instr]

def lookup (table cached : Bool) := rule "Vive.Core.Reference.Library.BytePool.Index.Find.spec"
  ("A backed query whose length fits a word and a valid ordinal index. Every occupied bucket refers to a live pool row and stores the mixed digest of its complete spelling." ++
   if cached then " The supplied word is byte_key_digest of this query." else "")
  (if table then "Lends the payload indexed by the complete query spelling" else "Returns the ordinal indexed by the complete query spelling")
  "Refuses exactly when no indexed spelling matches" "Preserves the inputs and memory"
  (if cached then "skipped chain members" else "digest groups + skipped chain members")
  (Index.Find.spec table cached)
  (fun p => (Index.Find.query table cached p).certify?)

def get : Registry
  | "byte_table_get",[_] => some (lookup true false)
  | "byte_table_get_hashed",[_] => some (lookup true true)
  | "byte_index_get",[.named _ [_]] => some (lookup false false)
  | "byte_index_get_hashed",[.named _ [_]] => some (lookup false true)
  | _,_ => none

end Vive.Core.Reference.Library.BytePool.Find
