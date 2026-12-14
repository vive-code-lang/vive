-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Store.Read

namespace Vive.Core.Reference.Library.BytePool.Store
open Adapter Adapter.Raw
variable [DecidableEq Instr]

private def input (cached : Bool) :=
  "A backed spelling, a proposal and a valid ordinal index paired one-to-one with its live pool rows. Each occupied digest and ordinal agree with the entire spelling. Counts and capacities fit words." ++
    if cached then " The supplied word is byte_key_digest of this spelling." else ""
private def refuse := "Returns the proposal and keeps all bindings and live rows on refused growth. Earlier capacity changes can persist"
private def frame := "Preserves every other indexed spelling and payload. Records exact allocation, release and rollback effects"
private def units (cached : Bool) :=
  (if cached then "" else "digest groups + ") ++ "spelling length + maximum index probe or rehash work"

def index (cached : Bool) :=
  rule "Vive.Core.Reference.Library.BytePool.Index.Intern.Input.spec" (input cached)
    "Returns the ordinal with Published on insertion or Retained(proposal) on a hit"
    refuse frame (units cached) (fun x => Index.Intern.Input.spec x cached) (Index.Intern.certify? cached)

def store (k : Kind) (cached : Bool) :=
  rule "Vive.Core.Reference.Library.BytePool.Store.spec" (input cached)
    (if k=.put then "Adds the next row or replaces the resident payload in place, releasing its previous value"
     else "Returns the next ordinal on insertion or the original ordinal on a hit, releasing the duplicate proposal")
    refuse frame (units cached) (spec k cached) (certify? k cached)

def get : Registry
  | "byte_index_intern",[.named _ [_],_] => some (index false)
  | "byte_index_intern_hashed",[.named _ [_],_] => some (index true)
  | "byte_pool_intern",[_] => some (store .pool false)
  | "byte_pool_intern_hashed",[_] => some (store .pool true)
  | "byte_table_intern",[_] => some (store .table false)
  | "byte_table_intern_hashed",[_] => some (store .table true)
  | "byte_table_put",[_] => some (store .put false)
  | "byte_table_put_hashed",[_] => some (store .put true)
  | _,_ => none

end Vive.Core.Reference.Library.BytePool.Store
