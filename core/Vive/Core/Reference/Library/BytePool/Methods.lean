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

def get (roles : List Vive.Core.Slot) : Registry := fun name types => do
  match types with
  | [ty] =>
    match name with
    | "byte_table_new" => return Create.empty true
    | "byte_pool_new" => return Create.empty false
    | "byte_pool_index" | "byte_index_init" => return Create.index
    | "byte_table_len" => return Read.len roles true
    | "byte_pool_len" => return Read.len roles false
    | "byte_table_finish" => return Read.finish
    | "byte_pool_value" => return Read.value
    | "byte_pool_key" => return Read.key
    | "byte_table_at" => return Read.pair true
    | "byte_pool_at" => return Read.pair false
    | "byte_pool_reserve" => return Edit.reserve
    | "byte_pool_replace" => return Edit.replace
    | "byte_pool_intern" => return Store.store .pool false
    | "byte_pool_intern_hashed" => return Store.store .pool true
    | "byte_table_intern" => return Store.store .table false
    | "byte_table_intern_hashed" => return Store.store .table true
    | "byte_table_put" => return Store.store .put false
    | "byte_table_put_hashed" => return Store.store .put true
    | "byte_table_get" => return Find.lookup roles true false
    | "byte_table_get_hashed" => return Find.lookup roles true true
    | _ =>
      let .named _ [_] := ty | none
      match name with
      | "byte_index_get" => return Find.lookup roles false false
      | "byte_index_get_hashed" => return Find.lookup roles false true
      | _ => none
  | [arg,value] =>
    match name,arg,value with
    | "byte_index_intern",.named _ [_],_ => return Store.index false
    | "byte_index_intern_hashed",.named _ [_],_ => return Store.index true
    | "byte_table_edit",.named ..,.word => return Edit.update
    | _,_,_ => none
  | [] => if name == "byte_key_digest" then some digest else none
  | _ => none

end Vive.Core.Reference.Library.BytePool.Methods
