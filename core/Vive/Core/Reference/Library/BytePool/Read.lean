-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Access
import Vive.Core.Reference.Library.Adapter.Lending

namespace Vive.Core.Reference.Library.BytePool.Read
open Adapter Adapter.Raw

private def arena := "A byte arena and rows holding each offset, size and payload. Counts fit words."
private def frame := "Preserves the input places and memory"
private def miss := "Refuses a missing row or a spelling outside the byte arena"

def len (roles : List Vive.Core.Slot) (table : Bool) := observe (loans? roles 2 [0])
  ⟨"Vive.Core.Reference.Library.BytePool.Length.spec", arena,
    "Returns the number of live rows", "Always succeeds", frame, "constant"⟩
  (Length.spec table) (Access.paths (.length table))

def finish := rule "Vive.Core.Reference.Library.BytePool.Finish.spec"
  "An owned byte table" "Transfers the whole byte pool in its original row order"
  "Always succeeds" "Releases the index and retains the arena and all payloads" "constant"
  Finish.spec (Access.certify? .finish)

def value := rule "Vive.Core.Reference.Library.BytePool.Payload.spec"
  arena "Lends the payload at the requested ordinal" "Refuses a missing row" frame "constant"
  Payload.spec (Access.certify? .payload)

def key := rule "Vive.Core.Reference.Library.BytePool.Key.spec"
  arena "Lends the exact spelling at the requested ordinal" miss frame "constant"
  Key.spec (Access.certify? .spelling)

def pair (table : Bool) := rule "Vive.Core.Reference.Library.BytePool.Pair.spec"
  arena "Lends the exact spelling and payload at the requested ordinal" miss frame "constant"
  (Pair.spec table) (Access.certify? (.pair table))

def get (roles : List Vive.Core.Slot) : Registry
  | "byte_table_len",[_] => some (len roles true)
  | "byte_pool_len",[_] => some (len roles false)
  | "byte_table_finish",[_] => some finish
  | "byte_pool_value",[_] => some value
  | "byte_pool_key",[_] => some key
  | "byte_table_at",[_] => some (pair true)
  | "byte_pool_at",[_] => some (pair false)
  | _,_ => none

end Vive.Core.Reference.Library.BytePool.Read
