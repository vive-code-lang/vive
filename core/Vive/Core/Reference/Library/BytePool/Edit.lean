-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Update
import Vive.Core.Reference.Library.BytePool.Reserve.Read

namespace Vive.Core.Reference.Library.BytePool.Edit
open Adapter Adapter.Raw

def replace := rule "Vive.Core.Reference.Library.BytePool.Replace.Input.spec"
  "A pool whose row count fits a word, an ordinal and a proposal"
  "Replaces that ordinal's payload and releases the previous one" "Refuses a missing ordinal, retaining the proposal"
  "Preserves every spelling, all other rows and both capacities" "constant"
  Replace.Input.spec Replace.certify?

def reserve [DecidableEq Instr] := rule "Vive.Core.Reference.Library.BytePool.Reserve.Input.spec"
  "Each live sequence fits its representable capacity and two additional counts are supplied"
  "Ensures room for the additional rows and bytes"
  "Refuses overflow or denied allocation. If byte growth fails, earlier row growth is retained"
  "Preserves all live rows and bytes. Records allocations in row then byte order" "constant"
  Reserve.Input.spec Reserve.certify?

def update := rule "Vive.Core.Reference.Library.BytePool.Update.Input.spec"
  "The row count fits a word. A present payload is a record with one word field. The caller supplies an increment"
  "Adds the increment to the resident count"
  "Refuses a missing ordinal, overflow or a zero result without changing the count"
  "Preserves the increment, the index, every spelling, other rows, capacities and memory" "constant"
  Update.Input.spec Update.certify?

def get [DecidableEq Instr] : Registry
  | "byte_pool_reserve",[_] => some reserve
  | "byte_table_edit",[.named ..,.word] => some update
  | "byte_pool_replace",[_] => some replace
  | _,_ => none

end Vive.Core.Reference.Library.BytePool.Edit
