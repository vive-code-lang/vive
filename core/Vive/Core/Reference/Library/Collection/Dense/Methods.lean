-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Collection.Dense.Append.Worker
import Vive.Core.Reference.Library.Collection.Dense.Split.Worker

/-! The two public dense transfer operations preserve arbitrary
    residents, including owners nested inside record values. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

def append := rule "Collection.Dense.Append.spec" "two valid buffers of arbitrary values"
  "appends the complete donor in order and retains its emptied allocation"
  "allocation refusal or unrepresentable length retains both input buffers"
  "moves the resident values and charges any required capacity growth" "donor length" Append.spec Append.read?

def split := rule "Collection.Dense.Split.spec" "a valid buffer of arbitrary values and any word index"
  "Retains the prefix and moves the suffix in order to an exact-sized buffer. A cut at the end returns an empty buffer without allocation"
  "an invalid index or a denied suffix allocation retains the input buffer"
  "Retains the index and original backing and accounts for the suffix allocation" "suffix length" Split.spec Split.read?

def registry : Registry
  | "vector_append",[_] => some append
  | "vector_split_off",[_] => some split
  | _,_ => none

end Vive.Core.Reference.Library.Collection.Dense.Methods
