-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Forward
import Vive.Core.Reference.Library.Collection.Dense.Append.Worker
import Vive.Core.Reference.Library.Collection.Dense.Split.Worker

/-! The two public dense transfer operations preserve arbitrary
    residents, including owners nested inside record values. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

def append := (rule "Collection.Dense.Append.spec" "two valid buffers of arbitrary values"
  "appends the complete donor in order and retains its emptied allocation"
  "allocation refusal or unrepresentable length retains both input buffers"
  "moves the resident values and charges any required capacity growth" "donor length" Append.spec Append.read?).forward
  {width:=2} (fun _ => rfl)

def split := (rule "Collection.Dense.Split.spec" "a valid buffer of arbitrary values and any word index"
  "retains the prefix and moves the suffix to an exact-sized buffer"
  "an invalid index or a denied suffix allocation retains the input buffer"
  "retains the original backing and charges for the suffix" "suffix length" Split.spec Split.read?).forward
  {width:=3,copies:=[1]} (by
    intro r
    change Forward.fits {width:=3,copies:=[1]} (Split.spec r)
    simp only [Split.spec,Split.fields]
    cases r.ok <;> rfl)

def registry : Registry
  | "vector_append",[_] => some append
  | "vector_split_off",[_] => some split
  | _,_ => none

end Vive.Core.Reference.Library.Collection.Dense.Methods
