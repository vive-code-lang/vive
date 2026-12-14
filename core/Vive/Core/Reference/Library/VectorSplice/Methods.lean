-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Forward
import Vive.Core.Reference.Library.VectorSplice.Close
import Vive.Core.Reference.Library.VectorSplice.Open

namespace Vive.Core.Reference.Library.VectorSplice.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

def start : Raw.Contract :=
  (rule "VectorSplice.begin_" "Valid vectors and two arbitrary word bounds"
    "Stages the displaced interval for consumption and reserves room for the replacement in order"
    "Invalid bounds, capacity overflow or refused growth return both vectors unchanged"
    "Accounts for capacity and allocation attempts before any transfer" "combined input length"
    VectorSplice.begin_ VectorSplice.Open.read?).forward
    {width:=5,copies:=[1,2]} (by
      intro r
      change Forward.fits {width:=5,copies:=[1,2]} (VectorSplice.begin_ r)
      simp only [VectorSplice.begin_]
      split <;> rfl)

def endpoint (back : Bool) : Raw.Contract :=
  let side := if back then "last" else "first"
  (rule "VectorSplice.observe" "An open splice"
    ("Takes the " ++ side ++ " unread displaced element")
    "An exhausted splice is unchanged and the item slot stays vacant"
    "Preserves the other elements, both capacities and memory" "constant"
    (VectorSplice.observe (.pop back)) (VectorSplice.Observe.read? (.pop back))).forward
    {width:=2} (fun _ => rfl)

def count : Raw.Contract :=
  (rule "VectorSplice.observe" "A shared splice reference"
    "Returns the unread count as a word" "Always succeeds"
    "Preserves the splice and memory" "constant"
    (VectorSplice.observe .length) (VectorSplice.Observe.read? .length)).forward
    {width:=2,total:=true} (fun _ => rfl)

private def ready :=
  "A splice with the result already installed or a valid cut and enough reserved room for the donor"

def recover : Raw.Contract :=
  (rule "VectorSplice.finish" (ready ++ " and a word count of displaced elements")
    "Returns the installed vector or inserts the replacement at the cut in order"
    "Retains the whole splice when displaced elements remain"
    "Frees the unused backing on success without requesting storage" "result length"
    VectorSplice.finish VectorSplice.Finish.read?).forward
    {width:=2} (by
      intro r
      change Forward.fits {width:=2} (VectorSplice.finish r)
      simp only [VectorSplice.finish]
      split <;> rfl)

def settle : Raw.Contract :=
  (rule "VectorSplice.close" (ready ++ ", with disposable elements")
    "Drops the unread displaced elements from the front and returns the same vector as finish"
    "Always succeeds" "Records the releases in order and frees the unused backing"
    "result length plus unread count" VectorSplice.close VectorSplice.Close.read?).forward
    {width:=2,total:=true} (fun _ => rfl)

def registry : Registry
  | "vector_splice",[_] => some start
  | "vector_splice_len",[_] => some count
  | "vector_splice_next",[_] => some (endpoint false)
  | "vector_splice_next_back",[_] => some (endpoint true)
  | "vector_splice_finish_empty",[_] => some recover
  | "vector_splice_close",[_] => some settle
  | _,_ => none

end Vive.Core.Reference.Library.VectorSplice.Methods
