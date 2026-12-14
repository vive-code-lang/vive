-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Forward
import Vive.Core.Reference.Library.VectorSplice.Methods
import Vive.Core.Reference.Library.VectorDrain.Open
import Vive.Core.Reference.Library.VectorDrain.Close
import Vive.Core.Reference.Library.VectorInto.View

/-! Select specifications for arbitrary element types. Drain close is
available for types with ordinary destruction. -/
namespace Vive.Core.Reference.Library.VectorDrain.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

private def bounds := "Retains the original vector and all arguments if the bounds are invalid"
private def kept := "Preserves capacity, order outside the interval and memory"

def reverse : Raw.Contract :=
  (rule "Rearrange.reverse" "A vector with a word length and two arbitrary word bounds"
    "Reverses the half-open interval [first,end)" bounds kept "interval width"
    Rearrange.reverse Rearrange.Reverse.certify?).forward
    {width:=3} (fun _ => rfl)

def rotate : Raw.Contract :=
  (rule "Rearrange.rotate" "A vector with a word length and three arbitrary word bounds"
    "Exchanges [first,middle) and [middle,end), preserving order within both" bounds kept "interval width"
    Rearrange.rotate Rearrange.Rotate.certify?).forward
    {width:=4} (fun _ => rfl)

def start : Raw.Contract :=
  (rule "VectorDrain.begin_" "A vector with a word length and two arbitrary word bounds"
    "Moves [first,end) into the unread interval and keeps the prefix followed by the suffix"
    bounds kept "elements from first to vector end" VectorDrain.begin_ VectorDrain.begin?).forward
    {width:=4} (by
      intro r
      change Forward.fits {width:=4} (VectorDrain.begin_ r)
      simp only [VectorDrain.begin_]
      split <;> rfl)

def endpoint (back : Bool) : Raw.Contract :=
  let side := if back then "last" else "first"
  (rule "VectorDrain.pop" "A drain with kept and unread elements"
    ("Transfers the " ++ side ++ " unread resident to the caller")
    "An exhausted drain retains its state and leaves the item slot vacant"
    "Preserves the other residents, capacity and memory" "constant"
    (VectorDrain.pop back) (VectorInto.Query.pop back).certify?).forward
    {width:=2} (fun _ => rfl)

def count : Raw.Contract :=
  (rule "VectorDrain.length" "A reference to a drain"
    "Returns the count of unread residents as a word" "Always succeeds"
    "Preserves the reference and memory" "constant" VectorDrain.length VectorInto.Query.length.certify?).forward
    {width:=2,total:=true} (fun _ => rfl)

def view : Raw.Contract :=
  (rule "VectorDrain.slice" "A shared drain reference"
    "Lends the unread residents in order" "Always succeeds"
    "Preserves the reference and memory" "constant" VectorDrain.slice VectorInto.view?).forward
    {width:=2,total:=true} (fun _ => rfl)

def recover : Raw.Contract :=
  (rule "VectorDrain.finish" "A drain with a word count"
    "Consumes the empty drain and returns the kept residents in order"
    "Retains the drain if any unread residents remain" "Preserves capacity and memory" "constant"
    VectorDrain.finish VectorDrain.finish?).forward
    {width:=2} (by
      intro r
      change Forward.fits {width:=2} (VectorDrain.finish r)
      simp only [VectorDrain.finish]
      split <;> rfl)

def dispose : Raw.Contract :=
  (rule "VectorDrain.close" "A drain of disposable elements"
    "Releases each unread resident from front to back and returns the kept residents"
    "Always succeeds" "Preserves capacity and records the ordered effects of element destruction" "unread residents"
    VectorDrain.close VectorDrain.close?).forward
    {width:=2,total:=true} (fun _ => rfl)

def discard : Raw.Contract :=
  (rule "VectorDrain.discardAll" "A drain of disposable elements"
    "Releases unread residents from the front, then drops the survivors and their backing"
    "Always succeeds" "Consumes the drain and records the ordered effects of destruction" "unread residents"
    VectorDrain.discardAll VectorDrain.discard?).forward
    {width:=1,total:=true} (fun _ => rfl)

def registry : Registry
  | "vector_reverse",[_] => some reverse
  | "vector_rotate",[_] => some rotate
  | "vector_drain",[_] => some start
  | "vector_drain_next",[_] => some (endpoint false)
  | "vector_drain_next_back",[_] => some (endpoint true)
  | "vector_drain_len",[_] => some count
  | "vector_drain_slice",[_] => some view
  | "vector_drain_finish_empty",[_] => some recover
  | "vector_drain_discard",[_] => some discard
  | "vector_drain_close",[_] => some dispose
  | name,types => VectorSplice.Methods.registry name types

end Vive.Core.Reference.Library.VectorDrain.Methods
