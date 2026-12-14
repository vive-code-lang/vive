-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Forward
import Vive.Core.Reference.Library.VectorInto.Recover
import Vive.Core.Reference.Library.VectorInto.Release
import Vive.Core.Reference.Library.VectorInto.View

/-! Independently specified calls to a vector's consuming iterator. -/
namespace Vive.Core.Reference.Library.VectorInto.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

def start : Raw.Contract :=
  (rule "VectorInto.begin_" "A buffer of arbitrary initialized values"
    "Wraps the whole sequence as unread in its initial order" "Always succeeds"
    "Consumes the buffer and retains its capacity and memory" "constant"
    VectorInto.begin_ VectorInto.begin?).forward
    {width:=2,total:=true} (fun _ => rfl)

def endpoint (back : Bool) : Raw.Contract :=
  let side := if back then "last" else "first"
  (rule "VectorInto.Query.pop" "A live iterator whose cursor has a kept prefix and an unread interval"
    ("Transfers the " ++ side ++ " unread item and removes it from that interval")
    "An exhausted iterator retains its state and leaves the result vacant"
    "Preserves the kept prefix, capacity and memory" "constant"
    (VectorInto.Query.pop back).call (VectorInto.Query.pop back).certify?).forward
    {width:=2} (fun _ => rfl)

def length : Raw.Contract :=
  (rule "VectorInto.Query.length" "A shared view of a live iterator"
    "Returns the unread count as a word" "Always succeeds"
    "Retains the iterator reference and memory" "constant"
    VectorInto.Query.length.call VectorInto.Query.length.certify?).forward
    {width:=2,total:=true} (fun _ => rfl)

def borrowed : Raw.Contract :=
  (rule "VectorInto.slice" "A shared iterator reference"
    "Borrows exactly the unread sequence in order" "Always succeeds"
    "Retains the iterator reference and memory" "constant"
    VectorInto.slice VectorInto.view?).forward
    {width:=2,total:=true} (fun _ => rfl)

def recover : Raw.Contract :=
  (rule "VectorInto.remaining" "An iterator with arbitrary kept and unread elements"
    "Returns the kept prefix followed by the unread suffix through the selected finish worker"
    "Always succeeds" "Consumes the iterator and preserves the capacity and memory" "unread elements"
    VectorInto.remaining VectorInto.recover?).forward
    {width:=2,total:=true} (fun _ => rfl)

def finalize : Raw.Contract :=
  (rule "VectorInto.release" "A consuming iterator with an empty kept prefix and a representable unread count"
    "Releases the buffer when the unread interval is empty"
    "Returns the original iterator if any element is unread"
    "On success refunds the capacity and consumes the iterator" "constant"
    VectorInto.release VectorInto.release?).forward
    {width:=1} (by
      intro r
      change Forward.fits {width:=1} (VectorInto.release r)
      simp only [VectorInto.release]
      split <;> rfl)

def registry : Registry
  | "vector_into_iter",[_] => some start
  | "vector_into_next",[_] => some (endpoint false)
  | "vector_into_next_back",[_] => some (endpoint true)
  | "vector_into_len",[_] => some length
  | "vector_into_slice",[_] => some borrowed
  | "vector_into_remaining",[_] => some recover
  | "vector_into_release_empty",[_] => some finalize
  | _,_ => none

end Vive.Core.Reference.Library.VectorInto.Methods
