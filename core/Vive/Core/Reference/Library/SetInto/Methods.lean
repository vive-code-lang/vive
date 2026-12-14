-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Close
import Vive.Core.Reference.Library.SetInto.Discard
import Vive.Core.Reference.Library.Adapter.Lending

namespace Vive.Core.Reference.Library.SetInto.Methods
open Adapter.Raw
private def row := "A sparse row with correct resident count and capacity below 2^64"
private def cursor := row++" and a cursor up to capacity. Every slot before the cursor is empty"
private def drain := cursor++". The matching directory and mask satisfy 3×capacity<2^64. Heads were already zero if opened empty"
private def raw := "Vive.Core.Reference.Library.SetInto."

def into (kind : Query) (roles : List Vive.Core.Slot := []) : Contract :=
  let read (result : String) := (row,result,"Always succeeds","Retains the set, every resident and memory","constant")
  let (input,success,refusal,frame,unit) := match kind with
    | .setLen => read "Returns the resident count"
    | .capacity => read "Returns the number of allocated slots"
    | .isEmpty => read "Returns one exactly when no residents remain"
    | .dropSet => (row,"Consumes the set","Always succeeds",
        "Releases the directory, backing and all residents in reverse slot order","constant")
    | .start => (row,"Opens the key iterator at slot zero","Always succeeds",
        "Consumes the set and releases its directory. Retains the entire sparse row","constant")
    | .drain => (row,"Opens a drain at slot zero and records the original resident count",
        "Always succeeds","Consumes the set. Retains the sparse row, directory, mask and memory","constant")
    | .next | .drainNext => (cursor,"Transfers the first remaining key and advances just past its slot",
        "Exhaustion retains the iterator and returns no key",
        "Clears the yielded slot. Preserves every other slot, metadata and memory",
        "slots through the first remaining resident, or zero on exhaustion")
    | .len | .drainLen => (cursor,"Returns the number of remaining keys","Always succeeds",
        "Retains the iterator and memory","constant")
    | .empty => (cursor,"Consumes the empty iterator and releases its backing",
        "Refuses if any key remains, retaining the iterator and memory",
        "Removes the backing capacity from held memory on success","constant")
  observe (loans? roles 2 [0]) ⟨raw++"spec",input,success,refusal,frame,unit⟩
    (spec kind) (fun p => (paths kind p).family)

variable [DecidableEq Instr]
def clear := rule (raw++"Drain.clear") (row++". The mask and directory match the capacity, and 3×capacity<2^64")
  "Releases every resident in ascending slot order and resets the high water mark and free list" "Always succeeds"
  "Retains both allocations. Clears the directory heads when there were residents" "slot capacity"
  Drain.clear Finish.clear?

private def recovered := "Consumes the drain and returns an empty set with both allocations. "++
  "The high-water mark, free list and every bucket head are zero"
def finish := rule (raw++"Drain.finish") drain recovered
  "Refuses if any key remains, retaining the drain" "Preserves memory"
  "slot capacity" Drain.finish Finish.certify?
def close := rule (raw++"Drain.close") drain recovered "Always succeeds"
  "Releases every remaining key in physical order"
  "slot capacity + remaining residents + slots at or after the cursor" Drain.close Close.certify?

def discard (drain : Bool) := rule (raw++"Discard.spec") cursor
  "Releases each unread key in ascending slot order" "Always succeeds"
  (if drain then "Releases the backing and then the directory" else "Releases the backing")
  "remaining residents + slots at or after the cursor" (Discard.spec drain) (Discard.certify? drain)

end Vive.Core.Reference.Library.SetInto.Methods
