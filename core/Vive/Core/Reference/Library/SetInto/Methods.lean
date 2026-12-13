-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Close
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.SetInto.Methods
open Adapter.Raw
private def row := "A sparse row with correct resident count and capacity below 2^64"
private def cursor := row++" and a cursor up to capacity. Every slot before the cursor is empty"
private def drain := cursor++". The matching directory and mask satisfy 3×capacity<2^64. Heads were already zero if opened empty"
private def raw := "Vive.Core.Reference.Library.SetInto."

def into (kind : Query) : Contract :=
  let (input,success,refusal,frame,unit) := match kind with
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
  rule (raw++"spec") input success refusal frame unit (spec kind) (certify? kind)

variable [DecidableEq Instr]
private def recovered := "Consumes the drain and returns an empty set with both allocations. "++
  "The high-water mark, free list and every bucket head are zero"
def finish := rule (raw++"Drain.finish") drain recovered
  "Refuses if any key remains, retaining the drain" "Preserves memory"
  "slot capacity" Drain.finish Finish.certify?
def close := rule (raw++"Drain.close") drain recovered "Always succeeds"
  "Releases every remaining key in physical order"
  "slot capacity + remaining residents + slots at or after the cursor" Drain.close Close.certify?

end Vive.Core.Reference.Library.SetInto.Methods
