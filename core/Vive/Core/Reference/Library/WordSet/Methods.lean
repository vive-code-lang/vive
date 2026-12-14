-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.SetScan.Reader
import Vive.Core.Reference.Library.OwnerSet.Borrow
import Vive.Core.Reference.Library.OwnerSet.Resize
import Vive.Core.Reference.Library.SetInto.Methods
import Vive.Core.Reference.Library.WordSet.Relation.Reader
import Vive.Core.Reference.Library.WordSet.Init.Reader
import Vive.Core.Reference.Library.WordSet.Clear.Reader
import Vive.Core.Reference.Library.WordSet.Shrink.Reader
import Vive.Core.Reference.Library.WordSet.Write.Replace

/-! Hash-set operations and generic iterators on their raw slot frames. -/
namespace Vive.Core.Reference.Library.WordSet.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

private def invariant := "distinct residents, valid bucket and free-list links, and 3×capacity<2^64"
def model := "A consistent word set with "++invariant
private def owners := "Distinct owner contents and word-sized key lengths. Valid bucket and free-list links, with 3×capacity<2^64"
private def raw := "Vive.Core.Reference.Library.WordSet."
def init := rule (raw++"Init.spec") "A word reserve"
  "Returns an empty set at the least legal width covering the request"
  "Refuses an oversize or denied request. Any partially acquired sparse backing is released"
  "Retains the reserve word. Records both requests when needed and the acquired owner identity"
  "constant" WordSet.Init.spec WordSet.Init.certify?
def clear := rule (raw++"Clear.spec") model "Removes all residents and resets the high water mark"
  "Always succeeds" "Preserves capacity, both allocations and memory" "slot capacity"
  WordSet.Clear.spec WordSet.Clear.certify?
private def write (insert : Bool) (layout : Adapter.Layout) (success refusal frame : String) :=
  project ⟨raw++"Write.spec",model,success,refusal,frame,"slots below high water mark"⟩
    layout (WordSet.Write.spec insert) (fun p => WordSet.Write.paths p insert)

private def noSpace := "Refuses unrepresentable growth or denied allocation, retaining the set and scalar"
private def offered := "Consumes the word on success. Reuses the first hole before growing. Records exact allocation effects"

def reserve := write false (scalar 2)
  "Reserves capacity for the live count plus the increment, retaining all residents in order"
  noSpace "Retains the additional count and records exact allocation effects"
private def shrink (K : Type) [Key K] [Hash.Select K] (structural fit : Bool) :=
  rule (raw++"Shrink.spec") ((if structural then owners else model)++". Capacity is zero or a power of two of at least four")
  (if fit then "Chooses the least legal capacity for all residents" else
    "Keeps capacity if the floor is at least the current capacity. Otherwise chooses the least legal capacity for the residents and floor")
  "Refuses denied allocation, keeping the original set"
  "Preserves resident order and records exact allocation and release effects"
  (if structural then "high water mark + total resident key length" else "slots below high water mark")
  (Shrink.spec (K:=K) (fit:=fit)) (fun p => (Shrink.paths (K:=K) p fit).certify?)
def insert := write true (scalar 2 true [1])
  "Returns 1 on insertion and 0 on a duplicate" noSpace offered
def tryInsert := write true {scalar 2 false [1] with status := .tag (.output 3) 1}
  "Stores a fresh key" "Refuses duplicate keys or failed growth, retaining the set and key" offered

def replace := rule (raw++"Write.Replace.spec") model
  "Returns Some of the displaced resident on a hit, or None when inserting a fresh key"
  noSpace "Consumes the offer on success. A hit preserves the directory, row, capacity and memory"
  "slots below high water mark" WordSet.Write.Replace.spec WordSet.Write.Replace.certify?

def read (q : WordSet.Read.Query) (success : String) :=
  let refusal := match q with
    | .erase | .take | .get => "An absent key refuses with the set and query retained"
    | _ => "Always succeeds"
  let frame := match q with
    | .erase | .take => "Retains the query, other residents, capacity and memory. The hole becomes reusable"
    | .drop => "Consumes the set, releases its directory identity, and relinquishes four words of capacity per slot"
    | _ => "Retains all inputs and memory"
  rule (raw++"Read.spec") model success refusal frame "slots below high water mark"
    (WordSet.Read.spec q) (WordSet.Read.certify? q)
private def lookup (kind : OwnerSet.Borrow.Query) :=
  let missing := "Refuses an absent key"
  let shared := "Retains all inputs and memory"
  let edit := "Retains the query, capacity and other residents. The slot becomes reusable. A miss keeps the original set"
  let (success,refusal,frame) := match kind with
    | .has => ("Returns 1 iff the query matches a resident","Always succeeds",shared)
    | .get => ("Borrows the resident matching the query",missing,shared)
    | .take => ("Transfers the matching resident without changing memory",missing,edit)
    | .erase => ("Removes and releases the matching resident",missing,edit)
  rule "Vive.Core.Reference.Library.OwnerSet.Borrow.spec"
    owners
    success refusal frame "query length + (1 + query length) × skipped residents"
    (OwnerSet.Borrow.spec kind) (OwnerSet.Borrow.certify? kind)
def relation (q : Relation.Query) :=
  let condition := match q with
    | .subset => "every left resident belongs to the right set"
    | .superset => "every right resident belongs to the left set"
    | .disjoint => "the sets have no common resident"
  rule (raw++"Relation.spec") ("Two shared word sets, each with "++invariant)
    ("Returns 1 if "++condition++", and 0 otherwise") "Always succeeds"
    "Retains both sets and memory" "max(left.top, right.top) × (1 + min(left.len, right.len))"
    (Relation.spec q) (Relation.certify? q)

private def scan (q : SetScan.Query) : Contract :=
  let input := "A shared hash set whose sparse count is the number of residents below its high-water mark"
  let suffix := ". The iterator's remaining count equals the number of residents at or after its cursor"
  let (requirement,success,refusal) := match q with
    | .seek => (input++", with any word cursor",
        "Borrows the first resident at or after the cursor and advances past that slot",
        "On exhaustion returns no key and advances the cursor to max(cursor, top)")
    | .iter => (input,"Returns an iterator at slot zero with the full resident count","Always succeeds")
    | .remaining => (input++suffix,"Returns the remaining count and retains the iterator","Always succeeds")
    | .next => (input++suffix,
        "Borrows the first remaining resident and advances past it with one fewer key left",
        "On exhaustion returns no key and retains the iterator")
  rule "Vive.Core.Reference.Library.SetScan.operation" requirement success refusal
    "Retains the set, every resident and memory" "slots through the first remaining key or the end"
    (SetScan.operation q) (SetScan.certify? q)

def get : Registry
  | "set_scan_next",[_] => some (scan .seek)
  | "set_iter",[_] => some (scan .iter)
  | "set_iter_len",[_] => some (scan .remaining)
  | "set_iter_next",[_] => some (scan .next)
  | "set_into_iter",[_] => some (SetInto.Methods.into .start)
  | "set_into_next",[_] => some (SetInto.Methods.into .next)
  | "set_into_len",[_] => some (SetInto.Methods.into .len)
  | "set_into_release_empty",[_] => some (SetInto.Methods.into .empty)
  | "set_drain",[_] => some (SetInto.Methods.into .drain)
  | "set_drain_next",[_] => some (SetInto.Methods.into .drainNext)
  | "set_drain_len",[_] => some (SetInto.Methods.into .drainLen)
  | "set_drain_finish_empty",[_] => some SetInto.Methods.finish
  | "set_drain_close",[_] => some SetInto.Methods.close
  | "set_into_discard",[_] => some (SetInto.Methods.discard false)
  | "set_drain_discard",[_] => some (SetInto.Methods.discard true)
  | "set_init",[_] => some init
  | "set_clear",[.word] => some clear
  | "set_try_insert",[.word] => some tryInsert
  | "set_insert_if_absent",[.word] => some insert
  | "set_replace",[.word] => some replace
  | "set_reserve",[.word] => some reserve
  | "set_shrink_to",[.word] => some (shrink UInt64 false false)
  | "set_shrink_to",[.owner] => some (shrink OwnerKey.Key true false)
  | "set_shrink_to_fit",[.word] => some (shrink UInt64 false true)
  | "set_shrink_to_fit",[.owner] => some (shrink OwnerKey.Key true true)
  | "set_is_empty",[.word] => some (rule (raw++"Clear.isEmpty") model
      "Returns 1 exactly when there are no residents" "Always succeeds" "Retains the shared set and memory"
      "constant" Clear.isEmpty Clear.isEmpty?)
  | "set_len",[.word] => some (read .len "Returns the number of resident keys")
  | "set_capacity",[.word] => some (read .cap "Returns the sparse capacity")
  | "set_drop",[.word] => some (read .drop "Releases the set")
  | "set_is_subset",[.word] => some (relation .subset)
  | "set_is_superset",[.word] => some (relation .superset)
  | "set_is_disjoint",[.word] => some (relation .disjoint)
  | "set_contains",[.word] => some (read .contains "Returns 1 iff the key is present")
  | "set_get",[.word] => some (read .get "Borrows the resident matching the query")
  | "set_take",[.word] => some (read .take "Removes and returns the exact resident")
  | "set_erase",[.word] => some (read .erase "Removes the resident matching the borrowed key")
  | "set_get",[.owner] => some (lookup .get)
  | "set_contains",[.owner] => some (lookup .has)
  | "set_take",[.owner] => some (lookup .take)
  | "set_erase",[.owner] => some (lookup .erase)
  | "set_clear",[_] => some SetInto.Methods.clear
  | "set_len",[_] => some (SetInto.Methods.into .setLen)
  | "set_capacity",[_] => some (SetInto.Methods.into .capacity)
  | "set_is_empty",[_] => some (SetInto.Methods.into .isEmpty)
  | "set_drop",[_] => some (SetInto.Methods.into .dropSet)
  | _,_ => none

end Vive.Core.Reference.Library.WordSet.Methods
