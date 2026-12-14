-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Lending
import Vive.Core.Reference.Library.SetScan.Reader
import Vive.Core.Reference.Library.SetScan.Owning
import Vive.Core.Reference.Library.OwnerSet.Erase
import Vive.Core.Reference.Library.OwnerSet.Resize
import Vive.Core.Reference.Library.OwnerSet.Write
import Vive.Core.Reference.Library.OwnerSet.Relation
import Vive.Core.Reference.Library.PackedKey.Equal
import Vive.Core.Reference.Library.ContentKey.Profile
import Vive.Core.Reference.Library.SetInto.Methods
import Vive.Core.Reference.Library.WordSet.Relation.Reader
import Vive.Core.Reference.Library.WordSet.Algebra.Reader
import Vive.Core.Reference.Library.WordSet.Filter.Reader
import Vive.Core.Reference.Library.WordSet.Init.Reader
import Vive.Core.Reference.Library.WordSet.Clear.Reader
import Vive.Core.Reference.Library.WordSet.Shrink.Reader
import Vive.Core.Reference.Library.WordSet.Write.Replace

/-! Hash-set operations and generic iterators on their raw slot frames. -/
namespace Vive.Core.Reference.Library.WordSet.Methods
open Adapter Adapter.Raw
open ContentKey (Shape)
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
private def profile : Shape → String
  | .word => model
  | .owner => owners
  | .structured input => input++". Valid bucket and free-list links, with 3×capacity<2^64"
private def moveWork (keys : Shape) :=
  if keys.structural then "high water mark + total resident key length" else "slots below high water mark"
private def writeWork (keys : Shape) :=
  if keys.structural then "maximum query or rehash work" else moveWork .word
private def noSpace := "Refuses unrepresentable growth or denied allocation, retaining all inputs"

/-- Select a method before reading the key layout or instantiating its proof. -/
private abbrev Method := Shape → ∀ (K : Type) [Key K] [QueryKey K] [DecidableEq K]
  [Hash.Select K] [Find.Compare K] [Relation.Laws K], Contract

private def shrink (fit : Bool) : Method := fun keys K =>
  rule (raw++"Shrink.spec") (profile keys++". Capacity is zero or a power of two of at least four")
  (if fit then "Chooses the least legal capacity for all residents" else
    "Keeps capacity if the floor is at least the current capacity. Otherwise chooses the least legal capacity for the residents and floor")
  "Refuses denied allocation, keeping the original set"
  "Preserves resident order and records exact allocation and release effects"
  (moveWork keys)
  (Shrink.spec (K:=K) (fit:=fit)) (fun p => (Shrink.paths (K:=K) p fit).certify?)

private def read (roles : List Vive.Core.Slot) (kind : Read.Query) : Method := fun keys K =>
  let missing := "Refuses an absent key"
  let always := "Always succeeds"
  let shared := "Retains all inputs and memory"
  let edit := "Retains the query, capacity and other residents. The slot becomes reusable. A miss keeps the original set"
  let (success,refusal,frame) := match kind with
    | .len => ("Returns the number of resident keys",always,shared)
    | .cap => ("Returns the sparse capacity",always,shared)
    | .drop => ("Releases the set",always,"Releases the directory identity and four words of capacity per slot")
    | .contains => ("Returns 1 iff the query matches a resident",always,shared)
    | .get => ("Borrows the resident matching the query",missing,shared)
    | .take => ("Transfers the matching resident without changing memory",missing,edit)
    | .erase => ("Removes and releases the matching resident",missing,edit)
  let work := if keys.structural then "query length + (1 + query length) × skipped residents" else "skipped residents"
  let layout := match kind with
    | .len | .cap => loans? roles 2 [0]
    | .contains | .get => loans? roles 3 [0,1]
    | .take => loans? roles 3 [1]
    | .erase => loans? roles 2 [1]
    | _ => none
  observe layout ⟨raw++"Read.spec",profile keys,success,refusal,frame,work⟩ (Read.spec (K:=K) kind)
    (fun p => (Read.paths p _ (Read.pattern kind) (Read.meaning kind)).family)

private def reserve : Method := fun keys K =>
  project ⟨raw++"Write.spec",profile keys,
      "Reserves capacity for the live count plus the increment, retaining all residents in order",
      noSpace,"Retains the additional count and records exact allocation effects",moveWork keys⟩
    (scalar 2) (Write.spec (K:=K) false false) (fun p => Write.paths (K:=K) p false false)

private def insert (attempt : Bool) : Method := fun keys K =>
  let layout := if attempt then {scalar 2 false [1] with status := .tag (.output 3) 1} else scalar 2 true [1]
  let success := if attempt then "Stores a fresh key" else "Returns 1 on insertion. A duplicate releases the offer and returns 0"
  let refusal := if attempt then "Refuses duplicate keys or failed growth, retaining the set and key" else noSpace
  project ⟨raw++"Write.spec",profile keys,success,refusal,
      "Consumes the offer on success. Keeps an existing resident. Reuses the first hole before growing. Records exact allocation effects",
      writeWork keys⟩ layout (Write.spec (K:=K) true (!attempt)) (fun p => Write.paths (K:=K) p true (!attempt))

private def replace : Method := fun keys K =>
  rule (raw++"Write.Replace.spec") (profile keys)
    "Returns Some of the displaced resident on a hit, or None when inserting a fresh key"
    noSpace "A hit stores the offered key in the same slot, preserving the directory, other keys and memory"
    (writeWork keys) (Write.Replace.spec (K:=K)) (Write.Replace.certify? (K:=K))

private def relation (q : Relation.Query) : Method := fun keys K =>
  let condition := match q with
    | .subset => "every left resident belongs to the right set"
    | .superset => "every right resident belongs to the left set"
    | .disjoint => "the sets have no common resident"
  rule (raw++"Relation.spec") (if keys.structural then "Two shared sets compared by key contents. "++profile keys else "Two shared word sets, each with "++invariant)
    ("Returns 1 if "++condition++", and 0 otherwise") "Always succeeds"
    "Retains both sets and memory" "maximum high water mark + total query work for the smaller set"
    (Relation.spec (K:=K) q) (Relation.certify? (K:=K) q)

private def nextAlgebra : Method := fun keys K =>
  rule (raw++"Algebra.Walk.spec") ("Both sets satisfy the key profile. "++profile keys++
    ". The active position is at most the high water mark")
    "Visits the first remaining key of the requested operation. Only the left input supplies a shared key"
    "On exhaustion returns the iterator past the last slot of its final pass"
    "Keeps both inputs except for the resident held by the visit. Closing restores it. Preserves memory"
    "cursor steps + scanned slots + membership work"
    (Algebra.Walk.spec (K:=K)) (Algebra.Walk.certify? (K:=K))

private def keyed (roles : List Vive.Core.Slot) : String → Option Method
  | "set_algebra_next" => some nextAlgebra
  | "set_get" => some (read roles .get)
  | "set_contains" => some (read roles .contains)
  | "set_take" => some (read roles .take)
  | "set_erase" => some (read roles .erase)
  | "set_try_insert" => some (insert true)
  | "set_insert_if_absent" => some (insert false)
  | "set_replace" => some replace
  | "set_reserve" => some reserve
  | "set_shrink_to" => some (shrink false)
  | "set_is_subset" => some (relation .subset)
  | "set_is_superset" => some (relation .superset)
  | "set_is_disjoint" => some (relation .disjoint)
  | "set_shrink_to_fit" => some (shrink true)
  | _ => none

private def algebraFrame := "Retains both complete sets and memory"
private def startAlgebra (k : Algebra.Mode) :=
  rule (raw++"Algebra.Edge.start") "Two sets with a word-sized high water mark"
    "Starts the requested operation at slot zero in the left set"
    "Always succeeds" algebraFrame "constant" (Algebra.Edge.start k) (Algebra.Edge.start? k)
private def endAlgebra :=
  rule (raw++"Algebra.Edge.close") "An iterator with its inputs reversed only during the right-only pass"
    "Returns both sets in their original argument order even on early close"
    "Always succeeds" algebraFrame "constant" Algebra.Edge.close Algebra.Edge.close?
private def endVisit :=
  rule (raw++"Algebra.Edge.resume") "An algebra visit holding the selected resident and its vacant slot"
    "Restores the resident and advances past its slot without changing the pass"
    "Always succeeds" algebraFrame "constant" Algebra.Edge.resume Algebra.Edge.resume?

private def slotModel := "A set whose sparse count is the number of residents below a word-sized high water mark"
private def cursor (init : Bool) :=
  rule "Vive.Core.Reference.Library.SetScan.Owning.edge" slotModel
    (if init then "Starts a slot cursor at zero" else "Returns the complete set even on early close")
    "Always succeeds" "Preserves the backing, every resident and memory" "constant"
    (SetScan.Owning.edge init) (SetScan.Owning.edge? init)
private def visit :=
  rule "Vive.Core.Reference.Library.SetScan.Owning.step" (slotModel++" and a word cursor")
    "Moves the first remaining resident into a visit, leaving its original slot vacant"
    "On exhaustion returns the cursor at max(cursor, top)"
    "Advances past the visited slot, preserving all other slots, the directory and memory"
    "slots through the first remaining key or the end" SetScan.Owning.step SetScan.Walk.visit?
private def resume :=
  rule "Vive.Core.Reference.Library.SetScan.Owning.resume" "A visit from a successful slot cursor step"
    "Restores the original resident in its own slot and returns the advanced cursor"
    "Always succeeds" "Restores the complete set and preserves memory" "constant"
    SetScan.Owning.resume SetScan.Owning.resume?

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

private def filterModel := "A set with "++invariant
private def filterCursor := filterModel++". The predecessor follows the kept prefix of the current bucket"
private def filterEdge (init : Bool) :=
  rule (raw++"Filter.Edge.spec") (if init then filterModel else filterCursor)
    (if init then "Opens a scan over every resident exactly once" else "Returns the set with every unvisited key intact")
    "Always succeeds" "Preserves all residents, allocations and memory" "constant"
    (Filter.Edge.spec (K:=Filter.Member) init) (fun p => (Filter.Edge.paths (K:=Filter.Member) init p).certify?)
private def filterNext :=
  rule (raw++"Filter.Next.spec") filterCursor
    "Returns a probe for the first unvisited key in bucket and chain order"
    "On exhaustion returns the scan past the last bucket"
    "Preserves the set and memory" "bucket heads advanced"
    (Filter.Next.spec (K:=Filter.Member)) (Filter.Next.certify? (K:=Filter.Member))
private def filterProbe (op : SetProbe.Take.Action) :=
  let success := match op with
    | .item => "Borrows the actual resident and retains the probe"
    | .keep => "Returns the scan after the current key, retaining it"
    | .take => "Transfers the resident, recycles its slot and returns the scan at the same predecessor"
  rule (raw++"Filter.Probe.spec") (filterCursor++". The probe selects the first unread link")
    success "Always succeeds" "Preserves other residents, unread order and memory" "constant"
    (Filter.Probe.spec (K:=Filter.Member) op) (Filter.Probe.certify? (K:=Filter.Member) op)

def get (p : Option Checked) (roles : List Vive.Core.Slot) : Registry
  | "set_union",[_] => some (startAlgebra .union)
  | "set_intersection",[_] => some (startAlgebra .intersection)
  | "set_difference",[_] => some (startAlgebra .difference)
  | "set_symmetric_difference",[_] => some (startAlgebra .symmetric)
  | "set_algebra_close",[_] => some endAlgebra
  | "set_algebra_visit_close",[_] => some endVisit
  | "set_cursor",[_] => some (cursor true)
  | "set_cursor_next",[_] => some visit
  | "set_visit_close",[_] => some resume
  | "set_cursor_close",[_] => some (cursor false)
  | "set_filter",[_] => some (filterEdge true)
  | "set_filter_next",[_] => some filterNext
  | "set_filter_item",[_] => some (filterProbe .item)
  | "set_filter_keep",[_] => some (filterProbe .keep)
  | "set_filter_take",[_] => some (filterProbe .take)
  | "set_filter_close",[_] => some (filterEdge false)
  | "set_scan_next",[_] => some (scan .seek)
  | "set_iter",[_] => some (scan .iter)
  | "set_iter_len",[_] => some (scan .remaining)
  | "set_iter_next",[_] => some (scan .next)
  | "set_into_iter",[_] => some (SetInto.Methods.into .start)
  | "set_into_next",[_] => some (SetInto.Methods.into .next)
  | "set_into_len",[_] => some (SetInto.Methods.into .len roles)
  | "set_into_release_empty",[_] => some (SetInto.Methods.into .empty)
  | "set_drain",[_] => some (SetInto.Methods.into .drain)
  | "set_drain_next",[_] => some (SetInto.Methods.into .drainNext)
  | "set_drain_len",[_] => some (SetInto.Methods.into .drainLen roles)
  | "set_drain_finish_empty",[_] => some SetInto.Methods.finish
  | "set_drain_close",[_] => some SetInto.Methods.close
  | "set_into_discard",[_] => some (SetInto.Methods.discard false)
  | "set_drain_discard",[_] => some (SetInto.Methods.discard true)
  | "set_init",[_] => some init
  | "set_clear",[.word] => some clear
  | "set_is_empty",[.word] => some (observe (loans? roles 2 [0])
      ⟨raw++"Clear.isEmpty",model,"Returns 1 exactly when there are no residents",
        "Always succeeds","Retains the shared set and memory","constant"⟩
      Clear.isEmpty (fun p => (Clear.emptyPaths p).family))
  | "set_len",[.word] => some (read roles .len .word UInt64)
  | "set_capacity",[.word] => some (read roles .cap .word UInt64)
  | "set_drop",[.word] => some (read roles .drop .word UInt64)
  | "set_clear",[_] => some SetInto.Methods.clear
  | "set_len",[_] => some (SetInto.Methods.into .setLen roles)
  | "set_capacity",[_] => some (SetInto.Methods.into .capacity roles)
  | "set_is_empty",[_] => some (SetInto.Methods.into .isEmpty roles)
  | "set_drop",[_] => some (SetInto.Methods.into .dropSet)
  | name,[ty] => do
    let method ← keyed roles name
    match ty with
    | .word => return method .word UInt64
    | .owner => return method .owner OwnerKey.Key
    | _ => ContentKey.structural p ty (fun d shape =>
      let _ := OwnerSet.laws d.zero
      some (method shape d.Key))
  | _,_ => none

end Vive.Core.Reference.Library.WordSet.Methods
