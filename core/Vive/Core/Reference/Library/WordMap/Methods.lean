-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Seek
import Vive.Core.Reference.Library.MapScan.Shared
import Vive.Core.Reference.Library.MapInto.Methods
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.WordMap.Borrow
import Vive.Core.Reference.Library.OwnerMap.Borrow
import Vive.Core.Reference.Library.OwnerMap.Resize
import Vive.Core.Reference.Library.WordMap.Physical
import Vive.Core.Reference.Library.WordMap.Size.Read
import Vive.Core.Reference.Library.WordMap.Init.Read
import Vive.Core.Reference.Library.WordMap.Write.Read
import Vive.Core.Reference.Library.WordMap.Remove.Read
import Vive.Core.Reference.Library.MapEntry
import Vive.Core.Reference.Library.WordMap.Entry

/-! Raw word map lifecycle, hash lookup, mutation and iteration.
    Shared queries and returned keys retain their physical loans. -/
namespace Vive.Core.Reference.Library.WordMap.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

private def valid := "Distinct word keys and word values in a table with legal width, bounded load and reachable entries"
private def keyedTable := "Distinct word keys and arbitrary values in a table with legal width, bounded load and reachable entries"
private def always := "Always succeeds"
private def miss := "Refuses an absent key"
private def noSpace := "Refuses unrepresentable capacity or denied allocation"
private def resize := "Preserves the pairs and input words, with exact allocation and release effects"
private def model (name success refusal frame unit : String) (input := valid) : Meaning :=
  ⟨"Vive.Core.Reference.Library.WordMap."++name,input,success,refusal,frame,unit⟩

def init := project (model "Init.spec" "Creates an empty table at the least legal width with sufficient usable capacity"
  noSpace "Retains the reserve count and records any allocation request" "constant" "Any reserve word")
  (packed [none,some 0] 1) Init.spec Init.paths

private def ownerTable (words : Bool) :=
  "Owner keys with distinct contents and "++(if words then "word values" else "arbitrary values")++
    " in a table with legal width, bounded load and reachable entries. All key lengths fit in a word"

private def size (K : Type) [KeyForm K] [DecidableEq K] [Home.Select K] (q : Size.Operation) (input : String) :=
  let (result,refusal) := match q with
    | .reserve => ("Ensures room for the length plus the additional count",noSpace)
    | .shrink => ("Attempts to shrink to the minimum while retaining enough space for all pairs","Refuses denied shrink")
    | .fit => ("Attempts to shrink to the smallest layout holding all pairs","Refuses denied shrink")
  project (model "Size.spec" result refusal resize "rehash scan and probe work" input)
    (scalar (if q=Size.Operation.fit then 1 else 2)) (Size.spec (K:=K) (q:=q)) (fun p => Size.paths (K:=K) p q)

private def size? (q : Size.Operation) : Ty → Option Contract
  | .word => some (size UInt64 q keyedTable)
  | .owner => some (size OwnerKey.Key q (ownerTable false))
  | _ => none

def write (q : Write.Operation) (result : String) (refusal := noSpace)
    (layout := scalar 3 (q != .upsert) (if q == .copyOrInsert then [1] else [1,2])) :=
  let frame := if q == .copyOrInsert then
      "Retains the proposal word on both exits. Takes the key on success and retains it on refusal"
    else "Takes the key and proposal on success. Refusal retains both and the original table with exact allocation effects"
  fromFamily (model "Write.spec" result refusal frame "maximum probe or rehash work"
    (if q == .copyOrInsert then valid else keyedTable))
    layout (Write.spec q) (fun p => Write.paths p q)
def remove (pair words : Bool) :=
  let slots := if pair then [0,1,2,3] else [0,1,3]
  let out := slots.map Layout.Place.output
  let layout := Layout.mk (slots.map .input) .original out out
  fromFamily (model "Remove.spec" (if pair then "Removes and returns the stored key and value" else "Removes and returns the value")
    miss "Retains the query, other pairs, capacity and memory. Repairs the probe chain" "table width"
    (if words then valid else keyedTable)) layout (Remove.spec words) (Remove.paths words)

private def select (kind : Entry.Mode) (words : Bool) : Contract :=
  let (result,refusal,frame) := match kind with
    | .existing => ("Returns the occupied ticket and stored value",miss,
        "Retains the borrowed query and memory. A miss retains the original table")
    | .offer => ("Returns an occupied ticket and value on a hit or a vacant ticket on a miss",always,
        "The ticket keeps the table, position, hash and key. Only a hit clears a bucket. Memory is unchanged")
  ⟨model "Entry.spec" result refusal frame "table width" (if words then valid else keyedTable),
    _,Entry.spec kind words,Entry.certify? kind words⟩

private def withdraw : Contract :=
  ⟨model "Entry.remove" "Returns the resident key and repairs the probe chain" always
    "Preserves capacity, every other binding and memory" "table width" ("A ticket selected on a hit. " ++ keyedTable),
    _,Entry.remove,Entry.remove?⟩
private def install : Contract :=
  ⟨model "Entry.Insert.spec" "Inserts the candidate key with the offered value" noSpace
    "On refusal retains the ticket and value. Records exact allocation effects" "maximum probe or rehash work"
    ("A ticket selected on a miss. " ++ keyedTable),_,Entry.Insert.spec,Entry.Insert.certify?⟩

private def entryRule (a : MapEntry.Action) : Contract :=
  let (success,refusal,frame) := match a with
    | .key => ("Lends the key held by the ticket",always,"Retains the shared ticket and memory")
    | .cancel => ("Returns the map and original candidate key",always,"Consumes the ticket and preserves memory")
    | .restore => ("Installs the retained key, cached hash and offered value in the vacant bucket",
      "An occupied or out-of-range position retains the ticket and offered value",
      "All other buckets, the mask and memory are unchanged")
  rule "Vive.Core.Reference.Library.MapEntry.spec"
    "A ticket holding an indexed map with an exact count and width below 2^64, a position, a hash and a key"
    success refusal frame "constant" (MapEntry.spec a) (MapEntry.certify? a)

private def seek : Contract :=
  rule "Vive.Core.Reference.Library.MapScan.spec" "A shared hash map and any word cursor"
    "Borrows both fields of the first occupied bucket at or after the cursor and advances past it"
    "On exhaustion returns no pair and advances the cursor to max(cursor, capacity)"
    "Retains the map, every pair and memory" "constant" MapScan.spec MapScan.certify?

private def iterate (kind : MapScan.Query) : Contract :=
  let initial := "A shared hash map with the resident count of its occupied buckets"
  let input := initial ++ ". The iterator's cached bits and remaining count describe the unvisited suffix"
  let item := match kind with
    | .key => "the key" | .value => "the value" | .bucket => "the bucket" | _ => "both fields"
  let (req,success,failure) := match kind with
    | .new => (initial,"Returns an iterator before the first bucket with the full resident count","Always succeeds")
    | .len => (input,"Returns the remaining count and retains the iterator","Always succeeds")
    | .clone => (input,"Duplicates the iterator at the same position with the same remaining count","Always succeeds")
    | _ => (input,"Borrows "++item++" of the first remaining pair and advances past it with one fewer pair left",
        "On exhaustion returns no loan and retains the iterator")
  rule "Vive.Core.Reference.Library.MapScan.Request.shared" req success failure
    "Retains the map, every pair and memory" "new 64-bucket groups through the next pair"
    (MapScan.Request.shared kind) (MapScan.Shared.certify? kind)

private def ownerMap (kind : OwnerMap.Borrow.Mode) (success refusal frame : String) : Contract :=
  let cost := "query length + skipped buckets + (1 + query length) × earlier equal digests"
  let work := match kind with | .query _ => cost | .remove _ => "max("++cost++", table width)"
  rule "Vive.Core.Reference.Library.OwnerMap.Borrow.spec" (ownerTable kind.copies)
    success refusal frame work (OwnerMap.Borrow.spec kind) (OwnerMap.Borrow.certify? kind)

private def ownerRemove (pair : Bool) :=
  ownerMap (.remove pair)
    (if pair then "Transfers the stored key and value without changing memory"
      else "Releases the stored key and transfers its value")
    miss "Retains the query, other pairs and capacity. Repairs the probe chain. A miss keeps the original map"

private def borrow (kind : Borrow.Query) (owners := false) : Contract :=
  let (success,refusal) := match kind with
    | .has => ("Returns one exactly when the key is present",always)
    | .copy => ("Returns a copy of the resident word",miss)
    | .get => ("Lends the resident value matching the query",miss)
    | .pair => ("Lends the stored key and its matching value",miss)
  let frame := "Retains both inputs, all residents and memory"
  if owners then ownerMap (.query kind) success refusal frame
  else
    rule "Vive.Core.Reference.Library.WordMap.Borrow.spec"
      ((if kind=.copy then valid else keyedTable) ++ ". A shared word query")
      success refusal frame "skipped buckets" (Borrow.spec kind) (Borrow.certify? kind)

def get : Registry
  | "map_occupied_key",[_,_] | "map_vacant_key",[_,_] => some (entryRule .key)
  | "map_vacant_close",[_,_] => some (entryRule .cancel)
  | "map_close",[_,_] => some (entryRule .restore)
  | "map_scan_next",[_,_] => some seek
  | "map_iter",[_,_] | "map_keys",[_,_] | "map_values",[_,_] => some (iterate .new)
  | "map_iter_len",[_,_] | "map_projection_len",[_,_,_] => some (iterate .len)
  | "map_projection_clone",[_,_,_] => some (iterate .clone)
  | "map_iter_next",[_,_] => some (iterate .pair)
  | "map_keys_next",[_,_] => some (iterate .key)
  | "map_values_next",[_,_] => some (iterate .value)
  | "map_open",[.word,v] => some (select .existing (v==.word))
  | "map_entry",[.word,v] => some (select .offer (v==.word))
  | "map_occupied_remove",[.word,_] => some withdraw
  | "map_remove_entry",[.word,v] => some (remove true (v==.word))
  | "map_remove",[.word,v] => some (remove false (v==.word))
  | "map_reserve",[k,_] => size? .reserve k
  | "map_shrink_to",[k,_] => size? .shrink k
  | "map_shrink_to_fit",[k,_] => size? .fit k
  | "map_try_insert",[.word,_] => some (write .tryInsert "Stores a fresh pair"
      "Refuses a duplicate key, unrepresentable growth or denied allocation"
      {scalar 3 false [1,2] with status := .tag (.output 4) 1})
  | "map_insert_if_absent",[.word,_] => some (write .insert "Inserts a missing key and returns 1. On a hit, releases the proposal and returns 0")
  | "map_put",[.word,_] => some (write .upsert "Stores the proposal and releases any previous value")
  | "map_vacant_insert",[.word,_] => some install
  | "map_copy_or_insert",[.word,.word] => some (write .copyOrInsert "Returns the resident value, inserting the proposal only when the key is absent")
  | "map_copy",[.word,.word] => some (borrow .copy)
  | "map_get",[.word,_] => some (borrow .get)
  | "map_get_key_value",[.word,_] => some (borrow .pair)
  | "map_contains",[.word,_] => some (borrow .has)
  | "map_remove_entry",[.owner,_] => some (ownerRemove true)
  | "map_remove",[.owner,_] => some (ownerRemove false)
  | "map_copy",[.owner,.word] => some (borrow .copy true)
  | "map_get",[.owner,_] => some (borrow .get true)
  | "map_get_key_value",[.owner,_] => some (borrow .pair true)
  | "map_contains",[.owner,_] => some (borrow .has true)
  | "map_init",[_,_] => some init
  | name,types => MapInto.Methods.get name types

end Vive.Core.Reference.Library.WordMap.Methods
