-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Seek
import Vive.Core.Reference.Library.MapScan.Shared
import Vive.Core.Reference.Library.MapInto.Methods
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.WordMap.Borrow
import Vive.Core.Reference.Library.WordMap.Read
import Vive.Core.Reference.Library.WordMap.Size.Read
import Vive.Core.Reference.Library.WordMap.Clear.Read
import Vive.Core.Reference.Library.WordMap.Init.Read
import Vive.Core.Reference.Library.WordMap.Write.Read
import Vive.Core.Reference.Library.WordMap.Remove.Read
import Vive.Core.Reference.Library.WordMap.Iteration.Read
import Vive.Core.Reference.Library.MapEntry
import Vive.Core.Reference.Library.WordMap.Entry

/-! Raw word map lifecycle, hash lookup, mutation and iteration.
    Shared queries and returned keys retain their physical loans. -/
namespace Vive.Core.Reference.Library.WordMap.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

private def valid := "Distinct word keys and word values in a table with legal width, bounded load and reachable entries"
private def keyedTable := "Distinct word keys and arbitrary values in a table with legal width, bounded load and reachable entries"
private def cursor := "A word-map cursor at or before the end of a legal table, with no live items before its position"
private def always := "Always succeeds"
private def miss := "Refuses an absent key"
private def noSpace := "Refuses unrepresentable capacity or denied allocation"
private def unchanged := "Preserves the receiver, scalar inputs and memory"
private def resize := "Preserves the pairs and input words, with exact allocation and release effects"
private def release := "Consumes the owner and releases its allocated width"
private def model (name success refusal frame unit : String) (input := valid) : Meaning :=
  ⟨"Vive.Core.Reference.Library.WordMap."++name,input,success,refusal,frame,unit⟩

def init := project (model "Init.spec" "Creates an empty table at the least legal width with sufficient usable capacity"
  noSpace "Retains the reserve count and records any allocation request" "constant" "Any reserve word")
  (packed [none,some 0] 1) Init.spec Init.paths
def clear := fromFamily (model "Clear.spec" "Removes all pairs without changing width" always
  "Preserves capacity and memory" "live pairs" "A word table with width < 2^64")
  (scalar 1) Clear.spec Clear.paths

def size (q : Size.Operation) (result refusal : String) :=
  project (model "Size.spec" result refusal resize "rehash scan and probe work" keyedTable)
    (scalar (if q=.fit then 1 else 2)) (Size.spec (q:=q)) (fun p => Size.paths p q)
def read (q : WordMap.Query) (result : String) (layout := scalar 1 true) :=
  fromFamily (model "Inspect.spec" result (if q=.get then miss else always)
    (if q=.release then release else unchanged) "probe depth")
    layout (WordMap.Inspect.spec q) (fun p => WordMap.Inspect.paths p q)
def membership : Adapter.Layout :=
  let args := [(Layout.Place.input 0).loan,(Layout.Place.input 1).loan]
  let input := args ++ [.vacant]
  ⟨input,.tag (.output 2) 0,args ++ [.output 3],input⟩
def keyed (out : List Layout.Place) : Adapter.Layout :=
  let args := [Layout.Place.input 0,(Layout.Place.input 1).loan]
  let input := args++List.replicate out.length Layout.Place.vacant
  ⟨input,.tag (.output 2) 0,args++out,input⟩
def write (q : Write.Operation) (result : String) (refusal := noSpace)
    (layout := scalar 3 (q != .upsert) (if q == .copyOrInsert then [1] else [1,2])) :=
  let frame := if q == .copyOrInsert then
      "Retains the proposal word on both exits. Takes the key on success and retains it on refusal"
    else "Takes the key and proposal on success. Refusal retains both and the original table with exact allocation effects"
  fromFamily (model "Write.spec" result refusal frame "maximum probe or rehash work"
    (if q == .copyOrInsert then valid else keyedTable))
    layout (Write.spec q) (fun p => Write.paths p q)
def remove (pair : Bool) :=
  let slots := if pair then [0,1,2,3] else [0,1,3]
  let out := slots.map Layout.Place.output
  let layout := Layout.mk (slots.map .input) .original out out
  fromFamily (model "Remove.spec" (if pair then "Removes and returns the stored key and value" else "Removes and returns the value")
    miss "Retains the query, other pairs, capacity and memory. Repairs the probe chain" "table width" keyedTable)
    layout Remove.spec Remove.paths

def lifecycle (q : Iteration.Operation) (layout : Adapter.Layout) (result frame unit input : String) :=
  let task := Iteration.Task.public_ q
  fromFamily (model "Iteration.Inspect.spec" result always frame unit input)
    layout (Iteration.Inspect.spec task) (fun p => Iteration.Inspect.paths (Iteration.reader p q))
def enter (k : Iteration.Kind) :=
  lifecycle (.enter k) (packed [some 0,none] 1) "Creates a cursor for the complete physical bucket order"
    "Transfers the table and preserves memory" "constant" valid
def count (k : Iteration.Kind) := lifecycle (.count k) (scalar 1 true) "Returns the remaining pair count"
  unchanged "constant" cursor
def drop (k : Iteration.Kind) := lifecycle (.release k) (scalar 1) "Disposes every remaining pair and the backing"
  release "remaining slots plus live pairs" cursor
def cursorTask (q : Iteration.Task) (result refusal frame unit : String) (input := cursor) : Raw.Contract :=
  ⟨model "Iteration.Inspect.spec" result refusal frame unit input,_,Iteration.Inspect.spec q,
    fun p => (Iteration.Inspect.paths (Iteration.Inspect.reader p q)).certify?⟩
def next (k : Iteration.Kind) := cursorTask (.next k) "Removes and returns the next key and value in bucket order"
  "Refuses an exhausted cursor" "Retains all remaining pairs and the backing. Preserves memory" "vacant slots scanned"
def finish (k : Iteration.Kind) :=
  let dispose := k == .into
  cursorTask (.finish k) (if dispose then "Releases the empty cursor" else "Returns the empty map")
    "Refuses a cursor with remaining pairs, retaining the cursor" (if dispose then release else "Transfers the map with capacity retained")
    "constant"

def side (keys : Bool) :=
  let out := [Layout.Place.output 0,Layout.Place.output (if keys then 1 else 2)]
  let l := Layout.mk [.input 0,.vacant] .original out out
  let task := Iteration.Task.next .drain
  fromFamily (model "Iteration.Inspect.spec" (if keys then "Returns the next key" else "Returns the next value")
    "Refuses an exhausted projection" "Drops the other word of the returned pair. Retains all other pairs, the backing and memory"
    "vacant slots scanned" cursor) l (Iteration.Inspect.spec task)
    (fun p => Iteration.Inspect.paths (Iteration.Inspect.reader p task))
def pairs :=
  lifecycle (.count .into) ⟨[(Layout.Place.input 0).box,.vacant],.original,[.vacant,.output 0],[]⟩
    "Recovers the pair iterator from a projection" "Transfers the iterator intact" "constant" cursor
def closeProjection :=
  let task := Iteration.Task.finish .into
  let input := [(Layout.Place.input 0).box]
  fromFamily (model "Iteration.Inspect.spec" "Releases an exhausted projection" "Refuses any remaining resident"
    "Consumes the empty projection and releases capacity, retaining a nonempty projection" "constant" cursor)
    ⟨input,.original,[.vacant],input⟩ (Iteration.Inspect.spec task)
    (fun p => Iteration.Inspect.paths (Iteration.Inspect.reader p task))

def closeAll : Raw.Contract :=
  let mode := Iteration.Discard.Mode.recover
  ⟨model "Iteration.Discard.Mode.spec" "Disposes every remaining pair and returns the empty table" always
    "Transfers the map with capacity and memory retained" "remaining slots plus live pairs" cursor,_,mode.spec,Iteration.Discard.recover?⟩

private def select (kind : Entry.Mode) : Contract :=
  let (result,refusal,frame) := match kind with
    | .existing => ("Returns the occupied ticket and stored value",miss,
        "Retains the borrowed query and memory. A miss retains the original table")
    | .offer => ("Returns an occupied ticket and value on a hit or a vacant ticket on a miss",always,
        "The ticket keeps the table, position, hash and key. Only a hit clears a bucket. Memory is unchanged")
  ⟨model "Entry.spec" result refusal frame "table width" keyedTable,_,Entry.spec kind,Entry.certify? kind⟩

private def withdraw : Contract :=
  ⟨model "Entry.remove" "Returns the resident key and repairs the probe chain" always
    "Preserves capacity, every other binding and memory" "table width" ("A ticket selected on a hit. " ++ keyedTable),
    _,Entry.remove,Entry.remove?⟩
private def install : Contract :=
  ⟨model "Entry.Insert.spec" "Inserts the candidate key with the offered value" noSpace
    "On refusal retains the ticket and value. Records exact allocation effects" "maximum probe or rehash work"
    ("A ticket selected on a miss. " ++ keyedTable),_,Entry.Insert.spec,Entry.Insert.certify?⟩

def method : String → Option Raw.Contract
  | "map_init" => some init
  | "map_clear" => some clear
  | "map_len" => some (read .len "Returns the number of live pairs")
  | "map_capacity" => some (read .capacity "Returns the usable capacity")
  | "map_is_empty" => some (read .isEmpty "Returns 1 iff the table is empty")
  | "map_contains" => some (read .contains "Returns 1 iff the key is present" membership)
  | "map_copy" => some (read .get "Returns a copy of the stored value" (keyed [.output 3]))
  | "map_get" => some (read .get "Borrows the stored value" (keyed [.loan (.output 3)]))
  | "map_get_key_value" => some (read .get "Borrows the stored key and value" (keyed [.loan (.input 1),.loan (.output 3)]))
  | "map_drop" => some (read .release "Disposes the map" (scalar 1))
  | "map_release_empty" => some (cursorTask .releaseMap "Consumes the empty map"
      "Refuses a nonempty map, retaining every pair" "Releases the backing only on success" "constant"
      "A word map with legal width")
  | "map_copy_or_insert" => some (write .copyOrInsert "Returns the resident value, inserting the proposal only when the key is absent")
  | "map_into_iter" => some (enter .into)
  | "map_into_next" => some (next .into)
  | "map_into_len" => some (count .into)
  | "map_into_release_empty" => some (finish .into)
  | "map_into_discard" => some (drop .into)
  | "map_into_keys_next" => some (side true)
  | "map_into_values_next" => some (side false)
  | "map_into_keys" | "map_into_values" | "map_drain" => some (enter .drain)
  | "map_drain_close" => some closeAll
  | "map_drain_next" => some (next .drain)
  | "map_drain_len" => some (count .drain)
  | "map_drain_finish_empty" => some (finish .drain)
  | "map_drain_discard" => some (drop .drain)
  | _ => none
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

private def borrow (kind : Borrow.Query) : Contract :=
  let (success,refusal) := match kind with
    | .has => ("Returns one exactly when the key is present",always)
    | .get => ("Lends the resident value matching the query",miss)
    | .pair => ("Lends the stored key and its matching value",miss)
  rule "Vive.Core.Reference.Library.WordMap.Borrow.spec"
    (keyedTable ++ ". A shared word query")
    success refusal "Retains both inputs, all residents and memory" "skipped buckets" (Borrow.spec kind) (Borrow.certify? kind)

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
  | "map_open",[.word,_] => some (select .existing)
  | "map_entry",[.word,_] => some (select .offer)
  | "map_occupied_remove",[.word,_] => some withdraw
  | "map_remove_entry",[.word,_] => some (remove true)
  | "map_remove",[.word,_] => some (remove false)
  | "map_reserve",[.word,_] => some (size .reserve "Ensures room for the length plus the additional count" noSpace)
  | "map_shrink_to",[.word,_] => some (size .shrink "Attempts to shrink to the minimum while retaining enough space for all pairs" "Refuses denied shrink")
  | "map_shrink_to_fit",[.word,_] => some (size .fit "Attempts to shrink to the smallest layout holding all pairs" "Refuses denied shrink")
  | "map_try_insert",[.word,_] => some (write .tryInsert "Stores a fresh pair"
      "Refuses a duplicate key, unrepresentable growth or denied allocation"
      {scalar 3 false [1,2] with status := .tag (.output 4) 1})
  | "map_insert_if_absent",[.word,_] => some (write .insert "Inserts a missing key and returns 1. On a hit, releases the proposal and returns 0")
  | "map_put",[.word,_] => some (write .upsert "Stores the proposal and releases any previous value")
  | "map_vacant_insert",[.word,_] => some install
  | name,[.word,.word] => method name
  | "map_get",[.word,_] => some (borrow .get)
  | "map_get_key_value",[.word,_] => some (borrow .pair)
  | "map_contains",[.word,_] => some (borrow .has)
  | "map_init",[_,_] => some init
  | "map_into_projection_len",[.word,.word,_] => some (count .drain)
  | "map_into_projection_pairs",[.word,.word,_] => some pairs
  | "map_into_projection_release_empty",[.word,.word,_] => some closeProjection
  | name,types => MapInto.Methods.get name types

end Vive.Core.Reference.Library.WordMap.Methods
