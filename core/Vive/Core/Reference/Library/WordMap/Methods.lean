-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Seek
import Vive.Core.Reference.Library.MapScan.Shared
import Vive.Core.Reference.Library.MapInto.Methods
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.WordMap.Borrow
import Vive.Core.Reference.Library.OwnerMap.Erase
import Vive.Core.Reference.Library.OwnerMap.Write
import Vive.Core.Reference.Library.OwnerMap.Resize
import Vive.Core.Reference.Library.PackedKey.Equal
import Vive.Core.Reference.Library.ContentKey.Profile
import Vive.Core.Reference.Library.WordMap.Filter.Take
import Vive.Core.Reference.Library.WordMap.Filter.Reader
import Vive.Core.Reference.Library.WordMap.Size.Read
import Vive.Core.Reference.Library.WordMap.Init.Read
import Vive.Core.Reference.Library.WordMap.Write.Read
import Vive.Core.Reference.Library.WordMap.Remove.Read
import Vive.Core.Reference.Library.MapScan.Visit
import Vive.Core.Reference.Library.WordMap.Entry
import Vive.Core.Reference.Library.WordMap.Disjoint.Certificate
import Vive.Core.Reference.Library.MapDisjoint.Certificate

/-! Hash maps with scalar or structural keys and typed values.
    Shared queries and returned keys retain their physical loans. -/
namespace Vive.Core.Reference.Library.WordMap.Methods
open Adapter Adapter.Raw
open ContentKey (Shape forRecord)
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

private def entryRule (a : MapEntry.Action) : Contract :=
  let map := "An indexed map with an exact count, a word-sized width and the corresponding mask"
  let input := match a with
    | .begin_ _ => map
    | .finish _ | .len => map++". The cursor records the position and unread count"
    | .key (.scan _) | .restore (.scan _) => map++". The visit holds the cursor, hash and original key"
    | _ => "A ticket holding an indexed map with an exact count and width below 2^64, a position, a hash and a key"
  let intact := "Retains all pairs, their buckets and memory"
  let (success,refusal,frame) := match a with
    | .begin_ iter =>
      (if iter then "Starts at bucket zero with the full resident count" else
        "Opens the filter before it chooses a starting vacancy, with the full resident count",always,intact)
    | .finish _ => ("Closes the cursor and returns the map",always,intact)
    | .len => ("Reads the remaining count and retains the shared cursor",always,intact)
    | .key _ => ("Lends the key held by the ticket",always,"Retains the shared ticket and memory")
    | .cancel => ("Returns the map and original candidate key",always,"Consumes the ticket and preserves memory")
    | .restore form =>
      let more := match form with
        | .entry => ""
        | .scan _ => ". The cursor advances cyclically and keeps its remaining count"
      ("Installs the retained key, cached hash and offered value in the vacant bucket"++more,
        "An occupied or out-of-range position retains the ticket and offered value",
        "All other buckets, the mask and memory are unchanged")
  rule "Vive.Core.Reference.Library.MapEntry.spec" input success refusal frame "constant" (MapEntry.spec a) (MapEntry.certify? a)

private def mutableNext : Contract :=
  rule "Vive.Core.Reference.Library.MapScan.Mutable.spec"
    "A mutable cursor with the matching mask and unread count. Width is zero or a word-sized power of two of at least eight"
    "Transfers the first unread value. The visit holds the original key and hash and the vacancy at their bucket"
    "On exhaustion returns the same iterator"
    "Putting a value restores the bucket, preserving the unread suffix. Other buckets and memory are unchanged"
    "constant" MapScan.Mutable.spec MapScan.Mutable.certify?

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

private def profile (keys : Shape) (words : Bool) :=
  match keys with
  | .word => if words then valid else keyedTable
  | .owner => ownerTable words
  | .record =>
    ContentKey.records++". The table has legal width, bounded load, reachable entries and "++
    (if words then "word values" else "arbitrary values")

private def probeWork (keys : Shape) :=
  if keys==.word then "skipped buckets" else "query length + skipped buckets + (1 + query length) × earlier equal digests"
private def repairWork (keys : Shape) :=
  if keys==.word then "table width" else "max("++probeWork keys++", table width)"

section
variable (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] [QueryKey.Reader K] [Home.Select K]

private def borrow (keys : Shape) (kind : Borrow.Query) : Contract :=
  let (success,refusal) := match kind with
    | .has => ("Returns one exactly when the key is present",always)
    | .copy => ("Returns a copy of the resident word",miss)
    | .get => ("Lends the resident value matching the query",miss)
    | .pair => ("Lends the stored key and its matching value",miss)
  let input := profile keys (kind==.copy) ++ (if keys.structural then "" else ". A shared word query")
  ⟨model "Borrow.spec" success refusal "Retains both inputs, all residents and memory" (probeWork keys) input,
    _,Borrow.spec (K:=K) kind,Borrow.certify? (K:=K) kind⟩

private def remove (keys : Shape) (pair words : Bool) : Contract :=
  let success := if pair then "Removes and returns the stored key and value"
    else if keys.structural then "Releases the stored key and transfers its value" else "Removes and returns the value"
  let frame := if keys.structural && !pair then "Retains the query, other pairs and capacity. Repairs the probe chain. A miss keeps the original map"
    else "Retains the query, other pairs, capacity and memory. Repairs the probe chain"
  ⟨model "Remove.spec" success miss frame (repairWork keys) (profile keys words),
    _,Remove.spec (K:=K) pair words,Remove.certify? (K:=K) pair words⟩

private def select (keys : Shape) (words : Bool) (kind : Entry.Mode) : Contract :=
  let (result,refusal,frame) := match kind with
    | .existing => ("Returns the occupied ticket and stored value",miss,
        "Retains the borrowed query and memory. A miss retains the original table")
    | .offer => ("Returns an occupied ticket and value on a hit or a vacant ticket on a miss",always,
        "The ticket keeps the table, position, hash and key. Only a hit clears a bucket. " ++
          (if keys.structural then "A hit releases the candidate and keeps the resident" else "Memory is unchanged"))
  ⟨model "Entry.spec" result refusal frame (repairWork keys) (profile keys words),
    _,Entry.spec (K:=K) kind words,Entry.certify? (K:=K) kind words⟩

private def withdraw (keys : Shape) : Contract :=
  ⟨model "Entry.remove" "Returns the resident key and repairs the probe chain" always
    "Preserves capacity, every other binding and memory" (repairWork keys) ("A ticket selected on a hit. " ++ profile keys false),
    _,Entry.remove (K:=K),Entry.remove? (K:=K)⟩

private def install (keys : Shape) : Contract :=
  ⟨model "Entry.Insert.spec" "Inserts the candidate key with the offered value" noSpace
    "On refusal retains the ticket and value. Records exact allocation effects" "maximum probe or rehash work"
    ("A ticket selected on a miss. " ++ profile keys false),_,Entry.Insert.spec (K:=K),Entry.Insert.certify? (K:=K)⟩

private def write (keys : Shape) (q : Write.Operation) : Contract :=
  let result := match q with
    | .tryInsert => "Stores a fresh pair"
    | .insert => "Inserts a missing key and returns 1. On a hit, releases the proposal and returns 0"
    | .upsert => "Stores the proposal and releases any previous value"
    | .copyOrInsert => "Returns the resident value, inserting the proposal only when the key is absent"
  let refusal := if q == .tryInsert then "Refuses a duplicate key, unrepresentable growth or denied allocation" else noSpace
  let layout := if q == .tryInsert then {scalar 3 false [1,2] with status := .tag (.output 4) 1}
    else scalar 3 (q != .upsert) (if q == .copyOrInsert then [1] else [1,2])
  let frame := if q == .copyOrInsert then
      "Retains the proposal word on both exits. Takes the key on success and retains it on refusal"
    else "Takes the key and proposal on success. Refusal retains both and the original table with exact allocation effects"
  let frame := if keys.structural && q != .tryInsert then frame++". A hit keeps the stored key and releases the offered key" else frame
  fromFamily (model "Write.spec" result refusal frame "maximum probe or rehash work" (profile keys (q == .copyOrInsert)))
    layout (Write.spec (K:=K) q) (fun p => Write.paths (K:=K) p q)

private def filterNext (keys : Shape) : Contract :=
  rule "Vive.Core.Reference.Library.WordMap.Filter.Walk.spec"
    (profile keys false++". The filter's position and count describe the unread suffix from its original vacancy")
    "Transfers the first unread value. The visit retains the resident key, hash and bucket"
    "On exhaustion returns the same filter"
    "Retains all other buckets and memory. Keeping the pair advances past it"
    "backward vacancy probes + forward bucket probes"
    (Filter.Walk.spec (K:=K)) (Filter.Walk.certify? (K:=K))

private def extract (keys : Shape) : Contract :=
  rule "Vive.Core.Reference.Library.WordMap.Filter.Take.spec"
    (profile keys false++". The visit holds the next pair in cyclic order from the filter's original vacancy")
    "Returns the original key and the filter at the vacated bucket after repairing its chain"
    always "Preserves exactly the unvisited pairs, the original vacancy, table width and memory" "table width"
    (Filter.Take.spec (K:=K)) (Filter.Take.certify? (K:=K))

private def disjoint (keys : Shape) : Contract :=
  rule "Vive.Core.Reference.Library.WordMap.Disjoint.Request.result"
    (profile keys false++". A slice of query keys whose length fits a word")
    "Moves each hit into a ticket and editable value at its query position. Repeated misses remain vacant"
    "Refuses duplicate hits or a denied scratch, ticket or value allocation, retaining the original table"
    "Preserves the queries and unselected buckets. Only success retains two query-sized stores"
    ("sum over queries of zero-based query index + 3 + "++probeWork keys)
    (Disjoint.Request.result (K:=K)) (Disjoint.open? (K:=K))

private def keyed (keys : Shape) : String → Ty → Option Contract
  | "map_get_disjoint_mut",_ => some (disjoint K keys)
  | "map_filter_next",_ => some (filterNext K keys)
  | "map_filter_take",_ => some (extract K keys)
  | "map_contains",_ => some (borrow K keys .has)
  | "map_get",_ => some (borrow K keys .get)
  | "map_get_key_value",_ => some (borrow K keys .pair)
  | "map_copy",.word => some (borrow K keys .copy)
  | "map_remove_entry",v => some (remove K keys true (v==.word))
  | "map_remove",v => some (remove K keys false (v==.word))
  | "map_open",v => some (select K keys (v==.word) .existing)
  | "map_entry",v => some (select K keys (v==.word) .offer)
  | "map_occupied_remove",_ => some (withdraw K keys)
  | "map_vacant_insert",_ => some (install K keys)
  | "map_try_insert",_ => some (write K keys .tryInsert)
  | "map_insert_if_absent",_ => some (write K keys .insert)
  | "map_put",_ => some (write K keys .upsert)
  | "map_copy_or_insert",.word => some (write K keys .copyOrInsert)
  | "map_reserve",_ => some (size K .reserve (profile keys false))
  | "map_shrink_to",_ => some (size K .shrink (profile keys false))
  | "map_shrink_to_fit",_ => some (size K .fit (profile keys false))
  | _,_ => none
end

private def restore : Contract :=
  rule "Vive.Core.Reference.Library.MapDisjoint.spec"
    "A held batch with distinct vacant buckets and store capacities that fit a word"
    "Returns each replacement to its saved bucket with the original key and hash"
    "Refuses unequal occupied positions, retaining both inputs"
    "Preserves every other bucket. Only success releases both store capacities" "number of query positions"
    MapDisjoint.spec MapDisjoint.certify?

def get : Registry
  | "map_occupied_key",[_,_] | "map_vacant_key",[_,_] => some (entryRule (.key .entry))
  | "map_vacant_close",[_,_] => some (entryRule .cancel)
  | "map_close",[_,_] => some (entryRule (.restore .entry))
  | "map_filter",[_,_] => some (entryRule (.begin_ false))
  | "map_filter_close",[_,_] => some (entryRule (.finish false))
  | "map_filter_key",[_,_] => some (entryRule (.key (.scan false)))
  | "map_filter_keep",[_,_] => some (entryRule (.restore (.scan false)))
  | "map_iter_mut",[_,_] | "map_values_mut",[_,_] => some (entryRule (.begin_ true))
  | "map_iter_mut_close",[_,_,_] => some (entryRule (.finish true))
  | "map_iter_mut_len",[_,_,_] => some (entryRule .len)
  | "map_iter_mut_key",[_,_] => some (entryRule (.key (.scan true)))
  | "map_iter_mut_put",[_,_,_] => some (entryRule (.restore (.scan true)))
  | "map_iter_mut_next",[_,_,_] => some mutableNext
  | "map_disjoint_close",[_,_] => some restore
  | "map_scan_next",[_,_] => some seek
  | "map_iter",[_,_] | "map_keys",[_,_] | "map_values",[_,_] => some (iterate .new)
  | "map_iter_len",[_,_] | "map_projection_len",[_,_,_] => some (iterate .len)
  | "map_projection_clone",[_,_,_] => some (iterate .clone)
  | "map_iter_next",[_,_] => some (iterate .pair)
  | "map_keys_next",[_,_] => some (iterate .key)
  | "map_values_next",[_,_] => some (iterate .value)
  | "map_init",[_,_] => some init
  | name,types =>
    let selected := match types with
      | [.word,v] => keyed UInt64 .word name v
      | [.owner,v] => keyed OwnerKey.Key .owner name v
      | [.named key args,v] => (keyed PackedKey.Key .record name v).map (forRecord key args)
      | _ => none
    selected <|> MapInto.Methods.get name types

end Vive.Core.Reference.Library.WordMap.Methods
