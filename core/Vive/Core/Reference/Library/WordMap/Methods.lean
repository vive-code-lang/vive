-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Seek
import Vive.Core.Reference.Library.MapScan.Shared
import Vive.Core.Reference.Library.MapInto.Methods
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.WordMap.Update
import Vive.Core.Reference.Library.WordMap.Merge
import Vive.Core.Reference.Library.OwnerMap.Erase
import Vive.Core.Reference.Library.OwnerMap.Write
import Vive.Core.Reference.Library.OwnerMap.Resize
import Vive.Core.Reference.Library.PackedKey.Equal
import Vive.Core.Reference.Library.ContentKey.Profile
import Vive.Core.Reference.Library.WordMap.Filter.Take
import Vive.Core.Reference.Library.WordMap.Filter.Reader
import Vive.Core.Reference.Library.WordMap.Size.Read
import Vive.Core.Reference.Library.WordMap.Init.Read
import Vive.Core.Reference.Library.WordMap.Intern.Row.Fresh
import Vive.Core.Reference.Library.WordMap.Remove.Read
import Vive.Core.Reference.Library.MapScan.Visit
import Vive.Core.Reference.Library.WordMap.Entry
import Vive.Core.Reference.Library.WordMap.Disjoint.Certificate
import Vive.Core.Reference.Library.MapDisjoint.Certificate

/-! Hash maps with scalar or structural keys and typed values.
    Shared queries and returned keys retain their physical loans. -/
namespace Vive.Core.Reference.Library.WordMap.Methods
open Adapter Adapter.Raw
open ContentKey (Shape)
variable [DecidableEq Instr]

private def table (keys : Shape) (values : String) :=
  let layout := " in a table with legal width, bounded load and reachable entries"
  match keys with
  | .word => "Distinct word keys and "++values++layout
  | .owner => "Owner keys with distinct contents and "++values++layout++". All key lengths fit in a word"
  | .structured input => input++". The table has legal width, bounded load, reachable entries and "++values

private def profile (keys : Shape) (words : Bool) :=
  table keys (if words then "word values" else "arbitrary values")

private def always := "Always succeeds"
private def miss := "Refuses an absent key"
private def noSpace := "Refuses unrepresentable capacity or denied allocation"
private def resize := "Preserves the pairs and input words, with exact allocation and release effects"
private def model (name success refusal frame unit : String) (input := profile .word true) : Meaning :=
  ⟨"Vive.Core.Reference.Library.WordMap."++name,input,success,refusal,frame,unit⟩

def init : Contract := ⟨model "Init.spec" "Creates an empty table at the least legal width with sufficient usable capacity"
  noSpace "Retains the reserve count and records any allocation request" "constant" "Any reserve word",
  _,Init.spec,fun p => (Init.paths p).certify?⟩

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

private def probeWork (keys : Shape) :=
  if keys==.word then "skipped buckets" else "query length + skipped buckets + (1 + query length) × earlier equal digests"
private def repairWork (keys : Shape) :=
  if keys==.word then "table width" else "max("++probeWork keys++", table width)"

/-- Select a method before reading the key layout or instantiating its proof. -/
private abbrev Method := Shape → ∀ (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K]
  [QueryKey.Reader K] [Home.Select K], Contract

private def size (q : Size.Operation) : Method := fun keys K =>
  let (result,refusal) := match q with
    | .reserve => ("Ensures room for the length plus the additional count",noSpace)
    | .shrink => ("Attempts to shrink to the minimum while retaining enough space for all pairs","Refuses denied shrink")
    | .fit => ("Attempts to shrink to the smallest layout holding all pairs","Refuses denied shrink")
  ⟨model "Size.spec" result refusal resize "rehash scan and probe work" (profile keys false),
    _,Size.spec (K:=K) (q:=q),fun p => (Size.paths p q).certify?⟩

private def borrow (roles : List Vive.Core.Slot) (kind : Borrow.Query) (v := Ty.word) : Method := fun keys K =>
  let (success,refusal) := match kind with
    | .has => ("Returns one exactly when the key is present",always)
    | .copy => ("Returns a copy of the resident value",miss)
    | .get => ("Lends the resident value matching the query",miss)
    | .pair => ("Lends the stored key and its matching value",miss)
  let input := profile keys (kind==.copy && v==.word) ++
    (if keys.structural then "" else ". A shared word query")
  let text := model "Borrow.spec" success refusal "Retains both inputs, all residents and memory" (probeWork keys) input
  Snapshot.method text (if kind==.copy then Snapshot.domain v else none)
    (fun p => (Borrow.paths (K:=K) kind p).family) (·.read) .value (fun _ _ _ => ⟨_,rfl⟩)
    (loans? roles (if kind==.pair then 4 else 3) [0,1])

private def remove (roles : List Vive.Core.Slot) (pair : Bool) (v : Ty) : Method := fun keys K =>
  let success := if pair then "Removes and returns the stored key and value"
    else if keys.structural then "Releases the stored key and transfers its value" else "Removes and returns the value"
  let frame := if keys.structural && !pair then "Retains the query, other pairs and capacity. Repairs the probe chain. A miss keeps the original map"
    else "Retains the query, other pairs, capacity and memory. Repairs the probe chain"
  let text := model "Remove.spec" success miss frame (repairWork keys) (profile keys (v==.word))
  Snapshot.method text (Snapshot.domain v) (Remove.paths (K:=K) pair) (·.read) .value (fun _ _ _ => ⟨_,rfl⟩)
    (loans? roles (if pair then 4 else 3) [1])

private def select (roles : List Vive.Core.Slot) (v : Ty) (kind : Entry.Mode) : Method := fun keys K =>
  let (result,refusal,frame) := match kind with
    | .existing => ("Returns the occupied ticket and stored value",miss,
        "Retains the borrowed query and memory. A miss retains the original table")
    | .offer => ("Returns an occupied ticket and value on a hit or a vacant ticket on a miss",always,
        "The ticket keeps the table, position, hash and key. Only a hit clears a bucket. " ++
          (if keys.structural then "A hit releases the candidate and keeps the resident" else "Memory is unchanged"))
  let text := model "Entry.spec" result refusal frame (repairWork keys) (profile keys (v==.word))
  Snapshot.method text (Snapshot.domain v) (Entry.paths (K:=K) kind) (·.read) .value (fun _ _ _ => ⟨_,rfl⟩)
    (if kind matches .existing then loans? roles 4 [1] else none)

private def withdraw : Method := fun keys K =>
  ⟨model "Entry.remove" "Returns the resident key and repairs the probe chain" always
    "Preserves capacity, every other binding and memory" (repairWork keys) ("A ticket selected on a hit. " ++ profile keys false),
    _,Entry.remove (K:=K),Entry.remove? (K:=K)⟩

private def install : Method := fun keys K =>
  ⟨model "Entry.Insert.spec" "Inserts the candidate key with the offered value" noSpace
    "On refusal retains the ticket and value. Records exact allocation effects" "maximum probe or rehash work"
    ("A ticket selected on a miss. " ++ profile keys false),_,Entry.Insert.spec (K:=K),Entry.Insert.certify? (K:=K)⟩

private def write (q : Write.Operation) (v := Ty.word) : Method := fun keys K =>
  let result := match q with
    | .tryInsert => "Stores a fresh pair"
    | .insert => "Inserts a missing key and returns 1. On a hit, releases the proposal and returns 0"
    | .upsert => "Stores the proposal and releases any previous value"
    | .copyOrInsert => "Returns the resident value, inserting the proposal only when the key is absent"
  let refusal := if q == .tryInsert then "Refuses a duplicate key, unrepresentable growth or denied allocation" else noSpace
  let frame := if q == .copyOrInsert then
      "Retains the proposal on both exits. Takes the key on success and retains it on refusal"
    else "Takes the key and proposal on success. Refusal retains both and the original table with exact allocation effects"
  let frame := if keys.structural && q != .tryInsert then frame++". A hit keeps the stored key and releases the offered key" else frame
  let input := profile keys (q==.copyOrInsert && v==.word) ++ Snapshot.input v
  let text := model "Write.spec" result refusal frame "maximum probe or rehash work" input
  if q==.copyOrInsert then ⟨text,_,_,fun p => (Write.snapshots (K:=K) (Snapshot.domain v) p).certify?⟩
  else ⟨text,_,Write.spec (K:=K) q,fun p => (Write.paths p q).certify?⟩

private def filterNext : Method := fun keys K =>
  rule "Vive.Core.Reference.Library.WordMap.Filter.Walk.spec"
    (profile keys false++". The filter's position and count describe the unread suffix from its original vacancy")
    "Transfers the first unread value. The visit retains the resident key, hash and bucket"
    "On exhaustion returns the same filter"
    "Retains all other buckets and memory. Keeping the pair advances past it"
    "backward vacancy probes + forward bucket probes"
    (Filter.Walk.spec (K:=K)) (Filter.Walk.certify? (K:=K))

private def extract : Method := fun keys K =>
  rule "Vive.Core.Reference.Library.WordMap.Filter.Take.spec"
    (profile keys false++". The visit holds the next pair in cyclic order from the filter's original vacancy")
    "Returns the original key and the filter at the vacated bucket after repairing its chain"
    always "Preserves exactly the unvisited pairs, the original vacancy, table width and memory" "table width"
    (Filter.Take.spec (K:=K)) (Filter.Take.certify? (K:=K))

private def disjoint : Method := fun keys K =>
  rule "Vive.Core.Reference.Library.WordMap.Disjoint.Request.result"
    (profile keys false++". A slice of query keys whose length fits a word")
    "Moves each hit into a ticket and editable value at its query position. Repeated misses remain vacant"
    "Refuses duplicate hits or a denied scratch, ticket or value allocation, retaining the original table"
    "Preserves the queries and unselected buckets. Only success retains two query-sized stores"
    ("sum over queries of zero-based query index + 3 + "++probeWork keys)
    (Disjoint.Request.result (K:=K)) (Disjoint.open? (K:=K))

private def number : Method := fun keys K =>
  rule "Vive.Core.Reference.Library.WordMap.Intern.spec" (profile keys true)
    "Returns the existing ID or assigns the prior key count. Starting empty, interning alone numbers keys in encounter order"
    noSpace "Retains every earlier binding. Success consumes the key. Refusal returns it and the original map"
    "maximum probe or rehash work" (Intern.spec (K:=K)) Intern.certify?

private def rows (keys : Shape) :=
  profile keys true ++ ". Row count is at least the map length and fits the buffer capacity. Capacity fits in a word"

private def numberRow : Method := fun keys K =>
  rule "Vive.Core.Reference.Library.WordMap.Intern.Row.Input.spec"
    (rows keys)
    "Returns the existing ID or assigns the prior key count. Keeps any prefilled row at the new ID or appends the initializer"
    "Refused growth returns the key and initializer. Earlier row reservation can keep its larger capacity"
    "Preserves prior bindings and rows. Releases a duplicate key and unused initializer. Records allocation and release effects"
    "maximum probe or rehash work" (Intern.Row.Input.spec (K:=K)) Intern.Row.certify?

private def numberPreset (item : Initializer.Item) : Method := fun keys K =>
  rule "Vive.Core.Reference.Library.WordMap.Intern.Row.Fresh.spec" (rows keys)
    "Returns the existing ID or assigns the prior key count. Keeps a prefilled row or appends the declared zero initializer"
    "Refused growth returns the key. Earlier row reservation can keep its larger capacity"
    "Releases a duplicate key. Preserves prior bindings and rows and records the effects of both reservations"
    "maximum probe or rehash work" _ (fun p q => (Intern.Row.Fresh.paths (K:=K) item p).certify? q)

private def update (roles : List Vive.Core.Slot) (k : Update.Mode) : Method := fun keys K =>
  let input := if k=.advance then table keys "records holding one word" ++
    ". The argument also holds one word. The state holds an increment"
    else profile keys true ++ (if k=.replace then
      ". The argument is a record holding only the target word" else ". The caller supplies the target word")
  let (hit,miss_,refusal) := match k with
    | .advance => ("increments the count and saves the prior count in the argument",
        "keeps the argument", "Overflow or a zero result leaves the count unchanged. The argument still receives the prior count")
    | .replace => ("stores the target and returns the previous word in the state", "keeps the state", always)
    | .request => ("stores the target and returns the previous word", "returns a previous word of zero", always)
  let text := model "Update.Input.spec" ("A hit returns 1, " ++ hit ++ ". A miss returns 0 and " ++ miss_)
    refusal "Preserves keys, other residents, the increment or target, and memory" (probeWork keys) input
  observe (if k=.request then none else loans? roles 5 [1]) text (fun x : Update.Input K => x.spec k)
    (fun p => (Update.paths k p).family)

private def keyed (graph : Option Checked) (roles : List Vive.Core.Slot) : String → Ty → Option Method
  | "map_get_disjoint_mut",_ => some disjoint
  | "map_filter_next",_ => some filterNext
  | "map_filter_take",_ => some extract
  | "map_intern_row",_ => some numberRow
  | "map_intern_empty_row",v => do
    let some p := graph | none
    let some item := Initializer.declared? p v | none
    return numberPreset item
  | "map_contains",_ => some (borrow roles .has)
  | "map_get",_ => some (borrow roles .get)
  | "map_get_key_value",_ => some (borrow roles .pair)
  | "map_copy",v => do
    if !Snapshot.supports graph v then none
    return borrow roles .copy v
  | "map_remove_entry",v => some (remove roles true v)
  | "map_remove",v => some (remove roles false v)
  | "map_open",v => some (select roles v .existing)
  | "map_entry",v => some (select roles v .offer)
  | "map_occupied_remove",_ => some withdraw
  | "map_vacant_insert",_ => some install
  | "map_try_insert",_ => some (write .tryInsert)
  | "map_insert_if_absent",_ => some (write .insert)
  | "map_put",_ => some (write .upsert)
  | "map_copy_or_insert",v => do
    if !Snapshot.supports graph v then none
    return write .copyOrInsert v
  | "map_reserve",_ => some (size .reserve)
  | "map_shrink_to",_ => some (size .shrink)
  | "map_shrink_to_fit",_ => some (size .fit)
  | _,_ => none

private def restore : Contract :=
  rule "Vive.Core.Reference.Library.MapDisjoint.spec"
    "A held batch with distinct vacant buckets and store capacities that fit a word"
    "Returns each replacement to its saved bucket with the original key and hash"
    "Refuses unequal occupied positions, retaining both inputs"
    "Preserves every other bucket. Only success releases both store capacities" "number of query positions"
    MapDisjoint.spec MapDisjoint.certify?

private def byKey (p : Option Checked) (ty : Ty) (method : Method) : Option Contract :=
  match ty with
  | .word => some (method .word UInt64)
  | .owner => some (method .owner OwnerKey.Key)
  | _ => ContentKey.structural p ty fun d shape => some (method shape d.Key)

private def compareOffers {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
    [QueryKey.Reader K] [Home.Select K] (keys : Shape) (d : Merge.Test) (o : Merge.Offers K) : Contract :=
  rule "Vive.Core.Reference.Library.WordMap.Merge.spec" (profile keys true)
    ("Inserts a fresh pair. On a hit, replaces the value exactly when " ++ d.text)
    "Refuses a failed comparison, unrepresentable growth or denied allocation"
    "Replacement keeps the resident key. Refusal preserves both inputs and the table. Allocation effects are exact"
    "maximum probe or rehash work" (Merge.spec o d) (Merge.certify? o d)

@[nospecialize] def merge? (p : Checked) (proc : CheckedProc) (types : List Ty) : Option Contract := do
  let [_,key,val] := types | none
  let some q := Merge.handler? p | none
  if val == .word then
    if let some d := Merge.hint? q then
      let keep := Merge.retained proc 2
      if key == .word then return compareOffers .word d (Merge.Offers.words (Merge.retained proc 1) keep)
      return ← byKey (some p) key fun keys K => compareOffers keys d (Merge.Offers.general (K:=K) keep)
  let action := if q.code[0]? = some (.ret false : Instr) then Write.Operation.tryInsert else .upsert
  byKey (some p) key (write action)

def get (p : Option Checked) (roles : List Vive.Core.Slot) : Registry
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
    let selected := do
      let ty::args := types | none
      let method ← match name,args with
        | "map_edit",[v,.word,.named arg ps] => do
          let some graph := p | none
          let some [.word] := ContentKey.fieldTypes? graph arg ps | none
          match v with
          | .word => some (update roles (if roles[3]?.any (·.ty == .word) then .request else .replace))
          | .named name params => do
            let some [.word] := ContentKey.fieldTypes? graph name params | none
            some (update roles .advance)
          | _ => none
        | "map_intern",[] => some number
        | _,[v] => keyed p roles name v
        | _,_ => none
      byKey p ty method
    selected <|> MapInto.Methods.get roles name types

end Vive.Core.Reference.Library.WordMap.Methods
