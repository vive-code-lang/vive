# Generic maps and borrowed fields

Import `std.map` to store values such as records, buffers, and other collections
under typed keys. For example, a catalog can store rows under byte strings and
lend a field of a row to a reader. The map owns the row throughout the read.
Use `put` to replace it, `get` to inspect it, and `remove` to take it out.
[Map](map.vive) · [Set](set.vive) · [Storage and key rules](owned-collections.md)

## Check membership or emptiness

With `import std.map as table`, `table.is_empty(&rows)` and
`table.contains(&rows, &key)` return `bool`. Use them directly in a
condition. A generic call receives `bool`. Write `word(table.contains(&rows, &key))`
to select a word worker or store the answer as 0 or 1.

## Copy or borrow a value

`copy` returns an independent value. `get` lends the resident. Both refuse
when the key is absent. Copy a count before editing the table again. A buffer
owns its allocation, so borrow it to read a word while the table holds it.

<!-- vive:check -->
```vive
import std.map as table

pub fn count_for(counts:&table.Map<word,word>, key:word) -> count:word
  return table.copy(counts, &key)

pub fn first_word(rows:&table.Map<word,buffer<word>>, key:word) -> first:word
  words := table.get(rows, &key)
  return words[0]
```

## Try a text lookup

From the repository root, build the compiler with the [pinned Lean toolchain](../README.md#try-it) and run the [text lookup example](../tests/integration/typed_modules/std_map.vive).

```sh
./dev build vive
./vive run core/tests/integration/typed_modules/std_map.vive run 83
```

Expect `{"status":"ok","result":83}`. The program offers a row containing
`83` under the invalid UTF-8 key `b"\xff"`. The write refuses and returns the row
to the caller. The caller retries with `"café"`, looks it up with a separately
owned string, drops that string, and reads `83` through the borrowed row.

## Import the module

Use `import std.map as table` in the source file. A package lists the standard
modules it imports in `vive.toml`. This manifest builds the
[store module](../tests/integration/typed_modules/store.vive) from a neighboring
`store.vive`. [Package guide](../design/packages.md)

```toml
[package]
language = "1"
name = "store"
version = "1"
sources = ["store.vive"]

[dependencies]
std = { modules = ["map", "packed_bytes", "utf8"] }
```

The store defines a record, names its map type, and exports a lookup that lends
the payload.

<!-- vive:check -->
```vive
import std.map as table
import std.packed_bytes (PackedBytes)

pub record Item<T> revision:word payload:T
pub type Index<T> = table.Map<PackedBytes,Item<T>>

pub fn payload<T>(map:&Index<T>, query:bytes) -> value:&T@map
  using row := table.get_bytes(map, query)
  return &row.payload
```

`@map` ties the returned reference to the incoming map view. The caller can
release the query immediately and must keep the map available for shared
reads through the last use of the payload. A missing key takes the
caller's refusal exit.

A consumer imports `store as db` and can name `db.Index<owner>` and
`db.Item<owner>`. The declaring module determines the identity of each record,
even if another module uses the same name. With `type Rows = db.Index<owner>`,
the destination in `using map:Rows := db.init(1)` supplies the type argument.
The consumer passes a fresh key and item directly to `db.replace`. If preparing
the item refuses, the caller releases the key.
[Consumer source](../tests/integration/typed_modules/consumer.vive)

## Choose a write or lookup

The table lists logical inputs. For example, `table.init<K,V>(reserve)`
returns the map. The explicit frame is `invoke table.init map reserve ?`.
On an ordinary refusal, an edited map stays with the caller. A signature such
as `! key,value` names the additional owned inputs returned on that exit.
Keep the map append-only when [numbering keys](owned-collections.md#use-a-hash-map).
The [policy examples](../../docs/agent-guide.md#maps) show how to bind the merge and edit handlers.

Run `./vive coverage core/tests/integration/tooling/hash.vive quote` for
a [merge](../Vive/Core/Reference/Library/WordMap/Merge.lean) that keeps
the lower of two prices. The report checks the selected handler and
both exits. A fresh key skips the handler. A higher price refuses with
the original map and offers intact. The caller supplies copies of its
input words. The same reader handles other unsigned word comparisons.
An unconditional handler can match the put or try-insert proof.
Select `discounted` for a handler that changes the offer and has
no such claim. For in-place edits, `sourceResidentEdit` describes
the handler call and restoration of the edited slot.

Run `./vive coverage core/tests/integration/tooling/ordinals.vive counted`
or select `replace_existing` for two [map edit proofs](../Vive/Core/Reference/Library/WordMap/Update.lean).
Both return a status of `0` on a miss. A hit in `counted` saves the old
count in the caller’s record, even if the increment refuses.
`replace_existing` returns the previous word on a hit and zero on a
miss. Each proof checks the selected handler and probe. The `updated`
theorem gives the lookup result for every key after a hit.

[Full signatures](map.vive) · [General map operations](owned_map_core.vive) · [Packed byte queries](owned_hash_map.vive)

| Operation and inputs | On success | On refusal |
| --- | --- | --- |
| `init(reserve)` | Return an empty map with the requested reservation. | The output is vacant. |
| `len(view)` | Return the number of entries as a word. | — |
| `try_insert(map,key,value)` | Store a new pair. | On a duplicate or failed growth, keep both inputs and the original entries. |
| `insert_if_absent(map,key,value)` | For a new key, store the pair and return `1`. For an equal key, drop the offered pair, keep the resident pair and return `0`. | Keep both offered inputs. |
| `put(map,key,value)` | Store the pair. On replacement, retain the resident key and drop the offered key and old value. | Keep both offered inputs. |
| `merge<P>(map,key,value)` | Insert on a miss. On a hit, use `merge_values<P,V>` to edit the proposal before replacing the resident value. | Keep the resident and return the key and current proposal. |
| `edit(map,query,state,args)` | Return `0` for a miss. On a hit, run `edit_value<Args,State,V>` on the resident and return `1`. | The handler’s edits survive. |
| `intern(map,key)` | Return the existing ID or assign the prior key count. | Return the key. |
| `intern_row(map,key,rows,initial)` | Intern the key. Use the existing or prefilled row, dropping `initial`, or append it. | Return the key and initial row. |
| `intern_empty_row(map,key,rows)` | Intern the key. Construct a row with `EmptyValue<T>` only for an append. | Return the key. |
| `put_bytes(map,key,value)`, `put_text(map,key,value)` | Copy the key bytes and move the value into the map. `put_text` validates UTF-8 first. | Keep the value, including when validation fails. |
| `copy(view,query)`, `copy_bytes(view,query)` | Copy the resident value. Its type must allow duplication. | Key absent. |
| `get(view,query)` | Lend the resident value for a shared query of type `&K`. | Key absent. |
| `get_bytes(view,query)`, `get_text(view,query)` | Lend the resident value for a byte descriptor or a shared `Utf8String`, respectively. | Key absent. |
| [`get_key_value_by(view,policy,query)`](#query-a-record-key-with-bytes) | Lend the resident key and value. | Key absent or policy refused. |
| `remove_entry_by(map,policy,query)` | Remove and transfer the resident key and value. | Key absent or policy refused. |
| `remove(map,query)`, `remove_bytes(map,query)` | Remove the entry, dispose of its stored key, and transfer the value to the caller. | Key absent. |

Byte and text operations address the same `Map<PackedBytes,V>`. Equality
compares the exact length and bytes. Use `put_bytes` for arbitrary binary
keys or `put_text` when a write must validate the proposed text. A
`u8[]` or `&buffer<u8>` can supply the byte query. These lookups read
the query without allocating a temporary key. Use `copy_bytes` when you need
a copy that outlives the map. The [binary key example](../tests/integration/typed_modules/std_map.vive)
uses it to distinguish a key ending in a zero byte from its shorter prefix.

For a borrowed packed key, import `packed_eq_bytes` and `packed_starts_with`
from `std.packed_bytes`. Use `if packed_eq_bytes(key, query)` with a byte
view or `if packed_starts_with(key, prefix)` with a second packed key.
Both return `bool`. For a numeric result, `word(packed_eq_bytes(key, query))`
returns 0 or 1.

## Query a record key with bytes

Use `table.ByteQuery<K>` when a byte query describes a key of type `K`.
For every key it accepts, the policy must produce that key’s placement
digest. The map compares candidate keys with `matches`. Here a region ID
and a single input byte identify a product. The digest uses the same
structural hash as the stored record.

<!-- vive:check -->
```vive
import std.map as table

pub record Code region item:word
pub record Region id:word

fn digest policy:&Region query:bytes -> hash:word
  guard query.len == 1
  using code := Code(policy.id, query[0])
  value.hash hash code

fn matches policy:&Region query:bytes held:&Code -> same:word
  return held.region == policy.id && held.item == query[0]

impl table.ByteQuery<Code> for Region
  digest = digest
  matches = matches

pub fn price products:&table.Map<Code,word> region:&Region query:bytes -> value:&word@products
  key cost := table.get_key_value_by(products, region, query)
  return &cost
```

Only the map must outlive the returned price. To take both fields of an
entry, use `code amount := table.remove_entry_by(edit products, region, query)`.
If either policy method refuses, the entry stays in the map.

For a packed key, use `get_key_value_bytes` or `remove_entry_bytes` to
supply the standard policy automatically. To check an explicit policy,
run `./vive coverage core/tests/integration/tooling/hash.vive borrow_exact`
or select `take_exact`. The [reader](../Vive/Core/Reference/Library/PackedKey/Policy/Explicit.lean)
checks the selected digest and comparison on both paths. Its policy
record has no fields. This claim excludes the region policy above.

## Edit an item and initialize it on a miss

`EditOrInsert` takes a candidate key, evaluates the initializer only
on a miss and calls a procedure or local function to edit the item.
Keys and values must be disposable. The key expression runs once. Use `(move key)` to offer an owned key.
The edit receives the item first, then any additional arguments by name.

<!-- vive:check -->
```vive
import std.map as table

pub fn record_visit(edit totals:table.Map<word,word>, key step:word)
  visit := fn(edit count:word)
    count += step
  expand table.EditOrInsert totals key 0 visit
```

On a hit, the fragment drops the candidate and restores the resident
under its original key, even if the edit refuses. On a miss, it edits
a fresh item before insertion. Refusal disposes of the candidate and
any fresh item acquired. The [vector test](tests/collections/map_update.vive)
uses the underlying `UpdateMapValue` fragment. Its resident retains
a new element even when the edit refuses.
Use an entry ticket if you need to keep an offer when growth fails.

## Insert or update at the same key

`entry(move map candidate)` takes both inputs and returns a
`Lookup<K,V>`. Its ticket owns the map, so finish one of these
branches before using the table again.

| Branch | What you hold | How to finish |
| --- | --- | --- |
| `Occupied(ticket, old)` | The `OccupiedEntry<K,V>` keeps the resident key. You own the old value. The equal candidate is disposed of. | `occupied_close` restores the old value or a replacement. `occupied_remove` returns the map and resident key. |
| `Vacant(ticket)` | The `VacantEntry<K,V>` keeps the candidate and its cached hash. | `vacant_insert` stores a value. If growth fails, you keep the ticket and value. `vacant_close` returns the map and candidate. |

If you only want an existing entry, use
`ticket value := table.occupied_open(move map, query)` with a
shared `query:&K`. A hit transfers the occupied ticket and its value.
A miss refuses and keeps the map. The query remains yours on either
exit. [Lookup with a retained key](../bench/map-entry/composed.vive)

`occupied_key(&ticket)` and `vacant_key(&ticket)` borrow the key.
If you already have a shared ticket view, pass it directly. End the
loan before moving the ticket. An occupied close fills the recorded
slot without allocation or another key search.

This counter inserts a word on its first visit and increments the
stored value on its second. On refusal the disposable ticket can
release the table.

<!-- vive:check -->
```vive
import std.map as table

pub fn count_twice(rank:word) -> n:word
  counts := table.init<word,word>(1)
  for i in ..2
    candidate := rank
    match table.entry(move counts candidate)
      Occupied(ticket, old) =>
        using on fail ticket
        counts = table.occupied_close(move ticket, old +% 1)
      Vacant(ticket) =>
        using on fail ticket
        counts = table.vacant_insert(move ticket, 1)
  using counts
  return table.copy(&counts, &rank)
```

### Check the ticket after selection

From the repository root, inspect `proofs.librarySemantics` in this export.

```sh
core/.lake/build/bin/vive coverage core/tests/integration/tooling/hash.vive restore_entry
```

The [Reference model](../Vive/Core/Reference/Library/MapEntry.lean)
starts with a selected ticket. An occupied close writes the cached
hash, original key and offered value together. If the position is
occupied or outside the backing, both inputs remain intact. The
`resident_key` caller lends the retained key, and `cancel_entry`
recovers the map and candidate without a write. These claims cover
the ticket operations. Hashing and the preceding key search are
outside their scope.

Use `offer_key` to check selection. The
[entry model](../Vive/Core/Reference/Library/WordMap/Entry.lean)
relates the selected probe to a lookup across all resident pairs.
It assumes a legal table with distinct, reachable word keys and bounded
load. Values may own resources. Both `occupied_open` and `entry`
transfer the stored value on a hit. `occupied_remove` repairs the
probe chain and returns the stored key.

Use `install_value` to check insertion through a vacant ticket. The
model covers word keys and arbitrary values, including resources that
require explicit settlement. On allocation refusal, `vacant_insert`
retains the ticket and offered value and records the attempted allocation.

## Store keys without values

Use `std.set` when each resident is itself a key. `try_insert` refuses a
duplicate and keeps the offer. `insert_if_absent` disposes of a duplicate and
returns 0. `replace` installs the offer and returns `Some(old)` on a hit or
`None` on insertion. If growth fails, all three operations keep the offer.

<!-- vive:check -->
```vive
import std.set as members

pub fn mark(edit seen:members.Set<word>, take key:word) -> inserted:word ! key
  return members.insert_if_absent(edit seen, move key)
```

`get` lends the resident. To remove it, use `take` to own the original key
or `erase` to dispose of it. Both preserve the query and refuse a miss.

Use `members.is_empty(&a)` and `members.contains(&a, &key)` directly in
conditions. Both return `bool`, as do `members.is_subset(&a, &b)`,
`members.is_superset(&a, &b)` and `members.is_disjoint(&a, &b)`. Pass
existing shared references directly. A [borrowed key](tests/collections/set_relations.vive)
can remain live across all these queries.

[Set operations](set.vive) · [Ordered keys](btree.md)

### Visit a union, intersection or difference

`members.union`, `intersection`, `difference` and `symmetric_difference`
take both sets and return a `members.Algebra<K>`. They compute each
result as you visit it. The traversal allocates no new set or keys.

| Operation | Keys visited |
| --- | --- |
| `union` | Keys from either set |
| `intersection` | Keys present in both |
| `difference` | Left keys absent from the right |
| `symmetric_difference` | Keys present in only one set |

If both sets hold equal keys in separate allocations, union and
intersection visit the left resident. Each successful `algebra_next` returns a
`members.AlgebraVisit<K>`. Read `visit.item.key` and use
`algebra_visit_close` to recover the iterator before advancing.
Exhaustion leaves the iterator available.

To recover both inputs in their original order, use
`left, right = members.algebra_close(move iter)`. You can close early.
This function consumes both sets and sums each distinct word once,
wrapping on overflow.

<!-- vive:check -->
```vive
import std.set as members

pub fn sum_union(take left right:members.Set<word>) -> total:word
  iter := members.union(move left, move right)
  sum := 0
  while try invoke members.algebra_next(iter, visit)
    sum +%= visit.item.key
    on fail drop(visit)
    iter = members.algebra_visit_close(move visit)
  drop iter
  return sum
```

The [set algebra workload](../bench/set-algebra/README.md) also
checks early close and which allocation supplies an equal key.

### Filter keys in place

A `members.Filter<K>` owns the set during a predicate walk. Each
`filter_next` transfers the cursor into a `members.Probe<K>`. Call
`filter_item(&probe)` to borrow the key, or pass an existing shared
view of the probe directly. End that loan before moving the probe
into `filter_keep` or `filter_take`. Both give back the cursor.
`filter_take` also gives you the original key. The [proof coverage](#check-set-filtering)
checks both decisions and the order of the remaining keys.

This function transfers the first owner with at least `minimum` words.
It closes the cursor on either exit. On a miss, every key stays in
the set.

<!-- vive:check -->
```vive
import std.set as members

pub fn take_large(edit set:members.Set<owner>, minimum:word) -> key:owner
  scan := members.filter(move set)
  while try invoke members.filter_next(scan, probe)
    if members.filter_item(&probe).len >= minimum
      scan, key = members.filter_take(move probe)
      set = members.filter_close(move scan)
      return
    scan = members.filter_keep(move probe)
  set = members.filter_close(move scan)
  fail
```

The [filter workload](../bench/hash-filter/README.md) exercises partial
extraction, retained addresses and reuse of the vacant slots.

## Borrow keys or values

Call `table.keys(view)` or `table.values(view)` to walk one field of
each pair in bucket order. Advance with `keys_next` or `values_next`,
passing the same map view and granting `edit` on the iterator.
`projection_len` counts the remaining pairs. `projection_clone`
starts an independent reader at the same position.

Use `table.Keys<K,V>@map` or `table.Values<K,V>@map` to name the
iterator in a function signature. This helper borrows the next value
without advancing the caller's iterator. The result borrows the map
and stays live when the local copy goes out of scope.

<!-- vive:check -->
```vive
import std.map as table

pub fn peek<K,V>(map:&table.Map<K,V>, it:table.Values<K,V>@map) -> value:&V@map
  using copy := table.projection_clone(map,it)
  value = table.values_next(map,edit copy)
```

## Consume pairs, keys or values

`into_iter(move map)` takes the map and returns an `IntoIter<K,V>`.
`into_next` moves the next key and value to you, clearing their bucket.
`into_len` counts unread pairs. `into_release_empty` releases the
backing once the iterator is empty. If a pair remains, it refuses
and returns the iterator intact.

Use `into_keys` or `into_values` to keep one field per step.
`into_keys_next` transfers the key and disposes of the value.
`into_values_next` transfers the value and disposes of the key.
If that other field requires explicit settlement, take both fields
with `into_iter`. Both `IntoKeys<K,V>` and `IntoValues<K,V>` support
`into_projection_len` and `into_projection_release_empty`.

You can recover the unread pairs through `into_projection_pairs`.
The `first_value` example transfers one value and gives the caller both fields of
each remaining pair. On exhaustion it returns the original projection.

<!-- vive:check -->
```vive
import std.map as table

pub fn first_value<V>(take entries:table.IntoValues<word,V>) -> value:V, tail:table.IntoIter<word,V> ! entries
  value = table.into_values_next(edit entries)
  tail = table.into_projection_pairs(move entries)
```

## Edit or extract a pair

`table.filter(move map)` takes the map. Each successful `filter_next` returns
a `FilterVisit<K,V>` and transfers the value to you. Borrow the key
with `filter_key(&visit)`. To retain the pair, give the visit and
either the original value or its replacement to `filter_keep`.
To extract the pair, pass the visit to `filter_take`. It returns
the original key and repairs the probe chain. Both paths return
a `Filter<K,V>`. `filter_close` returns the map with all unvisited
pairs intact.

Choose `iter_mut` to edit values in bucket order without removing
keys. It returns an `IterMut<K,V>`. Its `PairVisit<K,V>` lets you
borrow the key. `values_mut` returns a `ValuesMut<K,V>` whose
`ValueVisit<K,V>` hides the key. Both iterators support
`iter_mut_len`, `iter_mut_next`, `iter_mut_put` and `iter_mut_close`.
End every key loan and put back a value before closing the iterator.

These helpers show what crosses a visit boundary. `extract_large`
leaves the original value with the caller. If the key is too short,
the caller also gets the visit back. `measure` ends the key loan
before returning the supplied value to the same bucket.

<!-- vive:check -->
```vive
import std.map as table

pub fn extract_large<V>(
  take visit:table.FilterVisit<owner,V>, minimum:word
) -> scan:table.Filter<owner,V>, key:owner ! visit
  guard table.filter_key(&visit).len >= minimum
  scan, key = table.filter_take(move visit)

pub fn measure<V>(
  take visit:table.PairVisit<owner,V>, take value:V
) -> it:table.IterMut<owner,V>, size:word ! visit value
  n := table.iter_mut_key(&visit).len
  it = table.iter_mut_put(move visit value)
  size = n
```

See [filtering](../bench/map-filter/README.md) and
[mutable iteration](../bench/map-mut/README.md) for complete walks
and allocation-refusal examples.

## Check a word operation

The [example callers](../tests/integration/tooling/hash.vive) exercise
construction, lookup, insertion, removal, drain recovery and release.
From the repository root, run

```sh
./vive coverage core/tests/integration/tooling/hash.vive find
```

Read `proofs.librarySemantics` in the export row. Each distinct call supplies a
candidate [map](../Vive/Core/Reference/Library/WordMap/Methods.lean) or
[set](../Vive/Core/Reference/Library/WordSet/Methods.lean) contract. Coverage reports the first one
that holds for the entire caller. The contract must account for every argument slot, including vacant outputs.
The reader then checks the caller's exits, slot contents, memory effects
and Reference instruction bound, including any steps before the call.
Select `count_for` to check the [first example](#copy-or-borrow-a-value).
The caller passes `&key` and retains the word on both exits. For
`take_named`, the set transfers the matching resident and the caller
keeps its own key. Coverage [projects borrowed inputs](../Vive/Core/Reference/Library/Adapter/Lending.lean)
onto the caller's slots. A read can borrow the collection, the key
or both. Select `kept_capacity` for usable capacity through `&map`.
`neighbor_count` queries a different key and omits the lookup claim.

For a map of words, `obtain` returns the resident word or inserts the
proposal. Its caller keeps the proposal on both exits and also keeps
the key if insertion fails.

For an owning map value, use `replace_value`. The
[write model](../Vive/Core/Reference/Library/WordMap/Write/Model.lean)
accounts for each allocation and release.
When the word key is already present, `put` releases the old
value, `insert_if_absent` releases the proposal, and `try_insert`
refuses and keeps the proposal. The first two require a value the
worker can discard. On failed growth all three keep the key and value.

On a set hit, `replace` returns `Some` of the displaced word.
Its sparse take and put
restore the same word at the same index without changing the directory
or allocating memory. Insertion, replacement and membership use the
[same borrowed chain search](../Vive/Core/Reference/Library/SetProbe/Model.lean).
On a miss, the search returns the terminal link. Insertion can reuse it
until the directory grows. Packed-byte sets follow the same chain
with a byte comparison, outside the word proof. Set `is_empty`
borrows the set and returns `true` exactly when its resident count is zero.

Select `subset` to check two word sets. For two sets of owners use
`subset_members`, `superset_members` or `disjoint_members`. An owner
matches by contents even if the two sets store different allocations.
The [relation proof](../Vive/Core/Reference/Library/WordSet/Relation/Model.lean)
shows that the answer is exact and both sets and memory stay unchanged.
`reversed_members` reverses the subset operands and omits the claim.

The Reference bound adds the larger high water mark to the sum of
[lookup costs](#check-lookup-by-an-owner-key) for keys in the set with
fewer residents. On a tie it uses the larger sum. Holes count toward
the scan but trigger no lookups. For words this bound is at most
`max(left.top, right.top) × (1 + min(left.len, right.len))`.

`new_map` and `new_set` retain the requested reserve and return the
new owner on success. Their contracts account for allocation denial
and release of partial storage. `finish` releases an empty map's
backing. If any pair remains, it refuses and returns the same map with
memory unchanged.

`shrink` and `fit` preserve the order of set residents. When the
minimum is below the current capacity, `shrink` selects the least
legal capacity that accommodates both the minimum and the residents.
Otherwise it leaves storage alone. `fit` uses a minimum of zero.
If allocation fails, the caller keeps the original set. On a move,
the loop skips holes and writes consecutive residents to the new
storage. Dense growth keeps the slot indices. Both paths build their
new directory by linking each key at the head of its hash chain.
The shrink bound counts visited slots, including holes.

Select `held` to check a lookup that lends an owner. The
[word-key probe](../Vive/Core/Reference/Library/WordMap/Candidate.lean)
visits the first matching bucket or stops at a vacancy. The
[lookup model](../Vive/Core/Reference/Library/WordMap/Borrow.lean)
allows an arbitrary stored value for each distinct word key.
It covers `contains`, `get` and `get_key_value` without changing
either input or memory. Key membership follows from the table's
placement and reachability invariant. Use `copy_word` to check a
caller that copies a stored word into its return slot.

Select `pop_pair` to check removal of an owning value. The
[removal model](../Vive/Core/Reference/Library/WordMap/Remove/Model.lean)
covers `remove_entry` and `remove` for the same word-key tables.
A miss keeps the original table. On a hit the caller takes the value,
and the worker scans forward from the vacancy until it finds an empty
bucket. It moves a pair only when a search from that key’s home bucket
would cross the vacancy. The pair’s old position becomes the new vacancy.
This [repair](../Vive/Core/Reference/Library/WordMap/Remove/Close/Kernel.lean)
takes at most `18 × w + 1` Reference instructions for a table of width `w`.
Every other binding, the capacity and memory are unchanged.
Use `pop` for a caller that assigns the removed word to its return slot.

Use `reserve_values` to check growth for a map with owning values.
The [resize model](../Vive/Core/Reference/Library/WordMap/Size/Model.lean)
also covers `shrink_to` and `shrink_to_fit` for word keys and any
admitted value type. If the width changes, the
[rehash loop](../Vive/Core/Reference/Library/WordMap/Rehash/Kernel.lean)
moves whole buckets to the new backing, preserving every binding.
Denial keeps the old table and records the failed allocation.

The `absent` caller inverts the membership result, so its export
omits that claim. See [proof coverage](../design/checked-declarations.md#check-proof-coverage)
for the other guarantees and native trust assumptions.

The [Lean check](../../proofs/lean/checks/WordHash.lean) covers the
registered word and owner workers and their direct callers, including
maps from words to owners and from owners to words. From `proofs/lean`, run

```sh
VIVE_LIBRARY_ROOT=$(cd ../.. && pwd) lake lean checks/WordHash.lean
```

## Check lookup by an owner key

Run this command from the repository root.

```sh
core/.lake/build/bin/vive coverage core/tests/integration/tooling/hash.vive find_resident
```

In `proofs.librarySemantics`, the [lookup model](../Vive/Core/Reference/Library/OwnerMap/Lookup.lean)
compares the words in the query with the contents of each key.
`get_key_value` lends the stored key and value even if the query
is a separate allocation. `get` lends just the value. `contains`
reports membership. Select `read_count` for a word copied from
a map with owner keys. All four preserve the map, query and memory.
`reversed_resident` swaps the two loans and omits the claim.

The [table invariant](../Vive/Core/Reference/Library/OwnerMap/Model.lean)
requires distinct key contents, word-sized lengths, correct cached hashes,
legal capacity, bounded load and reachability from each key’s home bucket.
The [probe](../Vive/Core/Reference/Library/OwnerMap/Probe.lean) keeps
searching past a different key with the same digest. Its Reference
instruction bound uses `n + d + (1 + n) × c`, where `n` is the number
of words in the query, `d` is the number of skipped buckets and `c`
counts skipped buckets with the same digest. The
[search proof](../Vive/Core/Reference/Library/MapProbe/Search.lean)
relates the stopping position to a full scan by key contents.

Select `remove_pair` for `remove_entry`, which transfers the
matching resident key and value. Select `remove_count` for
`remove`, which releases the resident key and returns its value.
Both keep the query and refuse a miss without changing anything.
The [removal proof](../Vive/Core/Reference/Library/OwnerMap/Erase.lean)
shows that shifting complete buckets restores reachability, preserves
capacity and leaves every other lookup unchanged, including allocation
identities. The instruction bound charges the larger of the probe
work above and the table width. `exchange_pair` swaps the two
returned owners and omits the claim.

Select `grow_keys`, `trim_keys` or `fit_keys` for `reserve`,
`shrink_to` or `shrink_to_fit`. Owner keys use their cached structural
digest and the new mask on relocation. The [resize proof](../Vive/Core/Reference/Library/OwnerMap/Resize.lean)
preserves every resident allocation and lookup by contents through
growth, shrinkage and refusal. The same capacity choice and Reference
allocation effects as for word keys apply.

Select `open_owner` for `occupied_open`. A hit transfers the
stored value and an occupied ticket holding the resident key. A miss
refuses and returns the map. Both retain the borrowed query.
Select `offer_owner` for `entry` with a transferred candidate.
On a hit it releases the candidate and returns the occupied ticket
and value. On a miss the vacant ticket keeps the candidate.
The [ticket model](../Vive/Core/Reference/Library/WordMap/Entry.lean)
records the cached hash and position. `withdraw_owner` checks
`occupied_remove`, which returns the stored key and repairs the
map without searching again.

Select `install_owner` to check `vacant_insert`. On refusal it returns
the same ticket and proposed value, so the caller can retry or call
`vacant_close` to retrieve the candidate.

For an owning write, select one of these callers.

| Caller | Operation | If the key is present |
| --- | --- | --- |
| `insert_key` | `try_insert` | Refuses and returns both proposals |
| `offer_pair` | `insert_if_absent` | Releases the proposed value, then the proposed key, and returns zero |
| `put_key` | `put` | Replaces the value, then releases its predecessor and the proposed key |
| `obtain_count` | `copy_or_insert` | Releases the proposed key and returns the stored word |

All four keep the stored key allocation on a hit. A new key takes
the first reachable vacancy, growing the table only when needed.
Allocation refusal preserves the input owners and map. The
[write proof](../Vive/Core/Reference/Library/OwnerMap/Write.lean)
shows that every other query still finds the same pair. The bound
uses the largest of the structural probe work, rehash work and
final probe depth. `swap_offer` reverses the proposals and omits
the claim.

For a set of owners, select `member`. The
[set lookup](../Vive/Core/Reference/Library/WordSet/Read/Model.lean)
proves `get` and `contains` for distinct contents, word-sized key
lengths and a [consistent directory](../Vive/Core/Reference/Library/OwnerSet/Model.lean).
Every resident must belong to its hash chain, each hole below the high
water mark to the free list, and the directory must fit three words
per capacity slot. The Reference bound uses `n + (1 + n) × d`,
where `d` counts skipped residents in the selected chain. For a word
key the bound uses only `d`, even if other chains are long. The whole
set and its memory are preserved. On a hit the proof resolves
the query to the resident allocation. It shows that both keys reach
the same predecessor link and slot. `get` lends that resident.
The `echo_query` caller lends the query instead and omits the claim.

Select `remove_member` to check `members.take` and `erase_member` for
`members.erase` on the same set. Both refuse an absent query and keep
the original set. On a hit, `take` transfers the resident allocation,
while `erase` releases it. The
[removal proof](../Vive/Core/Reference/Library/OwnerSet/Erase.lean)
shows that the query is absent afterward, every other key stays in
its original slot and the removed slot becomes the first reusable
hole. Both operations preserve the query, capacity and directory
invariant.

Select `grow_members` to check `members.reserve`. It preserves
resident order and accounts for both allocation attempts when the
directory and storage must move. An overflowing request refuses
without moving any resident.

The three set writes differ when a resident has the same contents.

| Caller | Operation | Result on a hit |
| --- | --- | --- |
| `add_member` | `try_insert` | Refuses and returns the offered key |
| `offer_member` | `insert_if_absent` | Releases the offer, keeps the resident and returns zero |
| `replace_member` | `replace` | Transfers the old resident and stores the offer in the same slot |

On a miss they reuse the first hole or extend the occupied prefix,
growing only if necessary. Refusal preserves the set and offer.
The [write proof](../Vive/Core/Reference/Library/OwnerSet/Write.lean)
identifies the winner by allocation and preserves other lookups.
The bound uses the larger of the query and rehash work.
`omit_member` overwrites the insertion result and omits the claim.

Select `trim_members` for `members.shrink_to` or `fit_members` for
`members.shrink_to_fit`. The capacity must be zero or a power of two
of at least four. A rejected allocation leaves the set intact. A
successful move compacts holes and rebuilds the bucket chains, keeping
the same residents in physical order. The
[resize proof](../Vive/Core/Reference/Library/OwnerSet/Resize.lean)
preserves every lookup by contents, including the resident identity.
The Reference bound adds the total length of the resident keys to
the old high water mark because the move hashes each key once.

## Check a record key

Use the [coverage command](#check-lookup-by-an-owner-key) and select
`find_packed`, `put_packed` or `take_packed` for a map lookup,
map update or set removal with a `PackedBytes` key. The
[record model](../Vive/Core/Reference/Library/ContentKey.lean) compares
both the owned words and the byte count, so a trailing zero byte can
distinguish two keys with identical stored words. A lookup lends the
resident pair and set removal returns the stored key. Replacing a map
value keeps the resident key and releases the offered key.

Select `has_label` for a `Label<owner>` whose second field is a
category. `has_nonzero_label` adds a refusal for category zero, so it
omits the membership claim.

The reader also handles signed and unsigned integer keys and records
built from words, integers, owners and nested records. Select
`has_code` for an `i16` set, `save_packet` for a map write or
`take_packet` for set removal. The packet stores a signed code and an
octet inside a record, followed by two owners. Reserving a table
can use cached hashes alone. A key containing a variant, as in
`reserve_color`, still falls outside this structural model.

The reader checks the selected [hash](../Vive/Core/Reference/Library/ProductKey/Fold.lean)
and [equality](../Vive/Core/Reference/Library/ProductKey/Equal.lean)
workers when the operation uses them. The
[integer test](../Vive/Core/Reference/Library/ProductKey/Integer/Equal.lean)
reads both borrowed keys and compares their decoded values. The
[hash input](../Vive/Core/Reference/Library/ProductKey/Domain.lean)
contains each integer's bits and each owner's length followed by its
words, in field order. Within a layout, this sequence identifies the
field values, even if two owners are adjacent. Different sequences can
still have the same digest. In the
[probe bound](#check-lookup-by-an-owner-key), key length counts the
words in all owners.

For a value with an integer type or a record that derives `copy`,
select `read_code`, `read_stamp` or `obtain_stamp`. The
[copy model](../Vive/Core/Reference/Library/Adapter/Snapshot.lean)
tracks the declared representation when the caller assigns an integer.
For `copy_or_insert`, releasing a temporary copy must leave memory
unchanged. This holds for a record when it holds for each field. The
[write proof](../Vive/Core/Reference/Library/WordMap/Write/Model.lean)
shows that successful `copy_or_insert` returns the complete value
in the final bucket. `coded_stamp` refuses a stored zero code, so it
cannot claim the same result as `read_stamp`.

Borrowed byte queries
such as `get_bytes` use a different worker.

## Check packed bytes

Use the [coverage command](#check-lookup-by-an-owner-key) with the callers below.

Select `make_key` to check
[construction from a byte window](../Vive/Core/Reference/Library/PackedKey/From/Read.lean).
If the offset plus count exceeds the source length, construction refuses
before allocating. Otherwise the [model](../Vive/Core/Reference/Library/PackedKey/From/Model.lean)
accounts for admission or refusal of the word storage. Success produces a
fresh key with the requested byte count. Reading each octet gives the
original byte at the window offset plus the octet index.

The `zero_key` caller checks [zero-filled construction](../Vive/Core/Reference/Library/PackedKey/Zero.lean).
Select `key_size` for the stored byte count or `key_byte` to check
[indexed access](../Vive/Core/Reference/Library/PackedKey/Element/Read.lean).
An index at or past the count refuses without changing the key or memory.

Select `starts_key` to check [prefix membership](../Vive/Core/Reference/Library/PackedKey/Starts/Model.lean).
It ignores padding in both keys, and an empty prefix always matches.
`key_ascii` returns the index of the [first non-ASCII byte](../Vive/Core/Reference/Library/PackedKey/Ascii/Model.lean)
from `start` up to but excluding `limit`. It returns `limit` for
an empty or entirely ASCII interval. It refuses reversed or
out-of-range intervals.

Select `write_key` or `write_part` to check
[writing a complete key or a byte prefix](../Vive/Core/Reference/Library/PackedKey/Export/Model.lean)
into a backed, writable byte view. The [worker](../Vive/Core/Reference/Library/PackedKey/Export/Read.lean)
validates the entire window before changing memory. A successful
write preserves the key, the view and every byte outside that window.

Select `copy_region` to check an
[interval copy between two packed keys](../Vive/Core/Reference/Library/PackedKey/Copy/Model.lean).
Both intervals must fit. The copy keeps the destination length and
every byte outside its interval. The last partial word may move whole
when both intervals reach their ends and that source word is aligned.
[Zero padding stays zero](../Vive/Core/Reference/Library/PackedKey/Copy/Block.lean)
if both keys were padded. Refusal leaves both keys unchanged.

Select `key_prefix` for a nonempty interval of packed bytes. The
[returned word](../Vive/Core/Reference/Library/PackedKey/Prefix/Model.lean)
contains the first eight bytes in big-endian order, padded with zeros
on the right if the interval is shorter. `change_byte` and
`change_prefix` check [single-byte](../Vive/Core/Reference/Library/PackedKey/SetByte/Model.lean)
and [word-prefix](../Vive/Core/Reference/Library/PackedKey/Edit/Model.lean)
edits, including writes across a word boundary. Invalid edits preserve
the original key. Successful edits keep its length, other bytes and
padding. [Growth](../Vive/Core/Reference/Library/PackedKey/Grow/Model.lean)
in `grow_key` keeps existing bytes and requests only additional words.
If the old padding is zero, every newly exposed byte is zero.

Select `hash_view` and `matches_view` to check the digest and equality
of a borrowed byte view. The [encoding](../Vive/Core/Reference/Library/PackedKey/Query.lean)
packs eight bytes per word in big-endian order and pads the last word with
zeros. Two encoded keys compare equal exactly when their original lengths
and every byte agree. Allocation identity does not enter the comparison.

To inspect the byte worker directly, run
`./vive coverage core/std/packed_bytes.vive packed_bytes_hash` from
the repository root.

The selected [digest](../Vive/Core/Reference/Library/PackedKey/BytesHash/Read.lean)
equals the structural hash of that encoding. The
[comparison](../Vive/Core/Reference/Library/PackedKey/BytesMatch/Read.lean)
requires a resident with exactly `ceil(byte count / 8)` words. Both
operations accept arbitrary backed bytes, allocate nothing and preserve
their borrowed inputs. The instruction bounds count complete eight-byte
packets. For `packed_eq_bytes` and `packed_starts_with`, the caller
can return the Boolean or its numeric value. The checker follows both
answers. A caller that refuses empty queries, such as `matches_nonempty`,
does not receive the unconditional claim.

### Locate or remove a resident by byte query

Select `resident_view` to [lend the matching key and value](../Vive/Core/Reference/Library/PackedKey/Borrow/Model.lean).
`read_view` lends the value, `copy_view` copies a word and
`stamp_view` copies the complete two-field record. Select `remove_code`
to check that removal forwards an `i16` resident unchanged. The
[probe](../Vive/Core/Reference/Library/PackedKey/Probe.lean)
models a valid map of packed keys with the word count above. It compares
the full key whenever two cached digests agree. A miss leaves the map
and query intact. These reads need no allocation.

`take_view` [removes the resident pair](../Vive/Core/Reference/Library/PackedKey/Erase/Model.lean).
`remove_view` returns the value and releases the stored key. Both use
the same bucket repair as a resident-key removal. The probe bound
counts query words, skipped buckets and earlier equal digests. Removal
uses the larger of that work and the table width. An extra refusal such
as `remove_nonempty` omits the claim.

For a set, select `borrow_member_view`, `take_member_view` or
`erase_member_view`. The [chain lookup](../Vive/Core/Reference/Library/PackedKey/Set/Model.lean)
checks each visited resident against the same encoded query. A successful
[take or erase](../Vive/Core/Reference/Library/PackedKey/Set/Action.lean)
recycles its slot, transfers or releases the original key and keeps all
other residents. A miss leaves the set and memory unchanged. The bound
counts query words and skipped chain members.

### Write a byte key

Use `store_view` to check [writing a borrowed key](../Vive/Core/Reference/Library/PackedKey/Put/Model.lean).
Packing requests a fresh owner before the map searches for the key, so
even a replacement can refuse. On a hit the map retains the original key
and releases the packed copy and old value. If growth refuses, the
adapter releases the copy and returns the proposal. The model records
both requests and their allocation effects. `store_nonempty` adds an
early refusal and omits the claim.

### Look up or write a text key

Select `store_text` to check [validation before storage](../Vive/Core/Reference/Library/PackedKey/Text/Model.lean).
Malformed UTF-8 leaves the map, offered value and memory unchanged.
Valid input goes through the byte writer, including its possible
allocation refusals. The bound adds validation work for the byte length.

`read_text` [lends the matching value](../Vive/Core/Reference/Library/PackedKey/TextView/Model.lean).
The [projection](../Vive/Core/Reference/Library/PackedKey/TextView/String.lean)
reads all initialized bytes of the string and preserves them in the
Reference machine’s immutable view. It leaves the string, map and memory
unchanged on a hit or a miss. The instruction bound counts the same
probe work as `read_view`.

## Check shared set iteration

Use `new_owned` in the same coverage command to check a set of owners.
Map and set initialization create empty storage, so the allocation
and refusal proofs apply to any admitted key and value type.
The [set model](../Vive/Core/Reference/Library/SetInto/Model.lean) also
checks `len`, `capacity`, `is_empty` and disposal for any resident type.
Select `clear_set` to check a [set clear](../Vive/Core/Reference/Library/SetInto/Finish.lean).
It releases residents in ascending slot order and retains both allocations.
It clears the heads of a populated directory and resets the high water
mark and free list. The `std.owned_hash_set.set_drop` worker releases
the directory and visits residents in descending slot order.

Use `walk`, `remaining` and `advance` for borrowed iteration.
The [shared set model](../Vive/Core/Reference/Library/SetScan/Model.lean)
covers arbitrary key types, including owners. It models the live count
as the number of occupied slots below the high-water mark. Each
successful `advance` borrows the first unvisited key, skips holes and
leaves exactly the remaining suffix. At exhaustion the iterator stays
unchanged. The set, all its residents and memory are preserved.

Use `seek` to check a physical slot cursor. On a hit the cursor
moves just past the resident. On exhaustion it moves to the high-water
mark if it started below it. A cursor already beyond the mark stays
put. The instruction bound counts slots up to and including the
first resident, or through the end of the suffix on a miss.
`rewind` changes the returned cursor, so it omits this claim.

The [lazy set operations](#visit-a-union-intersection-or-difference)
use an owning slot cursor. Select `open_slots`, `visit_slot`,
`return_slot` and `close_slots` to check these four workers.
The [visit proof](../Vive/Core/Reference/Library/SetScan/Visit.lean)
uses the same scan and instruction-bound unit as `seek`. A hit moves
the resident into a visit. Closing that visit puts it back into the
vacated slot and restores the entire set, with the cursor one slot
past the restored resident. A miss preserves the set, and repeated misses leave
the cursor at the end. `skip_slot` advances twice and omits the
single-step claim.

## Check lazy set operations

Select `union_members`, `intersection_members`, `difference_members`
or `symmetric_difference_members` to check how each operation starts.
The [iterator model](../Vive/Core/Reference/Library/WordSet/Algebra/Edges.lean)
records the operation and starts at slot zero of the left set.
`end_visit` restores the original key in the active set and keeps
the same pass. `end_algebra` recovers the inputs in argument order,
including during the right-only pass. `reverse_inputs` swaps those
outputs and omits the claim. These endpoints work for arbitrary residents.

Select `visit_number` for word keys or `visit_member` for owner keys.
For two valid sets, the [selection proof](../Vive/Core/Reference/Library/WordSet/Algebra/Selection.lean)
shows that each step visits the first remaining key of the requested
operation. Closing the visit leaves exactly the unread suffix.
Owner keys match by contents. Union and intersection visit the original
left resident for a shared key. The [result proof](../Vive/Core/Reference/Library/WordSet/Algebra/Result.lean)
rules out duplicate keys and places an exhausted iterator at the end
of its final pass. `skip_member` advances twice and omits the claim.

The instruction bound counts each cursor step, the slots it scans
and any membership query it makes in the opposite set. Union skips
membership checks on the left pass. For a key of length `n` and
`s` skipped bucket residents, query work is `n + (1+n) × s`.
Use `n = 0` for a word key.

## Check set filtering

Use `filter_members` to check a scan that takes the set.
It follows each bucket chain in order. The
[scan proof](../Vive/Core/Reference/Library/WordSet/Filter/Remaining.lean)
shows that the initial scan covers every occupied slot exactly once.
An empty set starts at the end even if it has spare capacity.

`next_probe` returns the next resident's probe or, on exhaustion,
the scan at the end. Its Reference bound counts the buckets skipped.
`probe_key` borrows the actual resident. `keep_key` moves past it.
`extract_key` transfers it and makes its slot reusable. The link before
the slot now points to its former successor. Either decision leaves
the same unread slots in the same order.
`stop_filter` returns the set, including any unvisited keys.

The [filter model](../Vive/Core/Reference/Library/WordSet/Filter/Model.lean)
allows any resident type. For example, `extract_tag` transfers a
record with an owner field. These operations preserve memory and
never rehash a key. `skip_probe` keeps the first key and steps again, so
it omits the single-step claim.

## Check consuming set iteration

Select `transfer` to check a caller of `into_next` with owning keys.
The [consuming model](../Vive/Core/Reference/Library/SetInto/Model.lean)
covers arbitrary keys. `into_iter` releases the directory when it
takes the set. A successful step transfers the first remaining
resident, clears its slot and leaves all later residents in place.
The instruction bound counts slots through that resident. On
exhaustion no slots are visited and the iterator stays unchanged.
`into_release_empty` releases the backing only after the last key
has left. The `skip` caller drops the first key and steps again,
so it omits the single-step claim.

A drain keeps the directory and starts at the same position.
`drain_next` transfers a key in the same way. Use `recover` to check
[`drain_finish_empty`](../Vive/Core/Reference/Library/SetInto/Finish.lean),
which refuses with the drain intact while any key remains.
`discard_rest` instead calls [`drain_close`](../Vive/Core/Reference/Library/SetInto/Dispose.lean).
Its Reference memory result releases the unvisited keys in slot order.
If the keys require explicit settlement, transfer them one at a time
with `drain_next` and call `drain_finish_empty` after the last key.
On success, `drain_finish_empty` and `drain_close` return an empty set
with its original capacity and allocations. All bucket heads are zero.
The worker clears them if the drain started with residents. For an empty
input set, the heads must already be zero. The directory
and mask must match the capacity, with three words per slot fitting
in the word range.

Select `discard_set` for [explicit disposal](../Vive/Core/Reference/Library/SetInto/Discard.lean).
`members.drain_discard` releases the unread keys in increasing slot order,
then the backing and the directory. It does not rebuild the bucket heads.
`members.into_discard` uses the same key order and releases the backing.
The Reference bound counts remaining keys and slots at or after the cursor.

## Check shared map iteration

Select `pairs` or `next_pair` to check a map with owning keys and
values. The [iterator model](../Vive/Core/Reference/Library/MapScan/Shared.lean)
also covers key and value projections, cloning and reading the
remaining length. Every successful step lends the requested fields
of the first unvisited pair in bucket order. A cloned iterator starts
at the same position. Exhaustion preserves the iterator, and every
operation retains the map, all pairs and memory.

The [mask proof](../Vive/Core/Reference/Library/MapScan/Mask.lean)
relates the cached occupancy bits to the unvisited suffix. The step
bound counts newly loaded groups of 64 buckets. A resident already
in the cache needs no new group.

Select `bucket` to check a [physical cursor](../Vive/Core/Reference/Library/MapScan/Model.lean).
It advances just past the first occupied bucket. On a miss it moves
to capacity unless it was already farther along. The Reference machine
counts `slots.find` as one instruction regardless of how many holes
it scans. `swapped` returns the two loans in reverse order and omits
this claim.

## Check mutable map visits

Select `edit_pairs` or `edit_values` to check the start of a
[mutable iterator](#edit-or-extract-a-pair). Both start at bucket zero
with the full resident count. `pairs_left` reads the remaining count.
`visit_pair` and `visit_value` transfer the first unread value and a
visit holding its key, cached hash and vacant bucket. Only the pair
visit allows `pair_key`. A miss returns the same iterator.
`changed_value` alters the result and omits the transfer claim.

The [mutable visit proof](../Vive/Core/Reference/Library/MapScan/Mutable.lean)
connects the step to `put_pair`. Putting back the original value
restores the entire table. A replacement changes only the visited
value. The remaining pairs form the same unread suffix in either
case, even if the position wraps to zero after the last bucket.
`end_edit` returns the table at any point between visits. As in a
shared scan, the Reference bound counts `slots.find` as one instruction.

`filter_pairs`, `filter_key`, `keep_pair` and `end_filter` check
the [filter endpoints](../Vive/Core/Reference/Library/MapEntry.lean).
Restoration into an occupied or out-of-range bucket refuses with
both the original visit and the offered value.

Select `next_match` or `next_count` to check how a filter visits
owner or word keys in a valid table. The [cursor proof](../Vive/Core/Reference/Library/WordMap/Filter/Cursor.lean)
starts just after the highest vacant bucket. The initial scan covers
every pair once, including clusters that wrap around bucket zero.
A miss returns the same exhausted filter. On a hit, the
[restoration proof](../Vive/Core/Reference/Library/WordMap/Filter/Keep.lean)
connects the visit to `keep_pair`. An original or replacement value
goes into that bucket, and the scan continues with exactly the
unread suffix. The bound counts the initial backward vacancy search
and forward bucket probes. `changed_count` changes the returned
value and omits the step claim.

Select `extract_pair` for an owner key or `extract_id` for a word key.
Both take a filter visit and return the scan and the original key.
The [extraction proof](../Vive/Core/Reference/Library/WordMap/Filter/Extract.lean)
uses a vacancy from before the filter began. Deletion may move a
later pair into the vacated bucket, so the scan resumes there.
[Backshift](../Vive/Core/Reference/Library/WordMap/Filter/Repair.lean)
preserves the initial vacancy and every unread pair, though their
order can change. The bound counts table width. `changed_id` alters
the returned key and omits the extraction claim.

## Check consuming map iteration

Run this command from the repository root.

```sh
core/.lake/build/bin/vive coverage core/tests/integration/tooling/hash.vive take_pair
```

Read `proofs.librarySemantics` in the export. The
[consuming map model](../Vive/Core/Reference/Library/MapInto/Transfer.lean)
allows arbitrary keys and values. It assumes a correct resident count
and no occupied bucket before the cursor. Its
[step proof](../Vive/Core/Reference/Library/MapInto/Cursor.lean) shows
that removing the first pair preserves the unread suffix in order.
On exhaustion the cursor is unchanged. The pair worker checks the
current bucket and searches past it only if vacant. The
[reader](../Vive/Core/Reference/Library/MapInto/Reader.lean) follows
all three paths through the selected worker. For this SDK it derives
a 12-step Reference bound, counting `slots.find` as one instruction.
Native work depends on the distance to the next occupied bucket.

Use `take_words` to check a caller that assigns each transferred word
to a fresh register. The [caller proof](../Vive/Core/Reference/Library/MapInto/Forward.lean)
uses the same transfer as for owning values. The
[word-key table model](../Vive/Core/Reference/Library/WordMap/Physical.lean)
identifies this row and its unread suffix with the physical buckets
used for lookup. Disposing word pairs leaves memory unchanged until
the backing is released.

Use `usable` to check the map before opening a cursor. Its usable
capacity is the bucket count minus one quarter of that count rounded
down. The same model checks `len`, `is_empty` and `release_empty`.
A nonempty map refuses `release_empty` and keeps every pair and its
backing. The `std.owned_map_core.map_drop` worker consumes a disposable
map, releasing its backing and each value before its key in descending
bucket order.

Use `clear_owned` to check a map clear. The
[sparse sweep](../Vive/Core/Reference/Library/MapInto/Clear.lean) keeps
the mask and backing, visits occupied buckets in ascending order and
releases each value before its key. Its Reference instruction bound
grows with the resident count.

Use `take_key` to check disposal of the companion value and `recover_map`
to check that only an exhausted drain returns its backing as an empty map.
The [reader](../Vive/Core/Reference/Library/MapInto/Reader.lean) checks
the selected calls, both exits and the resulting memory. A caller that
interchanges the two owners, such as `swapped_pair`, does not satisfy
the pair-transfer contract. These guarantees concern the Reference machine.

Use `clear_drain` to check an early `drain_close`. The
[loop proof](../Vive/Core/Reference/Library/MapInto/Dispose.lean)
releases each unread key before its value, in ascending bucket order.
It returns an empty map with the original capacity. Select `discard_map`
to check `table.drain_discard`. It delegates to `table.into_discard`,
which releases the backing after those same ordered drops. Their
Reference instruction bounds grow with the unread count.
Dropping a disposable iterator directly follows the storage disposer
in reverse order.

## Carrying a loan

To return a field together with its revision, the store declares the type
of the shared map after `anchored`. Its `search` procedure returns
`Search<T>@map`, naming the specific view from which the field came.

```vive
pub opaque record Hit<T> anchored Index<T> value:&T revision:word
pub sealed variant Search<T> anchored Index<T> = Found row:Hit<T> | Missing
```

On a hit, the provider writes `return Found(Hit(&row.payload, row.revision))`.
The result declaration `Search<T>@map` gives the fresh `Hit<T>` the same view.
On a miss, the provider returns `Missing()`. In the consumer's `Found(hit)`
arm, `field version := db.read_hit(view, move hit)` unpacks the record.
The field stays tied to `view` after the query closes. The checker traces
each packed loan back to the declared view. The anchor occupies no runtime
storage. A match on an owned variant transfers the fields bound in that arm.
A match on a reference lends them.
[Construct and unpack the hit](../tests/integration/typed_modules/store.vive) · [Match the result](../tests/integration/typed_modules/consumer.vive)

## Edit several entries together

`disjoint(map,queries)` takes the map and returns a handle plus `slots<V>`
in query order. A hit moves the resident value into its slot. A miss leaves
the slot vacant. For example, querying keys `[a, missing, b]` gives values
at positions 0 and 2. Repeated hits on the same entry or an allocation
failure return the original map. Repeated misses are allowed.

Swap or replace the selected values, then call `restore(held,values)` with
exactly the original positions occupied. If the example has a value at
position 1 and a hole at 2, `restore` returns both the handle and slots for
correction. Successful restoration returns the map with its original keys.
[Batch lookup and recovery examples](../bench/hash-disjoint/README.md)

Select `split_words` or `split_pairs` to check `disjoint` with word or owner
keys. The [Reference model](../Vive/Core/Reference/Library/WordMap/Disjoint/Acquire.lean)
requires a valid table and a slice of query keys whose length fits a word.
It reserves scratch, looks up the queries in the original table and
[rejects duplicate hits](../Vive/Core/Reference/Library/WordMap/Disjoint/Plan/Model.lean)
before reserving the ticket and value stores. Refusal leaves the original
table, queries and number of allocated elements intact. The model records the actual attempts
and scratch release. Success retains two stores with one slot per query.
[Restoring the original values](../Vive/Core/Reference/Library/WordMap/Disjoint/Charges.lean)
reproduces the entire table and the starting number of allocated elements.
`split_nonempty` adds a refusal and omits this claim.

To check restoration, [choose a caller](#check-a-word-operation) such as
`restore_pairs` or `restore_words`. The
[Reference model](../Vive/Core/Reference/Library/MapDisjoint/Model.lean)
requires distinct saved buckets that are still vacant and store capacities
that fit a word. The replacement capacity may differ from the query count.
Success requires [exactly the same occupied positions](../Vive/Core/Reference/Library/MapDisjoint/Domain.lean).
It [returns each replacement](../Vive/Core/Reference/Library/MapDisjoint/Restored.lean)
to its saved bucket with the original key and hash, preserves all other
buckets and releases both capacities. Refusal leaves both inputs and memory
unchanged. `restore_nonempty` refuses empty batches and omits this claim.

## Assign ordinals to borrowed byte strings

Pair an empty `ByteIndex<P>` with a policy `P` that owns the catalog rows.
Implement `ByteQuery` with `Key = word`. Its `digest` hashes the input bytes
and `matches` compares them to the entire spelling at a resident ordinal.
Both methods borrow the policy and query. `matches` also borrows the key.
The index mixes the digest for placement. For [byte queries on an ordinary map](#query-a-record-key-with-bytes), the policy supplies the placement
digest used by the resident key.

For the standard byte pool, run
`./vive coverage core/std/byte_pool.vive byte_key_digest`.
The [checked fold](../Vive/Core/Reference/Library/BytePool/Digest/Read.lean)
preserves the borrowed spelling and memory. Up to seven bytes sit above
a one-byte length tag, so two such spellings have equal digests exactly
when they contain the same bytes. For longer input the last eight bytes
and the length seed a fold over little-endian words. The
[model](../Vive/Core/Reference/Library/BytePool/Digest/Model.lean)
proves that equal spellings always have equal digests. Longer
spellings can collide, so the index still compares the resident bytes.

Implement `ByteBuilder.append` to edit the store and publish one row in
encounter order. It borrows the query and takes the initializer. Complete
fallible preparation before appending a row. On refusal, return the initializer
and keep every existing ordinal valid. The index withdraws the tentative ordinal.
On a hit, `byte_index_intern` skips the builder and returns the old ordinal with
`Retained(initial)`. On a miss it returns the new ordinal and `Published()` after
the append succeeds.

Use `byte_index_get(&index, &names, "one")` to look up an ordinal. To skip repeated hashing,
pass the raw `ByteQuery.digest` result to `byte_index_get_hashed` or
`byte_index_intern_hashed`. Recompute it if the spelling or hashing policy
changes. Both calls still compare keys. The example retries a refused append with
its original owned buffer and reuses a retained buffer after a hit.
[Byte index](byte_index.vive) · [Example](../tests/integration/objects/name_index.vive)

## Keep keys and typed payloads in encounter order

`byte_table_new<P>()` builds an empty table. Its first insertion copies the
spelling into an arena, keeps the payload and assigns ordinal zero. Successive
new spellings receive consecutive ordinals. `byte_table_intern` returns the
ordinal. On a hit it keeps the resident payload and disposes of the incoming
one. `byte_table_put` replaces and disposes of the old payload on a hit. Both
return the incoming payload on refusal.

You can call these operations on the table. For example,
`value := fields.get_hashed("tag" digest)` borrows the value and
`fields.put_hashed("tag" digest, move next)` replaces it.
The full names below also work, including when a local function uses
the same short name.

If you read or replace a key repeatedly, compute `digest = byte_key_digest(key)`
once. Pass `key digest` together to `byte_table_intern_hashed`, `byte_table_get_hashed`
or `byte_table_put_hashed`. The table can grow between calls. If the bytes of
the key change, compute a fresh digest. End the borrow before replacing
its payload, as in the [ordered fields example](../tests/integration/objects/ordered_fields.vive).

`byte_table_get` borrows the payload by spelling. `byte_table_at` borrows the
spelling and payload by ordinal. For an in-place edit, bind
`byte_table_edit_value<P,A>` to a procedure taking the payload and an argument
of type `A`. `byte_table_edit` lends that payload to the procedure. Both exits
preserve its edits. The table owns its index and keys privately.

`byte_table_finish` consumes the table, releases its index and returns the
ordered `BytePool<P>`. Use `key value := rows.at(id)` to
borrow both from one row. An index at or beyond `byte_pool_len(&rows)`
refuses. Use `byte_pool_key` or `byte_pool_value` for one field at a time.
`byte_pool_replace` updates the value in place and disposes of the old one.

If separate owners hold the index and pool during construction, start with
`byte_pool_index<P>(capacity)` and `byte_pool_new<P>()`. Intern into the same
pair for its entire lifetime. Each index entry names the row appended by that
pair. When lookup ends, drop the index and keep the pool. To recover the
initializer on a hit, use `byte_index_intern` with that pair. It returns
`Retained(initial)` on a hit and `Published` on a miss. Reading and finishing
preserve payloads, including linear values.

### Check ordinal coverage

Run `./vive coverage core/tests/integration/tooling/ordinals.vive row`
to check a [typed caller](../tests/integration/tooling/ordinals.vive).
The [pool model](../Vive/Core/Reference/Library/BytePool/Model.lean)
keeps an offset, a byte count and a payload for each live ordinal.
Borrowing the pair refuses a missing row or a spelling outside the
arena. The payload alone needs only a live row. Select `finish` for
the release of the index and transfer of the original pool, or
`allocate` for the index width and allocation decision.

Select `find` for the ordinal or `lookup` for the borrowed payload.
`find_local` lends the index and pool for the lookup and retains both
on either exit. The length readers can borrow local inputs too.
The [index](../Vive/Core/Reference/Library/BytePool/Index/Model.lean)
requires each occupied bucket to name a live row with the right
spelling and mixed digest. A digest hit compares the whole spelling.
`find_cached` and `cached` assume the supplied word is
`byte_key_digest` of the query. These bounds count Reference
instructions. Comparing two byte views is one instruction even when
the native comparison reads many bytes.

Select `prepare` for [reserving](../Vive/Core/Reference/Library/BytePool/Reserve/Model.lean)
additional rows and bytes. The row reservation happens first. If
the byte reservation fails, the pool keeps its live contents and
any newly reserved row capacity. Select `replace` to check the
[exchange](../Vive/Core/Reference/Library/BytePool/Replace/Model.lean)
at an ordinal. It releases only the old payload and keeps every spelling.
A missing ordinal returns the proposal unchanged.

Select `offer`, `remember`, `add` or `put` for the index, pool and
table writes. The [index proof](../Vive/Core/Reference/Library/BytePool/Index/Intern/Laws.lean)
also assumes one indexed spelling per live row. If appending fails,
removing the tentative bucket restores the index as it stood **after**
reservation. Both owners can keep additional capacity. Their bindings
and live contents survive, and the caller gets the proposal back.
The [table proof](../Vive/Core/Reference/Library/BytePool/Store/Laws.lean)
uses the complete spelling. Its `payload` theorem says a successful
insertion or replacement returns the new value on the next lookup
of the same spelling. A duplicate intern, a refused write or a different
spelling leaves the lookup result unchanged.
The checked writes use the standard pool's matching and append procedures.

For a user-defined edit, select `revise` and inspect `sourceResidentEdit`.
A present row reaches the bound procedure once. Both exits restore its
result to the row. The claim is conditional on that procedure's execution.

For `revise`, `librarySemantics` also checks the selected
[increment](../Vive/Core/Reference/Library/BytePool/Update.lean).
A missing ID, overflow or a zero result refuses. The
[arithmetic proof](../Vive/Core/Reference/Library/Adapter/Counter.lean)
shows that refusal leaves the count unchanged. The index, other rows and
the increment remain intact. Select `revise_wrapping` for a handler
whose addition wraps. The report retains the conditional edit guarantee
and omits the proof about overflow.

[Byte pool](byte_pool.vive) · [Checked example](../tests/integration/objects/ordered_fields.vive)

## Iteration and draining

For a shared scan, keep one named view of the map.

```vive
view := &map
using cursor := table.iter(view)
left := table.iter_len(view, cursor)
key value := table.iter_next(view, edit cursor)
```

Reading the remaining length leaves the cursor unchanged. Advancing edits
the cursor and lends a key and value from the map. An earlier pair can
stay live while the cursor advances. End the cursor and its loans before
editing the map. For a positional scan, initialize a word to zero and use
`invoke table.scan_next view pos key value ?`. Scan order depends on the
table layout. [Shared iteration guide](borrowed-iteration.md)

To consume a map, call `table.into_iter(move map)`. Each successful
`invoke table.into_next iter key value ?` transfers both owners.
`table.into_len(iter)` counts unread pairs and also accepts an existing
shared reference. `into_release_empty` consumes an exhausted iterator and
returns a nonempty one on refusal. You can drop an iterator early if its
contents permit disposal. The same operations on `std.set` transfer one key
per step.

To reuse the backing, acquire `held := table.drain(move map)`. Each
successful `invoke table.drain_next held key value ?` transfers both owners.
Choose how to handle unread pairs.

| Close | What happens to unread pairs |
| --- | --- |
| `table.drain_finish_empty(move held)` | If any remain, the call refuses and returns the drain. Transfer or settle each pair and retry. |
| `table.drain_close(move held)` | Dispose of the unread pairs. Both types must permit disposal. |

Both successful closes return an empty map with its backing storage.
To give up the allocation, call `table.drain_discard(move held)` or
`members.drain_discard(move held)` for a set. These calls consume the
drain and return no table. They require disposable residents. With
mandatory residents, take every item and finish the empty drain.

The [iteration example](../tests/integration/typed_modules/map_iteration.vive)
reads one of two entries, attempts an empty-only close, takes one pair from
the returned drain, then closes early and checks the restored length.
It scopes `on fail table.drain_discard(move held)` to the calls that
can refuse while the drain is live.

## Running the examples

After the build above, run the consumer and drain examples from the
repository root. The consumer adds a payload of `40` and a revision of `2`
three times, returning `126`. The drain example returns its input, `83`.

```sh
./vive run core/tests/integration/typed_modules/consumer.vive exercise 3
./vive run core/tests/integration/typed_modules/map_iteration.vive run 83
```

For changes to map contracts, run the integration drivers with Python 3.11+
and a C compiler from the repository root.

```sh
./dev build
python3 core/tests/integration/typed_modules/check.py
python3 core/tests/integration/typed_modules/packages.py
```

The first driver compares reference and native results and checks that
invalidating a live loan is rejected. The package driver builds a provider
archive, removes the provider sources, and links a C caller to its consumer.
It checks that 0, 1, and 64 lookups of a prepared string have equal total
allocation counts. It also exercises a numeric reader that narrows a word
to a decimal digit and a Core reader that returns a field through a generic
helper. [Word map histories](../../surface/tests/stdlib/hashmap/README.md) · [Source checks](../tests/integration/typed_modules/check.py) · [Package checks](../tests/integration/typed_modules/packages.py) · [Numeric reader](../tests/integration/typed_modules/reader.vive) · [Core reader](../tests/integration/typed_modules/places.vive)
