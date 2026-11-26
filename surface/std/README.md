# Surface standard modules

Use [`std.map`](../../core/std/map.md) for generic keys and values, borrowed fields, iteration and draining. Select `std = { modules = ["map"] }` under `[dependencies]` in a package and write `import std.map as table;`. The [typed library index](../../core/std/README.md) also covers tasks, OS operations, codecs, fixed integers and C layouts.

The modules below expose value-function contracts. `std.hashmap` specializes in word keys and values. A module with checked provider declarations needs the corresponding Core library, including when a caller uses only a subset of the operations. From the repository root use `./surface/vive check PATH` to check source and `./surface/vive api PATH` to inspect public contracts.

| Module | Public contracts | Operations |
| --- | --- | --- |
| [std.bytes](bytes.vive) | `Count`, `Byte`, view/edit `Bytes` | `fill`, `reverse`, `equal`, `compare` |
| [std.le](le.vive) | `Width`, `Word`, `Error`, explicit view/edit Bytes | Little-endian `read`, `write` |
| [std.utf8](utf8.vive) | `Count`, `Step`, `Validation`, explicit view Bytes | Existing Core UTF-8 `validate`, `valid` |
| [std.words](words.vive) | `Index`, `Value`, `Match`, explicit view Words | Checked `total`, equality `count`, first-match `find` |
| [std.search](search.vive) | `Index`, `Value`, `Bounds`, `Search`, explicit view Words | Sorted unsigned `lower`, `upper`, `find`, `bounds` |
| [std.be](be.vive) | `Width`, `Word`, `Error`, explicit view/edit Bytes | Big-endian `read`, `write` |
| [std.order](order.vive) | Exact caller numeric T; intrinsic Bool predicates | `min`, `max`, `same`, `less`, inclusive `within` |
| [std.vector](vector.vive) | Full-word `Count`/`Value`, opaque `Vector`, explicit outcomes | Owned word-vector construction, length/capacity queries, transfer and splitting, `swap`/`clear`/`truncate`/`dedup`/`resize` edits with the backing retained |
| [std.deque](deque.vive) | Full-word `Count`/`Value`, opaque `Deque`, explicit outcomes | Push/pop at either end, retained length/capacity queries, `reserve`/`reserve_exact` rehash with the identical ring preserved on refusal, `swap`/`remove`/`insert` and `swap_remove_front`/`swap_remove_back` edits in logical order, `rotate`/`make_contiguous`/`truncate`/`clear`/`resize` ring operations, the `Drain` resource (`drain`, `drain_len`, `drain_next`, `drain_next_back`, `drain_finish_empty`, `release_drain`), the consuming `IntoIter` (`into_iter`, `into_next`, `into_next_back`, `into_len`, `release_into`), the borrowed `Iter` (`iter`, `range`, `iter_len`, `iter_next`, `iter_next_back`), copied `get` and `release` |
| [std.hashmap](hashmap.vive) | `Map`, `Key`, `Value`, `Inserted`, `Removal`, explicit view/edit/take Map | `init`, `len`, usable `capacity`, `insert`, `get`, `remove`, `remove_entry`, `take_entry`, `upsert`, `contains`, `is_empty`, `reserve`, `shrink_to`, `shrink_to_fit`, `clear`, the `Drain` resource (`drain`, `drain_len`, `drain_finish_empty`, `release_drain`), the `MapInto` resource (`into_iter`, `into_len`, `release_into`), and `release` |
| [std.hashset](hashset.vive) | `Set`, `Key`, `Value`, `Found`, `Inserted`, explicit view/edit/take Set | `init`, `len`, `capacity`, `contains`, `insert`, `remove`, `take_item`, `clear`, `reserve`, `release` |

`fill` replaces every selected byte and returns the selected length. `reverse`
reverses the selected bytes and returns that length. Empty inputs return zero;
a singleton reverse leaves its byte unchanged. Pass an existing half-open window
to operate on part of the root. Source traps preserve prior effects and publish
no result. The value for fill must satisfy Byte's 0..255 contract before writes.

```vive
module example;
import std.bytes as bytes;
pub paint(edit input:Bytes,value:bytes.Byte)->bytes.Count {
  return bytes.fill(input,value);
}
pub flip(edit input:Bytes,first:bytes.Count,last:bytes.Count)->bytes.Count {
  return bytes.reverse(input[first..last]);
}
```

Place the example in `example.vive` and copy the value module under the entry directory. Use Lake from the pinned Core toolchain.

```sh
mkdir -p /path/to/project/std
cp surface/std/bytes.vive /path/to/project/std/bytes.vive
./surface/vive check /path/to/project/example.vive --core-library core/std/byte_order.vive --core-query compiled
```

The public `equal` and `compare` calls borrow both inputs. Equality compares length and contents. Lexicographic comparison returns 0 for less, 1 for equal and 2 for greater. The checker validates their private provider declarations even if the application calls only `fill` or `reverse`. The provider does not grant edit authority to a read-only input. See the [comparison cases](../tests/stdlib/bytes-comparison/QUALIFIED.md).

[Independent qualification](../tests/stdlib/bytes/README.md) records the frozen
answers, exact module bytes, normal tools and actual Core/Reference/native scope.
Original project licensing applies; preserve the repository's LICENSE and NOTICE
when redistributing these sources.

`std.be` handles one through eight leading bytes, including existing caller
windows. Short input/output is ordinary Err(0); a value that cannot fit is
Err(1), with short taking precedence. Neither refusal writes. Invalid widths
or caller windows trap separately. [Field and real consumer qualification](../tests/stdlib/be/README.md)
keeps DefraDB storage policy and FFmpeg FORM policy with their clients.

`std.le` supplies the same explicit field/error policy in little-endian order.
Its domains retain their own nominal identities; equal bounds do not silently
convert std.le values to std.be values. Vendor `std/le.vive` beside your client
and use existing checked windows for offset fields.
[Little-endian qualification](../tests/stdlib/le/README.md) retains the separate
literal, boundary and big-endian distinction histories.

`std.search` finds half-open matching/insertion ranges over an already sorted
readonly word span. Sortedness is a caller precondition, not a checked type.
Window coordinates/results remain relative to the supplied span; empty input
is a successful missing range. [Search qualification](../tests/stdlib/search/README.md)
separates reused original literals from new module/window histories and keeps
complete library source in future cost comparisons.

`std.words` accepts unsorted words. `total` traps on unsigned overflow; it does
not wrap. `count` returns the number equal to the key. `find` returns the first
selected-relative index as `Found(Index)`, or successful `Missing`. Empty inputs
produce zero totals/counts and `Missing`. These ordinary Source helpers preserve
readonly views, checked windows and nominal domains. [Literal full-flow tests](../tests/stdlib/words/README.md)
record their finite qualification; no generic iterator or runtime is added.

`std.utf8` binds Core's existing validator explicitly. `validate` returns
`Ok(byte_length)` or `Err(prefix_bytes,step)`; `valid` returns Bool. Step0 is
ordinary truncation,1 includes an invalid lead/first continuation, and2/3 are
later continuation failures. Invalid encoding is distinct from a trap. Supply
`--core-library core/std/utf8.vive` and pinned `--lake` when compiling its client.
[Independent integration tests](../tests/libraries/utf8/README.md) distinguish
standalone qualification from the later imported-module gate. This validates
UTF-8 encoding; it does not count characters or normalize text.

`std.order` supplies pure numeric operations without converting callers to a
library-owned numeric domain. Min/max return the same exact T. Same/less/within
return intrinsic Bool; within includes both endpoints and is false for reversed
bounds. Every argument of a call must share exact T, including private domains;
equal ranges do not merge nominals. Vendor `std/order.vive` beside the client.
Each definition is self-contained for existing required package transport.
[Manual boundary cases](../tests/stdlib/order/README.md) retain finite signed,
unsigned, range and refusal qualification separately from any performance claim.

## Owned word vectors

`std.vector` uses the checked provider `core/std/vector_transfer.vive`. Vendor
`vector.vive` alongside the application under `std/`, and supply that Core library
when checking or exporting. Its opaque `Vector` has an explicit consuming
`release`; `append` edits two distinct owned collections through the checked
Source forwarding rule. `split_off` retains its original input and returns a
separate vector only on success. Both outcomes require ordinary resource checks.

The module declares word elements and full-word count/value boundaries. These are
library transport contracts. `len(view vec)` returns the checked length without
transferring ownership. Its temporary immutable Core reference ends on either
exit before result guards. A Source view cannot be forwarded for edit or take.
The matching `capacity(view vec)` observes allocated element slots through the
same adapter. `get(view vec,index)` returns a copied word or Empty, keeping its element
reference internal to the checked Core helper. Generic elements and escaping
borrowed views remain separate. The [split qualification](../tests/stdlib/vector/QUALIFIED.md) covers finite
values and allocation cases at its original pins. A separate
[shrink qualification](../tests/stdlib/vector-shrink/QUALIFIED.md) covers eight
finite shrink_to/shrink_to_fit histories and their init/push/pop/release paths,
including contraction refusal, minimum floors, no-op and raw-trap cleanup.
It uses a new contraction-aware observer and both call modes with O0/O2 plus
O1 AddressSanitizer/UndefinedBehaviorSanitizer. Reserve and append gain no runtime
credit from that cohort; previous append evidence remains separate. That historical shrink cohort adds no credit for the later length connector.

The [length-query qualification](../tests/stdlib/vector-views/QUALIFIED.md) covers
call-scoped immutable reads between mutations, across append/split and before a
trapping result guard. Its six main histories and separate raw guard keep their
own Source/tool pins; runtime length refusal remains unexecuted.

The [capacity qualification](../tests/stdlib/vector-capacity/QUALIFIED.md) covers
six empty/reserve/shrink/refusal histories, with library source pinned separately
from unchanged compiler tools. Capacity is measured in element slots.

The [indexed-read qualification](../tests/stdlib/vector-get/QUALIFIED.md) covers
copied values surviving resident mutation and ordinary empty/spare/end/MAX-index
refusal, with later mutation and cleanup. The optional raw-guard recipe is unrun.

`find(view vec,key)` is written in ordinary Source using `len`, `get` and a
`while` loop. It returns `Search`: the first matching `Found(Count)`, `Missing`,
or explicit `ReadRefused`. The vector remains available for later mutation.

The [Source search qualification](../tests/stdlib/vector-find/QUALIFIED.md) records
eight finite histories, including a stored and returned full-word key. ReadRefused
with the normal checked providers remains unexecuted.

`insert(edit vec,index,item)` preserves order and permits insertion at the live
end. `remove(edit vec,index)` preserves remaining order; `swap_remove` fills the
gap with the last element. Source index/item values remain available after calls.

The [indexed-mutation qualification](../tests/stdlib/vector-mutations/QUALIFIED.md)
records twelve finite order/refusal/snapshot histories under both call modes.
It remains separate from the accumulated regression that precedes these aliases.

`std.vector.replace(edit vec,index,item)` returns the displaced word on Ok.
An index outside the live length reports Empty and preserves the contents.
The caller keeps its original scalar index and item on both exits. A concrete
Core helper exchanges local copies and writes a fresh success-only output; this
does not expose an element loan or change generic owning-element conventions.

## Owned word deque

Vendor `deque.vive` as `std/deque.vive` beside your entry file. Its eight
operations bind existing checked procedures in `core/std/owned_deque.vive`:
`init`, `push_front`, `push_back`, `pop_front`, `pop_back`, `len`, `capacity`
and `release`. Use `--core-library core/std/owned_deque.vive` when checking or
emitting the client. Both pops report `Empty`; refused growth preserves the
existing sequence. Source item arguments are copied scalar snapshots.

`len` and `capacity` borrow the live deque for the call. They do not consume it
or expose a resident reference. A positive requested capacity rounds up to a
power of two, bounded by the Core ring representation; `Count` does not promise
that every representable request can allocate. Finish every live deque with
`release`, including refusal paths. Generic/owning elements and iterators are
outside this module.

`std.deque.get` returns a copied word or ordinary Empty(0); no reference escapes.
[Indexed lookup qualification](../tests/stdlib/deque-get/QUALIFIED.md) preserves
original ring/refusal cases and checks saved copies after front mutation/restore.

`std.hashmap` stores concrete word keys and values with separate Source domains.
`insert` returns `Ok(1)` for a new key, `Ok(0)` for a duplicate, or `Err(0)`
on ordinary refusal. A duplicate preserves the original key and value. Caller
scalar inputs remain usable on both exits. Capacity reports usable entries. Supply
`--core-library core/std/owned_hash_map.vive` when compiling its client.
`get(view map,key)` returns a copied Value on success or Empty(0) for a missing
key. The [insertion qualification](../tests/stdlib/hashmap/QUALIFIED.md) covers
allocation refusal and requirement transport. The
[lookup qualification](../tests/resources/scalar-reference-residents/QUALIFIED.md)
reuses those histories and checks stored values, including duplicate insertion.

`remove(edit map,key)` returns the removed Value or Empty(0). The map remains
usable after either outcome. See the
[removal qualification](../tests/stdlib/hashmap-remove/QUALIFIED.md).

`upsert(edit map,key,value)` replaces a present key in place and inserts an
absent key, returning Done(0) or Refused(0). A refusal retains the map, key
and value. See the
[upsert qualification](../tests/stdlib/hashmap-upsert/QUALIFIED.md).

`reserve(edit map,additional)` grows the backing before insertion.
`shrink_to(edit map,minimum)` / `shrink_to_fit(edit map)` recompute a smaller
backing only when the current live limit exceeds the request and the need
still fits the target; an empty map may drop to no backing at all, and any
nonempty backing keeps at least eight buckets (live capacity six), so a small
map never shrinks and a fitting request rehashes onto the backing it already
has without allocating. Contents survive every rehash, and a refusal retains
the map and its contents. See the
[capacity qualification](../tests/stdlib/hashmap-capacity/QUALIFIED.md).

`swap(edit deq,left,right)` exchanges two logical residents without moving
the ring head or allocating, refusing out-of-range indices before any
mutation and treating equal indices as a no-op success. `remove(edit
deq,index)` preserves order by shifting the hole toward the nearer endpoint
and returns the displaced value or Empty. `insert(edit deq,index,item)`
refuses an index beyond the end before growing or moving any resident and
retains the item and deque on refusal. Core names the formals left, right,
index and item; scalar matching is by name. See the
[deque edit qualification](../tests/stdlib/deque-edits/QUALIFIED.md).

`rotate_left`/`rotate_right` shift the logical order by the requested count
and refuse a count above the length; on a full ring they adjust the head only.
`make_contiguous` reorders in place so the first physical run holds every
resident. `swap_remove_front`/`swap_remove_back` displace the requested
resident, moving the endpoint into the vacancy, and return it or Empty.
`truncate(edit deq,length)` drops the suffix in logical order, leaving a
beyond-end request unchanged. `clear(edit deq)` truncates to zero, resets the
head and retains the backing; its Err arm is unreachable for this checked
word binding. See the
[remainder qualification](../tests/stdlib/deque-remainder/QUALIFIED.md).

`reserve(edit deq,additional)` grows the ring before insertion and
`reserve_exact(edit deq,additional)` lands on the exact required count; the
policy checks the wrapped addition and the ceiling before any allocation, so a
refusal returns the identical ring and a fitting request is a no-op. See the
[reserve qualification](../tests/stdlib/deque-reserve/QUALIFIED.md).

`swap(edit vec,i,j)` exchanges two residents and refuses when either index is
outside the live length before touching any resident. `clear(edit vec)`
truncates to zero retaining the backing without allocating, and
`truncate(edit vec,length)` drops the suffix in order, leaving a beyond-prefix
request unchanged; the clear and truncate Err arms are unreachable for these
checked word bindings. Core names the swap formals i and j and truncate's
formal length; scalar matching is by name. See the
[edit-verb qualification](../tests/stdlib/vector-edits/QUALIFIED.md).

`clear(edit map)` drains every resident without requesting allocation, keeps
the backing and its usable capacity, and leaves the map reusable. Its declared
`Err(Refused(0))` arm is unreachable for this checked word binding, like the
membership queries.

`contains(edit map,key)` reports whether the key is present as Bool and
`is_empty(view map)` reports whether the map holds no resident. Both queries
never allocate; neither has a failure path in the checked word bindings, so
the declared `Err(Refused(0))` arms are unreachable, matching the vacuous
refusal arms of `len` and `capacity`. `contains` declares its owned map
editable because the retained Core probe binding requires it, while
`is_empty` borrows a view.
