# Surface standard modules

The checkout and wheel include value modules for numeric domains, borrowed `Bytes` and `Words`, and collections of unsigned 64-bit words. In a standalone file, `import std.order as o;` uses the bundled module unless the project supplies `std/order.vive` under the entry file’s directory.

In a [package Surface unit](../../core/design/packages.md#select-standard-value-modules), keep the import and add `std = { modules = ["std.order"] }` under `[dependencies]` in `vive.toml`. The dotted name selects the value module and any required provider. For the [Core library](../../core/std/README.md), select a name such as `"utf8"` or `"native/crc32"` and call its public procedures directly.

## Import a value module

The [order client](../tests/stdlib/order/client.vive) defines a `Count` from 0 to 9. Its `run_max` function calls `o.max(a,b)`. Both inputs and the result have the client’s `Count` type, so the caller can use the result anywhere it needs a `Count`.

After [building the compiler](../README.md#start-here), run the client from the repository root.

<!-- vive:run -->
```sh
./surface/vive run surface/tests/stdlib/order/client.vive --entry run_max --inputs '[3,8]'
```

```json
{"value":8,"status":"ok"}
```

Run `vive signature std.order --entry max` to see the generic signature, or query the client with `--entry o.max` for its local spelling. To try a different module, change the import in your client. A local copy must declare the same module name. Include the repository’s [license and notices](../../docs/licensing.md) when redistributing the sources.

A standalone line-based procedure can import the same value modules by name. This procedure returns the sum of the words in `src`.

```vive
import std.words
fn sum(src:span) -> result:word = words.total(src)?
```

The last part of a module name is its qualifier. Write `import std.search as s` to use `s.lower`, or `import std.search` to use `search.lower`. Use a file path such as `import std/search` to call Core procedures directly. The suffix `.vive` is optional on paths containing a slash.

A braced module can use the same import in a value function and call it from a place procedure. The qualifier selects the public member even when a private Core provider uses the same name. Here `count` adds one for valid UTF-8.

```vive
module checked;
import std.utf8;
valid(view text:Bytes) -> Bool => utf8.valid(text);
pub fn count(n:word) -> total:word { total = n +% valid("é")?; }
```

A factory that imports `std.vector as v` can forward `v.init(n)` as `Result[v.Vector,v.Refused]`. The caller can match the result immediately or store it for a later match. On success, the caller owns the vector.

When `std.vector` comes from a package dependency, only the provider can construct that exact result. To return your own `Ok(vec)` or `Err(0)`, declare `pub domain Error = 0..0;` and give the factory the result type `Result[v.Vector,Error]`.

## Choose a module and provider

Some modules declare procedures implemented by a Core source file called a *provider*. A bundled value module selects the provider in the last column. If you import several modules, the compiler checks their providers together. Use `vive check FILE` to check the linked program, or `vive api FILE` to inspect the public Surface contract. A dash means the module supplies all its own definitions.

A project copy of a value module does not select a provider by name. Use `--core-library FILE` to choose a provider explicitly. This replaces the entire inferred selection. The file and its imports must supply every required procedure, even if your entry calls just one. In a line-based file, write `providers local/utf8` before the declarations to select `local/utf8.vive`. An export that still imports a value module uses this directive to preserve your explicit choice. If two import paths share a value module, use the same providers on both paths or select them once in the common caller.

| Task | Surface module | Core provider |
| --- | --- | --- |
| Compare two values of one numeric type | [`std.order`](order.vive) | — |
| Read or write an integer field | [`std.be`](be.vive), [`std.le`](le.vive) | — |
| Fill, reverse or compare byte windows | [`std.bytes`](bytes.vive) | `core/std/byte_order.vive` |
| Validate UTF-8 and locate an error | [`std.utf8`](utf8.vive) | `core/std/utf8.vive` |
| Sum, count or search unsorted words | [`std.words`](words.vive) | — |
| Find a value or its insertion point in sorted words | [`std.search`](search.vive) | `core/std/search.vive` |
| Grow, edit or split a sequence | [`std.vector`](vector.vive) | `core/std/vector_transfer.vive` |
| Push, pop or iterate from either end | [`std.deque`](deque.vive) | `core/std/deque_into_iter.vive` |
| Associate a word key with a word value | [`std.hashmap`](hashmap.vive) | `core/std/owned_hash_map.vive` |
| Track membership of word keys | [`std.hashset`](hashset.vive) | `core/std/owned_hash_set.vive` |

For a stable address across Python or other native calls, use the SDK's
[shared pins](../../core/std/native-services.md#reference-counted-native-storage)
in a native package. `build_body` takes a reservation and borrows a
producer. It returns a strong handle on success and releases the
reservation on refusal.

### Export an operation on a byte window

The [byte client](../tests/stdlib/bytes/client.vive) calls `b.reverse(input[first..last])` with an editable byte span. For input `[10,20,30,40]` and bounds `1..3`, the operation produces `[10,30,20,40]` and returns the window length, 2. The host supplies the byte span at runtime. Run these commands from the repository root to inspect the contract, emit a callable procedure and check it with Core.

<!-- vive:run -->
```sh
project=$(mktemp -d)
client=surface/tests/stdlib/bytes/client.vive
./surface/vive api "$client" --entry window_reverse
./surface/vive emit-core-export "$client" --entry window_reverse --output "$project/reverse.vive"
core/.lake/build/bin/vive check "$project/reverse.vive"
```

The API describes the `edit` parameter. The emitted file imports the checked `byte_order.vive` provider relative to the output directory. Core checks the procedures and their imports. To call the result from C, follow the [native export guide](../BUILDING.md#export-runtime-inputs).

## Compare values and process borrowed inputs

Windows are half-open. `input[first..last]` starts at `first` and ends just before `last`. Indices in a result are relative to that window. Invalid bounds trap before the call. A trap publishes no result, and earlier edits can still be visible. [Surface specification](../spec/SPEC.md)

| Module | What the caller observes |
| --- | --- |
| `std.order` | `min` and `max` return the argument type. `same`, `less` and `within` return `Bool`. The endpoints of `within` are inclusive, and reversed bounds give `false`. All arguments must share the exact numeric type, including for a private domain. [Domain cases](../tests/stdlib/order/README.md) |
| `std.be`, `std.le` | `read` and `write` use the first `width` bytes of the supplied window in big- or little-endian order. Each module has its own `Width` (1–8) and `Word` types. A short window returns `Err(0)` before testing whether the value fits. A value too wide for the field returns `Err(1)`. Both refusals precede the first write. [Big-endian clients](../tests/stdlib/be/README.md) · [Little-endian cases](../tests/stdlib/le/README.md) |
| `std.bytes` | `fill` takes a `Byte` (0–255). `fill` and `reverse` edit the selected bytes and return their count, including zero for an empty window. `equal` compares lengths and contents. `compare` orders the bytes lexicographically and returns 0 for less, 1 for equal or 2 for greater. [Edit cases](../tests/stdlib/bytes/README.md) · [Comparison cases](../tests/stdlib/bytes-comparison/QUALIFIED.md) |
| `std.utf8` | `valid` returns a `Bool`. `validate` returns `Ok(byte_length)` or `Err(prefix_bytes,step)`. The prefix ends just before the first malformed or incomplete sequence. Step 0 means truncation, 1 means an invalid lead or first continuation, and 2 or 3 identifies a later invalid continuation. [Validator cases](../tests/libraries/utf8/README.md) |
| `std.words` | `total` traps on unsigned overflow. `count` reports the number of matches. `find` gives the first `Found(index)` or `Missing`. An empty window gives zero for the sum and count. [Window cases](../tests/stdlib/words/README.md) |
| `std.search` | The caller supplies words in ascending unsigned order, with duplicates allowed. `lower` finds the first index at or above the key, and `upper` the first strictly above it. Either can return the length. `bounds` returns `Found(lower,upper)` for a matching range or `Missing(pos,pos)` at the insertion point. `find` gives `Ok(first_match)` or `Err(insertion_point)`. [Range cases](../tests/stdlib/search/README.md) · [Provider cases](../tests/stdlib/search-provider/QUALIFIED.md) |

## Manage an owned collection

Receive the owner with `match` or a binding such as `Ok(vec) := v.init(4) else return InitRefused();`. A `view` lets a procedure read the collection, an `edit` lets it make changes, and a `take` transfers ownership. Check what each arm owns. For example, `deque.drain` returns a drain on success and the original deque on refusal. [Composing resource calls](../BUILDING.md#compose-resource-and-value-modules)

Each branch must transfer or release every collection it owns. The [vector client](../../examples/stdlib/vector.vive) releases one vector with `_ := v.release(vec);`. Suppose you acquire `left` and then try to acquire `right`. If the second `init` refuses, release `left` before returning. To release both vectors, work in reverse order with `right_done := v.release(right);` then `left_done := v.release(left);`. In a braced value function, `_ :=` binds a local, so using it twice in the same scope gives `S_DUPLICATE`.

### Owned word vectors

Use `push` and `pop` at the end. `get` copies a word, so a later edit can safely replace that element. `find` reports `Found(index)`, `Missing` or `ReadRefused`. `contains` and `is_empty` return a Boolean inside a `Result`. [Indexed reads](../tests/stdlib/vector-get/QUALIFIED.md) · [Search](../tests/stdlib/vector-find/QUALIFIED.md) · [Resident reads](../tests/stdlib/vector-find-resident/QUALIFIED.md) · [Boolean queries](../tests/stdlib/vector-bool-queries/QUALIFIED.md)

- `insert` and `remove` preserve the order of the other elements. `swap_remove` fills the gap with the last element. `replace` returns the displaced word. `swap` exchanges two live positions. `dedup` collapses consecutive equal values. [Indexed edits](../tests/stdlib/vector-mutations/QUALIFIED.md) · [Replacement](../tests/stdlib/vector-replace/QUALIFIED.md)
- `len` counts live words and `capacity` counts allocated slots. `reserve` and `reserve_exact` request space for additional words. `resize` fills new positions with the supplied value or trims the suffix. `truncate` and `clear` keep the allocation. Use `shrink_to` or `shrink_to_fit` to return spare space. [Length](../tests/stdlib/vector-views/QUALIFIED.md) · [Capacity](../tests/stdlib/vector-capacity/QUALIFIED.md) · [Truncation](../tests/stdlib/vector-edits/QUALIFIED.md) · [Shrinking](../tests/stdlib/vector-shrink/QUALIFIED.md)
- `append` edits two distinct vectors. On success the donor is empty and both owners remain live. `split_off` keeps the prefix in the original vector and returns a separately owned suffix on success. [Transfer cases](../tests/stdlib/vector/QUALIFIED.md)

### Owned word deque

Deque indices follow logical order from the front, including across a wrap in storage. `push_front`, `push_back`, `pop_front` and `pop_back` operate at the ends. `get` copies a word. `insert` and `remove` preserve the order of the other words, and `swap_remove_front` or `swap_remove_back` fills a gap from the chosen end. `rotate_left` and `rotate_right` change the logical order. `make_contiguous` keeps the order while rearranging storage. A refused `reserve` or `reserve_exact` preserves the ring. [Reads](../tests/stdlib/deque-get/QUALIFIED.md) · [Edits](../tests/stdlib/deque-edits/QUALIFIED.md) · [Rotations and layout](../tests/stdlib/deque-remainder/QUALIFIED.md) · [Capacity](../tests/stdlib/deque-reserve/QUALIFIED.md)

Choose a traversal by deciding who should own the deque afterward.

| Goal | Acquire and advance | Finish |
| --- | --- | --- |
| Read the original deque | `iter` borrows the whole deque and `range` borrows a window. Pass the same deque and cursor to `iter_next` or `iter_next_back`. | The borrow ends when the success arm closes. The caller can then edit or release the deque. [Borrowing client](../tests/stdlib/deque-iter/application.vive) |
| Remove a range and keep the survivors | `drain` takes the deque. Use `drain_next` or `drain_next_back` on the resulting drain. | `drain_finish_empty` returns the deque with the survivors on success or the live drain if words remain to be yielded. `release_drain` destroys the entire collection. [Draining client](../tests/stdlib/deque-drain/application.vive) |
| Consume the whole deque | `into_iter` takes the deque. `into_next` and `into_next_back` yield words from the iterator. | `release_into` releases the iterator and any unread words. [Consuming client](../tests/stdlib/deque-into/application.vive) |

### Word maps and sets

In both modules, `insert` returns `Ok(1)` for a new key, `Ok(0)` for a duplicate and `Err(0)` for refusal. `contains` takes an `edit` argument, while `len` and `capacity` take a `view`. `reserve` requests room for additional keys. `clear` keeps the backing for reuse. [Map insertion](../tests/stdlib/hashmap/QUALIFIED.md) · [Set operations](../tests/stdlib/hashset/QUALIFIED.md)

| Task | `std.hashmap` | `std.hashset` |
| --- | --- | --- |
| Test membership | `contains` returns `Ok(true)` or `Ok(false)`. `get` copies the stored `Value` or returns `Err(0)`. [Lookup](../tests/resources/scalar-reference-residents/QUALIFIED.md) | `contains` returns `Ok(1)` for present or `Ok(0)` for absent. |
| Insert a duplicate | `insert` keeps the original value. Use `upsert` to replace it. [Upsert](../tests/stdlib/hashmap-upsert/QUALIFIED.md) | The stored key stays in the set. |
| Remove a key | `remove` yields the value. `remove_entry` and `take_entry` yield the stored key and value together. A missing key returns `Err(0)`. [Removal](../tests/stdlib/hashmap-remove/QUALIFIED.md) · [Entry removal](../tests/stdlib/hashmap-remove-entry/QUALIFIED.md) | `remove` returns `Ok(0)` after erasing the key. `take_item` yields the stored word as a `Value`. A missing key returns `Err(0)`. |
| Inspect capacity | `capacity` reports usable entries. `shrink_to` and `shrink_to_fit` can reclaim space. [Capacity cases](../tests/stdlib/hashmap-capacity/QUALIFIED.md) | `capacity` reports dense slots. |

Use the typed [`std.map`](../../core/std/map.md) to iterate over key/value pairs or borrow fields. In `std.hashmap`, `drain` and `into_iter` transfer the whole map into an owner whose public operations report the remaining count and release storage. `drain_finish_empty` can return a map when the drain was acquired empty. [Word-map ownership rules](../spec/SPEC.md#owning-word-map-resource-operations)
