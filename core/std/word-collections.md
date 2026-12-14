# Word collections

Use these collections for unsigned 64-bit keys and values in a Core procedure. Each collection owns its storage and exchanges words with the caller through named fields. For a collection of records, resources or other owned values, see [owned vectors](owned-vector.md) and [owned collections](owned-collections.md).

## Push and pop a word

From the repository root, after [building Core](../README.md#try-it), run the [vector example](../examples/collections.vive).

```sh
./vive run core/examples/collections.vive
```

Look for `"status":"ok"` in the JSON. The example starts with a vacant frame, initializes a vector, then pushes 41 and 73. `vec_pop` removes 73 and writes it to `value`. The procedure checks `value` and releases the vector before returning. This is why the result reports the exit status even though the caller has no live word to inspect.

| Step | Frame after success | What to do on refusal |
| --- | --- | --- |
| `call vec_init else failed_init` | `%Vector` owns an empty allocation. | Return from `failed_init` with no owner. |
| Set `value` and call `vec_push`. | The word is the last element. | Existing elements and length survive. The example jumps to `failed` and cleans up. |
| Call `vec_pop`. | `value` holds the removed word. | An empty pop leaves the vector live. |
| Call `vec_drop`. | The frame is vacant again. | Its declared error exit also has a vacant frame. |

## Choose an import

The example imports the layout and its operations with `import std.sequence (Vector, vec_init, vec_push, vec_pop, vec_drop)`. In a package, [select `sequence` in the manifest](README.md#add-a-module-to-a-program). For a `Vector<T>` or `Deque<T>` value, use the [generic collections](modules.md#owning-collections).

| Import and frame | Public operations | Inputs and results |
| --- | --- | --- |
| [sequence.vive](sequence.vive), `%Vector` | `vec_push`, `vec_pop`, `vec_get`, `vec_set` | Push and pop at the back for a stack. Set `index` for indexed access and `value` for writes. |
| [sequence.vive](sequence.vive), `%Deque` | `seq_push_front`, `seq_push_back`, `seq_pop_front`, `seq_pop_back`, `seq_get`, `seq_set` | Push at the back and pop at the front for a FIFO queue. Index zero is the front element. |
| [hash_map.vive](hash_map.vive), `%Map` | `map_put`, `map_get`, `map_erase` | Set `key` for all three. Put inserts or replaces `value`. Get and erase return the resident value. |
| [hash_set.vive](hash_set.vive), `%Set` | `set_insert`, `set_contains`, `set_erase` | Set `key`. Inserting a duplicate preserves the count. Contains and erase set `value` to 1 for a present key and take the error edge for an absent key. |

All four prefixes (`vec_`, `seq_`, `map_`, `set_`) also provide `init`, `with_capacity`, `len` and `drop`. For example, `map_len` writes the count to `value`. Out-of-range indices, empty pops, absent keys and refused allocations take the error edge. Read `value` as a result only on success.

## Calling convention

Start with `%Vector.empty`, `%Deque.empty`, `%Map.empty` or `%Set.empty` in the caller's signature. Here `.empty` means every frame slot is vacant. A live collection of length zero already owns an allocation. Call `*_init` to make that transition.

To request capacity for a particular number of elements, set `index` for a vector or deque, or `key` for a map or set. That single live field places the frame in its `.capacity` state. Then call `*_with_capacity`. For example, `map_with_capacity` takes `%Map.capacity`, produces `%Map` on success and returns `%Map.capacity` with the requested count on refusal. Only a successful constructor creates an owner to drop.

A collection occupies a prefix of the caller's frame. Its public fields are `index` and `value` for sequences, or `key` and `value` for maps and sets. Storage, length, scratch fields and implementation helpers are private. The frame name identifies the type even when two collections share a layout. Use `*_drop` to release just the collection and keep the caller's remaining slots. Use `cleanup` to release all owners in the current frame.

## Insert a word into a set

`std.hash_set` publishes the seven set operations from the shared hash
table implementation. This procedure inserts the same key twice and
checks that the set still holds one member.

<!-- vive:check -->
```vive
import std.hash_set (Set, set_init, set_insert, set_len, set_drop)

pub proc main in %Set.empty ok - err -
  call set_init else empty
  set key 41
  call set_insert else failed
  call set_insert else failed
  call set_len else failed
  eq value 1 -> done failed
done:
  call set_drop else empty
  return ok
failed:
  cleanup
empty:
  return err
end
```

## Defining a frame

Give each field its own annotation. Write `x:word y:word` for two words.
Use `x:vacant y:word` to reserve the first slot without a declared type.
A named state cannot list that slot as live. A private field may use
a type such as `u8` or a record defined in the library. Only fields
declared with `:word` can appear in `expose`. Here
`count` wraps at 256 and other files can read the result through `value`.

```vive
pub frame Counter value:word count:u8
  expose value

pub proc counter_init(%Counter.empty) -> %Counter
  count = 0
  value = 0

pub proc counter_next(%Counter)
  count +%= 1
  value = word(count)
```

`%Counter` keeps both typed slots live. After `import counters (Counter)`, `proc add(count:word, %Counter)` can use `count` for its own word. In either input order, the private byte remains in `%Counter`.

A declaration like `state capacity key` names a layout with only `key` live. Each named state must select a distinct set of live fields. Field order alone does not distinguish states. To represent protocol phases with identical live fields, use a type argument on a [nominal resource](resource.md).

Write field labels without quotes in `frame`, `state` and `expose` rows.
In an indented body, `` `true` ``, `` `false` `` and `` `else` `` name
the corresponding fields. Bare `true` and `false` are Boolean literals.
Passing `%Frame` selects those fields by position, including when
you edit an indexed element. A Core export imports the original source
when a physical procedure needs these labels on frame members or individual slots.

A positional call counts every field of a group, including vacant ones.
A fresh individual destination takes its type from the corresponding
position even if the caller and callee group different slots. For
example, a local `frame Work x:u8 out:u16` with `state Input x` can
define `proc step(%Work.Input) -> %Work`. Here `invoke step(x, answer)?`
introduces `answer` as a `u16`. Computed inputs, indexed edits and
the trailing places of `edit.call`, `split.call` and `ranges.call`
also follow these positions.

A local function forwarding a group captures the enclosing places that
supply its members. For example, given `frame Bias else:word`, you can
declare `` `else` := seed `` in the outer function and pass `%Bias`
to `edit.call` in the inner function.

Within an indented procedure in another file, use an exposed word
directly. For example, `%Deque.capacity` has a live `index` that
holds the requested minimum capacity. A frame can appear before or
after typed places. An omitted exit keeps the same places live.

```vive
import std.sequence as deque

pub proc reserve_more(extra:word, %deque.Deque.capacity)
  index += extra
```

A frame belongs to its declaring file. Publish its name with `pub frame`. To use two providers with the same name, select distinct aliases or qualify the names. For example, `import std.sequence (Deque as Queue)` lets you write `%Queue.capacity`. The fields keep their names and visibility. Calls, tail calls, both branches of a fork and dispatch targets require the declared frame identity. An explicit cut can select a whole frame with `call counter_next with %Counter else failed`. The checker enforces field visibility and access to `private proc` helpers before it lowers frames to ordinary slots. A public wrapper for the native word-buffer ABI takes raw argument and result slots and can manage a frame in its private scratch. Raw machine instructions fall outside these source visibility checks. The [frame conformance suite](../bench/collections/frames.py) exercises an independent library, invalid callers and native erasure.

## Cost and safety

Vector indexing and deque endpoint access take O(1) time. Push takes amortized O(1) because capacity doubles on growth. The deque moves the wrapped prefix into the new half of its buffer. The vector keeps its head at zero. Growth can relocate the backing allocation under the same owner and zeroes new cells. Word copies check both ranges before writing and permit overlap.

Map and set operations take expected O(1) time with well-distributed keys and O(n) in the worst case. Each group holds eight key/value pairs, eight fingerprint bytes in a control word and a count of entries displaced past the group. Lookup tests all eight fingerprints together, compares full encoded keys for candidates and stops at zero overflow or after a full traversal. Erase decrements overflow counts along the probe path, so deletions leave no tombstones.

At a load factor of 3/4, inserting a new key doubles capacity. The table keeps
its original backing until it has copied every live pair using the stored
mixed keys. During growth the two backings together hold three times as
many words as the original. If allocation fails, `map_put` preserves the
old entries and the offered key and value.

The hash is fixed and unseeded, for trusted inputs. Separate occupancy
metadata permits every word, including zero, as a key or value.

The [Lean hash proof](../Vive/WordHash.lean) establishes that distinct 64-bit keys have distinct encodings. The Core machine checks ownership and memory bounds. Borrowing resident elements from these four word frames and proving the complete collection algorithms remain open. The [model checks](../bench/collections/check.py) compare operations with independent lists, dictionaries and set membership. The [recorded native benchmarks](../bench/collections/RESULTS.md) compare matched workloads with C++ and Rust.
