# Core libraries

Resource libraries use named imports. `channel` supplies FIFO endpoints, `publication` supplies a writer/reader protocol, and `transaction` supplies settlement and reconciliation. Their operation types and implementations live in the linked library package. See the [source-level capabilities](../examples/README.md#resource-libraries), [operation resolvers](../Vive/Std/Primitives.lean), [native adapters](../Vive/Std/Native.lean) and [C runtime](../runtime/).

## Word collections

These are ordinary procedures in Vive Core. Import the file relative to your source. The interpreter and native compiler link each file once and check the whole program, including both exits of every call.

| Import | Public procedures | Behavior |
| --- | --- | --- |
| [vector.vive](vector.vive) | `vec_init`, `vec_with_capacity`, `vec_push`, `vec_pop`, `vec_get`, `vec_set`, `vec_len` | Contiguous vector. Push and pop at the back also implement a stack. |
| [sequence.vive](sequence.vive) | `seq_init`, `seq_with_capacity`, `seq_push_front/back`, `seq_pop_front/back`, `seq_get`, `seq_set`, `seq_len` | Ring deque. Push at the back and pop at the front for a FIFO queue. |
| [hash_map.vive](hash_map.vive) | `map_init`, `map_with_capacity`, `map_put`, `map_get`, `map_erase`, `map_len` | Word keys and values. Put replaces an existing value; get and erase return its value. |
| [hash_set.vive](hash_set.vive) | `set_init`, `set_with_capacity`, `set_insert`, `set_contains`, `set_erase`, `set_len` | Duplicate inserts leave the count unchanged. Membership and erase return one for a present key. |

The [runnable example](../examples/collections.vive) pushes two words, pops the last and checks its value. From `core/`, run `lake exe vive run examples/collections.vive`.

```vive
import ../std/vector.vive

proc main in data value index length mask head slot cursor ok - err -
  call vec_init else failed_init
  set value 42
  call vec_push else failed
  call vec_pop else failed
  eq value 42 -> done failed
done:
  cleanup
  return ok
failed:
  cleanup
failed_init:
  return err
end
```

**Calling convention.** A collection is a positional prefix of the caller's frame. Sequences use the eight slots shown above. Maps and sets use `data key value mask hash group pos shift tag bits tmp ctrl count scan lanes saved_hash saved_value old`. A caller can declare more variables after the prefix; the library cannot access them. `call vec_push else failed` passes exactly the callee's declared prefix. `ok = err =` in a library signature means both exits keep the input slot types. It does not require the same scalar values.

Start with vacant slots and call the constructor. For `*_with_capacity`, first set `index` (vector/deque) or `key` (map/set) to the requested element count. On constructor failure there is no owner to release; the capacity argument, if supplied, remains a word. On success, change only the public arguments: `index` and `value` for sequences, `key` and `value` for maps, or `key` for sets. Get, pop, erase and length return through `value`. Out-of-range indices, empty pops, absent keys and failed allocations take the error edge. A failed insertion on a valid collection leaves its entries and length intact. The caller still holds the owner on both exits. Release `data`, or use `cleanup` to clear the whole frame.

**Cost and safety.** Vector indexing and deque access at either end take O(1), with amortized O(1) pushes. Capacity doubles on growth. The deque moves only the wrapped prefix; a vector has no wrapped prefix. A grow may move the backing allocation, but only the existing owner can access it. New cells are zeroed. Word copies check both ranges before writing and support overlap.

Map operations take expected O(1) under a well-distributed hash and O(n) in the worst case. The table groups eight key/value pairs with two metadata words: eight fingerprint bytes and a count of entries displaced beyond the group. One word operation tests all eight fingerprints; a full key comparison resolves matches. Lookup stops when the overflow count is zero or it has traversed every group. Erase decrements the counts on the removed key's probe path, so deletions leave no tombstones. Capacity doubles at a 3/4 load factor. The table stores a reversible 64-bit mix instead of the original key, so rehashing reuses the mixed key; [Lean proves that distinct keys have distinct encodings](../Vive/WordHash.lean). Occupancy is separate from keys and values, so zero and all other 64-bit words are usable. This fixed hash is for trusted inputs; it has no secret seed.

All elements are unsigned 64-bit words. The language checks ownership, representation and memory bounds. Callers pass the visible frame descriptors intact. There is no nominal container type, borrowed element reference, generic element destructor or proof of the full collection algorithm. The [model tests](../bench/collections/check.py) check behavior against independent lists, dictionaries and expected set membership. [Native comparisons](../bench/collections/RESULTS.md) use the same workloads in C++ and Rust.
