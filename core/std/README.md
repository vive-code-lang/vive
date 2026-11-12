# Core libraries

[Borrowed collection iterators, bounds and ranges](borrowed-iteration.md)

Resource libraries use named imports. `channel` supplies FIFO endpoints, `publication` supplies a writer/reader protocol, and `transaction` supplies settlement and reconciliation. Their operation types and implementations live in the linked library package. See the [source-level capabilities](../examples/README.md#resource-libraries), [operation resolvers](../Vive/Std/Primitives.lean), [native adapters](../Vive/Std/Native.lean) and [C runtime](../runtime/).

[Collection and algorithm coverage](COVERAGE.md) tracks implemented operations, missing Rust capabilities and measurements.

[Byte I/O](byte_io.vive) reads and writes little-endian fields in borrowed buffers. The [bit reader](bit_reader.vive) reads unsigned and signed fields MSB first or counts a bounded unary prefix. Complete field and bounded unary reads advance the cursor only on success. For cumulative input, `bits_unary_continue` preserves progress across fragments and distinguishes an unterminated prefix from a violated bound. The unary scanner clips the search once by quota, cursor space and view length, then reads whole words between its partial head and tail. Typed words support `clz dst src` and `ctz dst src` to count zeros from either end. Both return 64 for zero. The FLAC decoder uses these ordinary library procedures for STREAMINFO, frame headers and Rice-coded residuals. [Fragment and bound checks](../bench/bit-reader/check.py) · [Executable cursor and framing cases](../../ports/ffmpeg/flac_framing_check.py)

`bits_read_le` reads up to 64 bits least-significant-bit first. `bits_ones_le` counts a run of ones through its terminating zero. Both leave the cursor unchanged when the input or bound is insufficient. `crc32_ieee_update` accepts the preceding reflected CRC state, so callers can checksum a stream across multiple borrowed buffers. For callers that maintain their own scan loop, `crc32_ieee_step8` advances a word by eight reflected shifts with polynomial `0xedb88320`. This also defines its result for inputs greater than 255. [Bit reader](bit_reader_le.vive) · [CRC32](crc32.vive) · [Eight reflected shifts](crc32_step.vive) · [Guarded reads and split checksums](../bench/bit-reader/check_le.py)

Packed byte-string keys store eight bytes per word. Their structural order matches lexicographic byte order, including proper prefixes with zero trailers. Construction accepts a borrowed byte subrange. Indexing and prefix checks can inspect a resident key through a scoped reference. [API and prefix scans](../bench/packed-bytes/README.md)

`word_shift_left_exact(data, count, result)` returns the exact unsigned left shift
or refuses without publishing a result. Counts of 64 or more refuse even for
zero data. The caller can apply its own domain limits after success.
[Core procedure](checked_word.vive)

`word_round_mask` computes `(value + mask) & ~mask` for two unsigned words and refuses sums above `UINT64_MAX`. An alignment of 5 uses mask 4, so input 7 produces 11. Both FFmpeg’s sample and frame layouts use this mask rule. [Source](word_align.vive) · [128-bit reference](../bench/word-align/check.c)

`i64_to_f64` interprets all 64 bits of a word as a two’s-complement integer and returns the nearest binary64 value, with ties going to the even significand. Integer zero produces +0. Modular subtraction gives the exact magnitude even for `INT64_MIN`. A caller with a narrower signed input first sign-extends it to 64 bits. Native calls use the existing IEEE export and floating-point environment requirements. [Source](int_float.vive) · [Bit-exact checks](../bench/ieee/signed64/check.py) · [IEEE execution profile](../design/ieee/README.md)

`ambient_f32` provides typed binary32 arithmetic for programs that observe the calling thread’s rounding mode and exception flags. `ambient_f32_from_u32` converts a word in the unsigned 32-bit range. `ambient_f32_mul` multiplies two `f32` values. `ambient_f32_trunc_i32` truncates toward zero and returns a sign-extended word. It checks the range before conversion. None of these calls changes the rounding mode or clears existing flags. The host also controls the thread’s exception masks. Multiplying zero by infinity raises invalid. If the host unmasks invalid, that call can trap before it returns a Vive outcome.

Use `ambient_f32_unit_scale` to multiply a factor up to 2,147,483,520 by a fraction from zero through one and truncate the result. The input bounds establish that the signed result fits. `ambient_f32_round_i32` rounds to an integer in the caller’s rounding mode. Grant `ambient_f32.vive` with `--trust-foreign-module` when exporting these instructions. The native compiler emits the operations inline under strict floating-point settings. Existing builds can remove `-include core/runtime/ambient_f32.h`.

`byte_rows_within` tests whether every row lies in one allocation. It accepts an offset, capacity, row width, count and signed byte stride. Zero rows or zero width touch no bytes. For three five-byte rows beginning at byte 16 with stride −8, a 21-byte allocation suffices, and 20 bytes do not. [Source](strided_range.vive) · [Signed 128-bit reference](../bench/strided-range/check.c)

`byte_rows_relation` classifies two increasing row grids as separate, interleaved without overlap, or overlapping. It refuses a nonempty grid whose pitch or last endpoint is invalid. [Source](strided_disjoint.vive) · [Independent row-grid comparison](../bench/strided-range/disjoint.c)

`byte_rows_readable` checks signed-pitch rows in a prefix and an optional suffix separated by a gap. `byte_copy_rows` checks every source row and the destination capacity before copying into a contiguous output. It uses the `byte_copy_bulk` identity map for individual row fragments. An empty copy returns zero, and a refused copy leaves the destination bytes intact. [Row copy](strided_copy.vive) · [Identity map](byte_copy.vive) · [Independent row-layout comparison](../bench/strided-range/copy.c)

`byte_find` returns the first matching byte at or after a start offset, or the input length when no match exists. `byte_trim_end` returns the prefix length after removing a suffix of equal bytes. It checks the final byte first and scans longer runs eight bytes at a time. Both operate on borrowed byte views. [Source](byte_search.vive) · [Reference cases](../bench/byte-search/Reference.lean) · [Guarded find comparison](../bench/byte-search/host.c)

The word-level matching mask and first/last matching lane live in [word_byte_lanes.vive](word_byte_lanes.vive), shared by byte-view and typed word-window searches.

[Borrowed byte comparison](byte_order.vive) returns 0, 1 or 2 for less, equal or greater in unsigned lexicographic order. It compares complete eight-byte groups as big-endian words, then reads the tail one byte at a time. A proper prefix sorts before the longer input. The procedure allocates no storage. [Proofs and executable checks](../bench/byte-order/README.md)

`bits_reverse8` and `bits_reverse16` reverse the low octet or halfword of a word. The octet procedure has a checked 256-entry table for byte inputs. [Bit reversal](bit_reverse.vive)

`bits_count_ones` returns the number of set bits in a 64-bit word. [Bit count](bit_count.vive)

`ascii_uint` consumes a decimal field, clamps its value to the caller's limit and reports overflow. `ascii_uint_exact` refuses at the first overflowing digit. Both leave their outputs vacant if no digit was read. [ASCII scanners](ascii.vive)

## Generic collections

[owned_vector.vive](owned_vector.vive) implements a contiguous `Vector<T>` for words, owners, and client-defined records. Successful push moves the item into the vector. Failed push leaves both the vector and item with the caller. Pop moves the last item out, and dropping a vector destroys every item still inside it. [Calling convention, example and current limits](owned-vector.md) · [C++ and Rust comparison](../bench/owned-vector/README.md).

[Deque<T>, HashMap<K,V>, and HashSet<K>](owned-collections.md) use checked moves for owned elements, keys, and values. Deques support both ends and indexed edits; maps and sets compare keys by content. Failed growth preserves the inputs, and removal transfers the original resident value. [Example](../examples/owned-collections.vive) · [C++ and Rust comparison](../bench/owned-collections/README.md).

The generic linked list supports both ends, bidirectional cursor edits, mutable visits, append and split. Resizing and cross-list transfers retain resource custody on allocation refusal. [Linked-list API and costs](linked-list.md)

Ordered maps and sets use a degree-five B-tree. Insertion preserves both incoming owners on duplicate or refused growth, and extraction transfers the original resident. A map cursor can seek to an inclusive or exclusive bound and visit or replace values in key order. [Map, set and cursor operations](btree.md)

[BinaryHeap<T>](binary_heap.vive) stores its elements in a dense vector. It borrows residents for each comparison and swaps complete values to restore heap order. `heap_push` preserves the incoming item on allocation refusal. `heap_pop` returns the largest original item and fails on an empty heap. Push and pop take O(log n) comparisons.

[Sorted word search](search.vive) supplies `lower_bound`, `upper_bound` and `binary_search` on a read-only span. Indices are relative to the span, including a nonzero-offset subspan. Binary search returns the first equal index on success and the insertion index on a miss. All three use O(log n) comparisons.

[Vector range algorithms](rearrange.vive) reverse `[first,end)` or rotate it around `middle` without allocation. They accept move-only elements, including resources that require explicit settlement. Invalid bounds leave the original order intact. Both operations take O(n) time and constant auxiliary space.

[Checked comparator ordering](slice_order_by.vive) lets a nominal policy compare adjacent borrowed elements. Implement `compare_by<P,T>` in the policy’s module and return an [Ordering](ordering.vive). The library supplies structural comparison, word comparison and the three named constructors. A refused comparison propagates without changing the slice.

[Stable sorting by key](stable_sort.vive) sorts a `Vector<KeyValue<K,V>>` using only `K:key`. Equal keys retain their original payload order. Payloads can own data or carry unsettled resources. An already sorted vector takes one scan and no scratch allocation. Other inputs use O(n log n) comparisons and two O(n) index arrays. If either allocation fails, the original vector and its order remain intact. [Resource and refusal checks](../bench/algorithms/check_stable.py)

In-place unstable sorting and nth-element selection work over vectors of structural keys, including owning records. Selection returns a partition around the requested rank, and an invalid rank leaves the vector unchanged. Both algorithms use bounded fallbacks and allocate no scratch storage. [Selection, sorting and checks](../bench/order-statistics/README.md)

## Word collections

These are ordinary procedures in Vive Core. Import the file relative to your source. The interpreter and native compiler link each file once and check the whole program, including both exits of every call.

| Import | Public procedures | Behavior |
| --- | --- | --- |
| [vector.vive](vector.vive) | `vec_init`, `vec_with_capacity`, `vec_push`, `vec_pop`, `vec_get`, `vec_set`, `vec_len`, `vec_drop` | Contiguous vector. Push and pop at the back also implement a stack. |
| [sequence.vive](sequence.vive) | `seq_init`, `seq_with_capacity`, `seq_push_front/back`, `seq_pop_front/back`, `seq_get`, `seq_set`, `seq_len`, `seq_drop` | Ring deque. Push at the back and pop at the front for a FIFO queue. |
| [hash_map.vive](hash_map.vive) | `map_init`, `map_with_capacity`, `map_put`, `map_get`, `map_erase`, `map_len`, `map_drop` | Word keys and values. Put replaces an existing value; get and erase return its value. |
| [hash_set.vive](hash_set.vive) | `set_init`, `set_with_capacity`, `set_insert`, `set_contains`, `set_erase`, `set_len`, `set_drop` | Duplicate inserts leave the count unchanged. Membership and erase return one for a present key. |

The [runnable example](../examples/collections.vive) pushes two words, pops the last and checks its value. From `core/`, run `lake exe vive run examples/collections.vive`.

```vive
import ../std/vector.vive

proc main in %Vector.empty ok - err -
  call vec_init else failed_init
  set value 42
  call vec_push else failed
  call vec_pop else failed
  eq value 42 -> done failed
done:
  call vec_drop else failed_init
  return ok
failed:
  cleanup
failed_init:
  return err
end
```

**Calling convention.** Start a fresh collection with `%Vector.empty`, `%Deque.empty`, `%Map.empty` or `%Set.empty` in the procedure's input signature. A collection occupies a prefix of the caller's frame. Other variables declared after it stay with the caller, including when `*_drop` releases the collection. The four names denote distinct types: a deque cannot be passed to vector operations even though they share storage code. The library exposes only `value` and `index` for sequences, and `key` and `value` for maps and sets. Its storage, length and scratch slots are private. Helpers such as probing and growth are private procedures.

Call `*_init` to construct an empty collection. For `*_with_capacity`, first set `index` (vector/deque) or `key` (map/set) to the requested element count. That prepares the library's `capacity` state. For example, `proc map_with_capacity in %Map.capacity ok %Map err %Map.capacity` returns a live map on success and the requested capacity on refusal. A failed constructor has no owner to release. Get, pop, erase and length return through `value`. Out-of-range indices, empty pops, absent keys and failed allocations take the error edge. A failed insertion preserves existing entries and their count. Call `*_drop` when done; `cleanup` instead releases the entire current frame, including any other owners it contains.

**Defining a frame.** An imported Vive file can declare a new representation without changing the compiler. For example:

```vive
frame Counter value:word count:word
  expose value
end

proc counter_init in %Counter.empty ok %Counter err %Counter.empty
  set value 0
  set count 0
  return ok
end

proc counter_next in %Counter ok = err =
  add count count 1
  set value count
  return ok
end
```

Only the defining file can name `count` in an operation or call one of its `private proc` helpers. A client may use `value` and call the public operations. Calls, tails, both sides of a fork and every dispatch target check the declared frame; a raw slot list or a second frame with the same layout cannot stand in for it. Explicit cuts can name the whole frame, as in `call counter_next with %Counter else failed`. Files share one namespace for frame names; a duplicate declaration is an error.

`%Counter.empty` means every slot is vacant. `%Counter` uses the declared kinds. A declaration such as `state capacity key` names the layout with only `key` live. Each explicitly named state in one frame must select a different set of live fields. Changing their order does not create another layout. To distinguish protocol phases with the same fields, declare a nominal resource and use a type argument for its phase. [Resource phases](resource.md) Source visibility is checked before erasure. The native word-buffer ABI accepts public procedures with raw argument and result slots. Such wrappers can construct and discard a library frame in their private scratch. A producer of raw machine instructions does not get the source-level guarantee. The [frame conformance suite](../bench/collections/frames.py) exercises an independent library, invalid callers, and native code erasure.

**Cost and safety.** Vector indexing and deque access at either end take O(1), with amortized O(1) pushes. Capacity doubles on growth. The deque moves only the wrapped prefix; a vector has no wrapped prefix. A grow may move the backing allocation, but only the existing owner can access it. New cells are zeroed. Word copies check both ranges before writing and support overlap.

Map operations take expected O(1) under a well-distributed hash and O(n) in the worst case. The table groups eight key/value pairs with two metadata words: eight fingerprint bytes and a count of entries displaced beyond the group. One word operation tests all eight fingerprints; a full key comparison resolves matches. Lookup stops when the overflow count is zero or it has traversed every group. Erase decrements the counts on the removed key's probe path, so deletions leave no tombstones. Capacity doubles at a 3/4 load factor. The table stores a reversible 64-bit mix instead of the original key, so rehashing reuses the mixed key; [Lean proves that distinct keys have distinct encodings](../Vive/WordHash.lean). Occupancy is separate from keys and values, so zero and all other 64-bit words are usable. This fixed hash is for trusted inputs; it has no secret seed.

These frame-based collections hold unsigned 64-bit words. The Core source frontend checks named frames and field access, then erases them to ordinary slots. The underlying Core machine checks ownership and memory bounds. Borrowed element references and a proof of the full collection algorithms remain open. The [model tests](../bench/collections/check.py) compare behavior with independent lists, dictionaries and expected set membership. The [native benchmarks](../bench/collections/RESULTS.md) record the same workloads in C++ and Rust.

`ascii_decimal` reads one complete unsigned decimal field up to a caller-supplied limit. `hex_decode` accepts either letter case and reports how many bytes it wrote. `word_gcd` and `word_fraction` operate on unsigned 64-bit words. A zero denominator refuses the fraction. [ASCII](ascii.vive) · [Hex](hex.vive) · [Rational arithmetic](rational.vive)
