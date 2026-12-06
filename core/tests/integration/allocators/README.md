# Choosing an allocator

A record can name the C functions used to allocate and release blocks of its instances. The [pool module](pool.vive) uses the same functions for cells holding words and for cells holding rows.

```vive
pub record Cell<T> align 64 allocator c pool_alloc pool_free {
  value:T;
}
```

The line-oriented Core declaration is `record Cell<T> align 64 allocator c pool_alloc pool_free value:T`. Both `align` and `repr C` are optional. The compiler chooses an allocator from the resident type, so a buffer, sparse table or box needs no allocator field. A buffer of cells uses their allocator. A buffer of inline arrays of cells inherits their alignment and uses the default allocator for the arrays. Each nested owned block follows its own policy. See [object layout](../objects/README.md#allocation).

## Align a fresh payload

When compiling the C unit that allocates the buffer, use
`-DVIVE_PAYLOAD_ALIGNMENT=64` to request 64-byte alignment. This
applies to fresh buffers, including `buffer.repeat data count zero ?`
and [byte buffer copies](../../../std/owned-vector.md#copy-bytes-into-a-fresh-buffer).
It also applies to fresh word owners, including zero-filled ones.

Choose a power of two supported by the host. For a nonempty payload
whose byte count is a multiple of that alignment, the default allocator
uses `aligned_alloc` if it needs extra alignment. A zero-filled
allocation on this path touches every byte up front. That can cost
more than `calloc` for large, sparsely accessed buffers. Allocation
failure takes the ordinary refusal path. Other sizes use ordinary
allocation with no rounding. Custom allocators and object layouts
are unchanged.

Growth or shrinkage can move the payload and lose the extra alignment.
A refused resize leaves the original allocation intact. Use `align` on
a record when alignment must survive a resize.

## See what survives a refused resize

From the repository root, run `./dev build` with the [Core toolchain](../../../README.md#try-it). Then run the [consumer](client.vive) with and without an allocation failure.

<!-- vive:run -->
```sh
core/.lake/build/bin/vive run core/tests/integration/allocators/client.vive inspect 42
core/.lake/build/bin/vive run core/tests/integration/allocators/client.vive inspect 42 --deny-allocation 3
```

```text
{"status":"ok","result":50}
{"status":"ok","result":46}
```

`inspect` adds the first resident value to the capacities of the table and its row. The producer starts with three table slots, inserts a row at slot 1 and shrinks the row to capacity 1 before returning the table. The consumer tries to grow the table to seven slots. Both runs report `"status":"ok"` because the consumer handles either outcome.

| Run | Resident + table capacity + row capacity | Result |
| --- | --- | --- |
| All allocations succeed | 42 + 7 + 1 | 50 |
| Reference refuses attempt 3 (counting from zero) | 42 + 3 + 1 | 46 |

Reference models the allocation and refusal. To exercise the real [C provider](arena.c) after the build, run `python3 core/tests/integration/allocators/check.py` with Clang and an archiver installed. The provider varies the number of simultaneously live blocks, so it can refuse a replacement while the original is still held. The [runner](check.py) tests direct exports and a package archive without optimization summaries, including recursive destruction. A separate C state entry retains its destructor across calls.

The same runner tests [an indexed store of pinned pages](pins.vive).
The [native caller](pins.c) counts references through replacement,
refusal, explicit completion, reset and fault cleanup. In `scoped`,
the inner pin is exclusive. A new loop iteration or a recovery handler
can acquire it only after the previous scope releases it. `transfer_pair`
and `child` exercise refusal during operand evaluation, inside the
callee and at a vacant indexed slot.

In `paint_page`, `page_bytes` borrows the address and extent from
`PageOwner`, a private record declared in the same file. Its `PagePin`
keeps the memory live until `release_page`. The provider gives Vive
exclusive access during the loan. The caller edits two disjoint byte
windows as aligned `u32` views. It ends the loan with `drop data`
before reading the owner. The runner grants `region:pins@1/pins.vive`
for the byte loan and `pins@1/pins.vive` for the C providers.

`columns` borrows the page inside a mobile `Book`. Both results name
`@book`. The [C++ caller](pins.cc) checks the addresses, edits both
tables and borrows one result again for reading. The Vive caller must
end both loans before releasing the book.
[Return views of an owned region](../../../design/packages.md#return-views-of-an-owned-region)

In `inspect_table`, the same grant lets `page_table(&table)?` lend
an immutable table of `vv_bytes` descriptors. The outer count is in
rows. Each row has its own byte count. Both the table and those bytes
stay pinned through the last read.

The runner also imports a checked body that disposes a value and an
opaque worker that reserves storage. Its C++ client calls the linked
and inline entries with external definitions and with a
[provider header](../../../design/packages.md#inline-an-export-in-a-c-or-c-caller).

## Implement the provider

```c
void *pool_alloc(size_t bytes, size_t alignment);
void pool_free(void *data);
```

Return fresh aligned writable storage, or `NULL` to refuse. The byte count includes sparse membership flags and may need rounding up to use `aligned_alloc`. Zero capacity requires no block. Shrinking and growing acquire a replacement before releasing the original. Refusal preserves capacity, residents and occupancy.

Keep a successful allocation live until release, accept the original pointer on release, preserve the floating-point environment and never unwind across the call. Providers used by workers must support concurrent allocation and release on a different thread.

## Grant the declaring module

From the root after the build, export the consumer and inspect the generated declarations.

```sh
out=$(mktemp -d)
core/.lake/build/bin/nativeC export-many core/tests/integration/allocators/client.vive \
  "$out" inspect vive_inspect \
  --trust-foreign-module core/tests/integration/allocators/pool.vive
cat "$out/vive_inspect.providers.h"
```

The header declares both functions. The grant names `pool.vive` because it declares the allocator. For a package, set `trust = ["pool@1/pool.vive"]` under `[native]`. A consumer of a precompiled worker that can reach the pool must repeat that grant. See [package builds](../../../design/packages.md).
