# Choosing an allocator

A record can select a pair of C functions for storage that holds its instances. A generic single-field record shares a pool across payload types.

```vive
pub record Cell<T> align 64 allocator c pool_alloc pool_free {
  value:T;
}
```

The same declaration in line-oriented Core is `record Cell<T> align 64 allocator c pool_alloc pool_free value:T`. Both `align` and `repr C` are optional. The resident type determines the allocator at compile time. There is no allocator field in a buffer, sparse table or box. A buffer of an inline array of cells inherits their alignment and uses the default allocator. A buffer of cells uses the selected allocator. Nested owned blocks each retain their own policy.

```c
void *pool_alloc(size_t bytes, size_t alignment);
void pool_free(void *data);
```

Allocation returns fresh writable storage or NULL for ordinary refusal. The requested byte count includes any sparse membership flags and can be a non-multiple of the required alignment. Zero capacity needs no block. Shrinking and growing acquire a replacement before releasing the previous block. Refusal leaves the original capacity, residents and occupancy intact. The allocator must keep each successful block valid until release, accept its original pointer, preserve the floating-point environment and never unwind. If workers use the provider, it must support concurrent calls and release on another thread.

From `core/`, grant the declaring module when exporting an entry. The generated provider header declares both functions.

```sh
lake build vive nativeC packageCore
.lake/build/bin/nativeC export-many tests/integration/allocators/client.vive \
  /tmp/entries inspect vive_inspect \
  --trust-foreign-module tests/integration/allocators/pool.vive
python3 tests/integration/allocators/check.py
```

For a package, list the declaring file under `[native]` as `trust=["pool@1/pool.vive"]`. The consumer must repeat that grant if a reachable precompiled worker uses the pool. Reference execution models allocation and refusal without loading the C implementation.

The [producer](pool.vive) initializes one of three sparse positions with a partly filled row. The [consumer](client.vive) grows and releases the table. The [provider](arena.c) varies the available blocks to exercise allocation failure, refused relocation and recursive destruction. The table and recursive examples run directly and through an archive without optimization summaries. A separate unbanked C state entry keeps its selected destructor across calls.
