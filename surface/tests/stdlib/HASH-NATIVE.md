# Native replay of checked hash collections

Use the [hash collection runner](check_hash_resources.py) after changing
ownership transfer, growth or cleanup. It compares the words each call
publishes with literal expectations and checks which allocated blocks survive
each operation. Choose a packet by the operation you changed.

| Packet | What the replay checks |
| --- | --- |
| [`hashmap-drain`](hashmap-drain/QUALIFIED.md) | Finishing a partial drain returns the drain. Finishing an empty drain returns the map with its capacity intact. |
| [`hashmap-into`](hashmap-into/QUALIFIED.md) | Releasing the iterator frees its backing, including when it still holds entries. |
| [`hashmap-pair`](hashmap-pair/QUALIFIED.md) | Private test bindings yield each key with its original value. Full traversal and early release exercise both drain and into-iterator owners. |
| [`hashset`](hashset/QUALIFIED.md) | Allocation denial during initialization, reserve or insertion releases the right blocks and preserves the expected outcome. |

## Reproduce

From the repository root, use the [pinned Lean toolchain](../../../core/lean-toolchain)
and a C compiler with AddressSanitizer and UndefinedBehaviorSanitizer runtimes.
The example selects GCC. Use `--cc clang-18` for the compiler family in the
[recorded results](#results). Run the whole loop or select one packet.

```sh
./dev build
scratch=$(mktemp -d)
for packet in hashmap-drain hashmap-into hashmap-pair hashset; do
  python3 -B surface/tests/stdlib/check_hash_resources.py "$packet" \
    --cc gcc --output "$scratch/$packet" || exit 1
done
```

For each packet, the runner checks inline and shared lowering, runs the Core
reference interpreter and compiles the resulting C at O0, O2 and O1 with
sanitizers on the O1 build. Each successful invocation exits 0 and prints
`"status": "passed"` with Reference and native counts. Open
`$scratch/<packet>/summary.json` for the revision, tools and command statuses.
The packet directory must be fresh.

## Read the allocator trace

The [observer](vector-views/observer.c) labels each block by the zero-based
allocation attempt that created it. A successful resize moves the allocation.
A refused resize leaves the previous block live. The runner checks release
order, whether each release happened inside a resize callback and the number
of live blocks at exit.

For each map history, eight buckets reserve live capacity six. Each bucket
holds a hash, key, value and occupancy byte, so the single request is 200
bytes. An admitted map releases that same block once, including when the drain
finish returns a live drain and when it returns an empty map with its capacity
intact. The into-iterator releases the original backing with or without
residents. Initial allocation refusal releases no block.

The set requests 9 bytes per slot and 24 per slot for directory and link
metadata. The growth fixture goes from 4 to 8 to 32 slots with requests
`[36,96,192,72,768,288]`. In each dense growth it allocates the new directory
before moving the occupied cell block. Successful growth releases attempts
`[0,1,3,2,4,5]` in order. Attempts 0 and 3 are released inside the observer's
resize callback. All other releases happen outside that callback.

The set replay also denies attempts 1 through 5 using the frozen growth
inputs. The original initialization-refusal case covers attempt 0. The
second initialization attempt returns `InitRefused` and releases the newborn
cell block. At either reserve or insertion growth, the first denial preserves
the old cells and directory for the caller to release. The second denial
also releases the replacement directory before restoring the set to the
caller. All four growth denials return `Unexpected` with words `[2,0,0,0]`.

## Results

The compiler, provider, facades, and runtime came from
`e415315d9ac391b3891ebb82883084c11480e4eb`. The frozen map cases came from
`334111859` and the frozen set cases came from `1e3d20710`. The run used
Lake `5.0.0-6caaee8`, Lean `4.19.0`, and Clang `18.1.8` on Linux on
2026-11-24. The Lake build exited 0.

| Packet | Reference | Native | Replay exit |
| --- | ---: | ---: | ---: |
| Map drain | 6 | 18 | 0 |
| Map into-iterator | 6 | 18 | 0 |
| Set with allocation denials | 20 | 60 | 0 |

All 25 recorded child processes per packet exited 0. Both call modes
produced populated source maps. The six sanitizer executions had empty
stderr and every observation ended with zero live blocks and no null-free
callbacks. Every Reference row matched its expected status, words,
allocation attempts, and custody counters. The 2026-11-24 report recorded release
publication of the raw captures as pending.

The [borrowed deque replay](deque-iter/NATIVE.md) now shares this runner. Its
integration rerun passed 14 Reference and 42 native observations with exit 0.
The four anchored-admission regression methods also passed with exit 0.

The histories cover copied words in one bounded key family. The later [pair replay](hashmap-pair/QUALIFIED.md) adds private test bindings
to a staged copy of the defining module. See the [public map
facade](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/hashmap.vive) for the operations clients can import. The set reports
the public unit refusal, while the private Core insert refusal carries the
uninserted input word. The instrumentation covers the allocated blocks and
callbacks exercised by these histories on Linux.
