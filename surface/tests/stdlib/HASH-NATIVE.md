# Native replay of checked hash collections

The [runner](check_hash_resources.py) replays the frozen
[hashmap drain](hashmap-drain/QUALIFIED.md),
[hashmap into-iterator](hashmap-into/QUALIFIED.md), and
[hashset](hashset/QUALIFIED.md) histories. It checks the full published word
tuple, temporary allocation requests, exact block releases, and zero live
blocks at exit. Each observed block is identified by the allocation attempt
that created it. The [observer](vector-views/observer.c) forces successful
reallocations to move and leaves the old block live on refusal.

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

## Reproduce

With Lean 4.19.0 and Clang 18 available, build from the repository root. Use a
fresh output path for each packet under your task scratch directory.

```sh
lake -d core build surfaceCompiler declarations vive nativeC
for packet in hashmap-drain hashmap-into hashset; do
  python3 -B surface/tests/stdlib/check_hash_resources.py "$packet" \
    --cc clang-18 --output "$VIVE_TASK_DIR/$packet" || exit
done
```

The runner checks inline and shared Surface lowering, then checks and runs
each graph through Core Reference and native C. O0, O2 and O1 ASan+UBSan all
use the instrumented allocator and byte occupancy representation.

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
allocation attempts, and custody counters. The raw captures await
authenticated private Release publication.

The [borrowed deque replay](deque-iter/NATIVE.md) now shares this runner. Its
integration rerun passed 14 Reference and 42 native observations with exit 0.
The four anchored-admission regression methods also passed with exit 0.

The histories cover copied words in one bounded key family. The map facade
still lacks pair-yielding drain and into-iterator operations. The set reports
the public unit refusal, while the private Core insert refusal carries the
uninserted input word. The instrumentation covers the allocated blocks and
callbacks exercised by these histories on Linux.
