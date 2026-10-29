# Mutable map entries

The current library hands out one value and a linear visit that owns the table, its key, and its vacant bucket. Restoring a value gives the caller the iterator back. The two mandatory-resource clients in `6d7df1bd13d6c2c385523ed1d4d11677c1517355` reach the same `slots.take` and `slots.put` through different exits. The source can be inspected with `git show 6d7df1bd:core/bench/map-mut/held.vive.in`.

| Inner call outcome | Cell at this return | Caller owns |
| --- | --- | --- |
| Deferred replacement allocation refuses | Vacant | Visit and original duty |
| Closed replacement allocation refuses | Original duty restored | Iterator |
| Closed replacement succeeds | Fresh duty restored | Iterator, after the old duty was settled separately |

An optimization that leaves the actual bucket in place has to preserve this distinction. `slots.has` observes different answers during the open visit and after restoration. Dropping or transferring the backing can also observe the occupancy. A local proof about the final iterator does not cover the deferred helper's return. An implementation could retain the physical cell over a closed region if it proves the exact backing and index are private and every exit restores or materializes the correct logical state. The current reference table contains a count and an array of optional values. Two equal arrays do not identify the same allocation.

[Reference.lean](Reference.lean) checks the actual `Reference.runOp` take, presence, absence and put equations for an arbitrary resident and word index. Its executable examples also call the existing recursive destructor on real owned payloads. The two refusal cases release owner 17 once and finish with zero held words. A successful replacement releases owner 17 and then owner 23, once each. The stdlib team's distinct native corpus ran 48 regular histories, 276 injected allocation denials, 24 interruptions for each exit policy and 1,132 releases. That corpus ran on compiler `07792f6d`. The matching library is `6d7df1bd:core/std/owned_hash_map.vive`.

## Several simultaneous cells

In the proposed rule, opening a cursor binds a fresh, hidden name for its backing allocation. Each successful advance splits a particular cell off the unvisited suffix and returns a linear permission for that cell. The cursor keeps the suffix, so it can advance while earlier cells are live. A client can pass a permission to a helper without spelling a lifetime. Closing the cursor and recovering the map requires all permissions to be returned. Rehash, resize and destruction require the recovered map.

[Partitions.lean](Partitions.lean) checks the issue/settle relation for arbitrary sparse positions. Two successful issues always have different slots even if other cells are issued and settled between them. Replacements in those slots commute on the reference array. Wrong-root and stale returns are impossible in the relation, and an outstanding permission prevents reclaiming the backing. A concrete sparse cursor holds slots 2 and 5 together, returns 2 first and closes early after returning 5. The held list is proof state.

The checker experiment binds a fresh brand when it opens an owned map. Every inferred operation carries a checked typing derivation, and a successful advance creates a permission while the refused edge preserves the original context. A mandatory value moved out becomes a separately owned local. The enclosing scope can return only declared live outputs, once each. It can yield the map and an explicitly displaced value together. These rules admit two live cells and moving their owned values into opposite slots. The normal Vive frontend and native emitter currently support the existing single-entry library. [Checker](Checker.lean) Returning a temporarily empty mandatory slot requires restoring an actual value. The materialization rule above still applies at escaping and cleanup boundaries. One-shot iteration and generative branding have useful precedents. Rust documents iteration by shrinking the remaining slice, and GhostCell separates data from a branded permission. [Rustonomicon on splitting borrows](https://doc.rust-lang.org/nomicon/borrow-splitting.html) · [GhostCell paper and mechanization](https://plv.mpi-sws.org/rustbelt/ghostcell/)

The concrete search-to-checker proof also checks the actual `Reference.sfind` word and aligns both static successor contexts with the result. Its refinement premise is that the allocation denoted by a hidden brand stays pinned. The model does not yet establish program-wide cleanup across callbacks, task cancellation, nested owners or host implementations. [Agreement](Agreement.lean)

From `core/`, build `Vive.Values.Reference.Primitive`, run `lake env lean --run bench/map-residents/Reference.lean`, and run `lake env lean --run bench/map-residents/Checker.lean`. To check the agreement proof, enter `bench/map-residents`, set `LEAN_PATH` to a scratch directory followed by the Core library directory, compile `Partitions.lean` and `Checker.lean` with `lean -o` into that directory, and run `lean Agreement.lean`.

## Lowering two open entries to Core

The prototype compiles two small typed programs. One swaps the mandatory owners of the first two occupied cells. The other moves both out, tries to acquire a replacement for the first, and settles the displaced owner on success. If acquisition refuses, it restores both original values and returns success to its caller. Both programs can finish after finding zero or one entry. The checker examines every successor, including recovery, before emitting that program. A source acquisition needs a vacant destination and preserves its entire input context on refusal. [Checker](Checker.lean) · [Lowering](Lower.lean)

The generated Core uses existing `slots.find`, `slots.take` and `slots.put` operations, with a word index for each outstanding entry. The type-level brands are erased. Each visited cell is physically vacant until its value is restored. The Lean `restore_two` theorem proves that both checked puts succeed on distinct in-bounds vacancies and recover the original occupancy count. It applies to arbitrary owned values. The prototype currently lowers one synchronous lexical scope over one owned table. The source checker is experimental. Installing multiple-entry syntax in the language, establishing backing identity across escaping calls, and compiling actual in-place references are separate work. [Reference proof](Reference.lean)

The ordinary compiler at `07792f6db13fe13dd6ad50cdb73853e8dcd395a9` checked all five resulting procedures and emitted the scalar entry. The harness constructs real two-word owned allocations, dispatches the selected edit, then drains the table in physical order. Its result encodes both the position and value of every resident. The allocator records the identity and payload of every released owner, rejects duplicate releases and requires zero live allocations after each invocation. Each row covers all 256 occupancy masks of an eight-slot table. The refusal column injects failure once at every allocation attempt for each mask. [Core client](client.vive.in) · [Reproducer](native.py)

| Program | Ordinary calls | Calls with one allocation denied | Recovered while two cells were open | Observed owner releases |
| --- | ---: | ---: | ---: | ---: |
| Swap values | 256 | 1,280 | 0 | 2,816 |
| Replace first value | 256 | 1,527 | 247 | 4,079 |

Clang 18 at `-O2` and at `-O2` with fatal ASan/UBSan gave identical rows. In the 247 recovery calls the original two values retained their original slots. Refusal while building the table instead returned an error, preserved the host output sentinel, and released the acquired prefix. Per profile, the Core interpreter matched 24 ordinary calls and 96 injected refusals from twelve sparse and dense input masks across the two programs. The four Lean modules checked 22 displayed declarations and the model evaluated seven accepted and eleven refused programs.

The two procedures lower to 2,092 bytes of Core source. The whole five-procedure client emits 6,205 bytes of C. GNU `size` reports 2,003 bytes of text at `-O3` and 1,570 at `-Oz` for the uninstrumented x86-64 object, including the root that builds and drains the table. These are object sizes. Runtime latency and a matched Rust baseline remain unmeasured.

Run the experiment with an existing Core build and the matching Lean toolchain.

```sh
python3 bench/map-residents/native.py /path/to/built/core /tmp/map-visits --cc clang-18
python3 bench/map-residents/native.py /path/to/built/core /tmp/map-visits-asan --cc clang-18 --sanitize
```
