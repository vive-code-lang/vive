# Hash collection histories

From the repository root, run `./benchmarks/bench check hash-set-owned-grow-4096` to check this workload or `./benchmarks/bench run hash-set-owned-grow-4096` to time it. Maintained shapes: `hash-set-owned-grow-4096`, `hash-set-owned-reserved-4096`, `hash-map-iter-owners-consume-sparse`, `hash-map-owned-grow`. Additional catalog shapes are selectable by explicit name; use `./benchmarks/bench list '*'` to find them.

Each native case runs the same checked Core entry and a matched C++ and Rust control. A lifecycle includes construction, queries or edits, observations and destruction. Cases with `clear_interval` as their unit measure the interval between the original clear markers. Their empty-bracket cases measure the cost of reading the clock. [Original interval protocol](../../../../../core/bench/hash-storage/region/README.md)

The scalar driver checks the status and digest of every input before timing the final input. A mismatch reports the argument tuple and both observations. Mutable map cases check every output word, visit count and buffer boundary, including a short-output refusal. Power-of-two permutation cases retain the original mask and odd multiplier. Most timed tables contain 128 or 256 entries. Selected cases retain 4,096 entries, 256 full collisions or 32,768 reserved empty slots.

The empty and singleton shapes time a complete default table lifetime at each size.
The grow scenario validates both inputs and times its 128-entry input. The separate
clocks expose the tradeoff between allocating at construction and allocating on
the first insertion.

Manifests name the historical Vive program and native controls. The generated cases call the original template builders in a private source directory. The shuffled-set case applies the retained patch to Vive, C++ and Rust. The set-iteration sources and allocation table come from `addd9feb65`, with the Core library import adjusted to its location here. The new C++ clear, resize, drain and replace controls use standard unordered containers and the project’s existing word and owning-key hash functions. Each manifest identifies its Rust control and any layout flags.

From the repository root, `./benchmarks/bench list --area hash` lists the native cases. `./benchmarks/bench coverage --area hash --details` links each historical result to its native cases and available replay. Replays check the retained measurements. The native cases use the compiler revisions selected for the current run. [Benchmark commands](../../../../README.md)
