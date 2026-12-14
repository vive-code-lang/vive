# Checking collection behavior and cost

When a change affects a collection, start with the client behavior it could change. Growing a deque can move its backing while every payload still belongs to the same logical element. A lookup digest checks the values after growth. An allocator trace can also tell you which owner moved, which allocation failed, and whether each payload was released exactly once. Use the [library guide](../../std/README.md) to find the operation and its contract.

## Check the operation

From the repository root, use the [Core toolchain](../../README.md#try-it) and a C compiler. Run the [word collection tests](../../std/tests/collections/check.py) through the test driver.

```sh
make test-stdlib-collections PYTHON=python3
```

The driver builds the native exporter and compares vector, deque, map and set operations with independent Python expectations. To run only the [map and set traces](../../std/tests/collections/tables.py), use `./dev check stdlib --match collections/tables.py`. You can also select [vectors and deques](../../std/tests/collections/sequences.py), [capacity constructors](../../std/tests/collections/capacity.py) or [bit and storage operations](../../std/tests/collections/primitives.py) by path.

For a change to an owning collection, follow it with a client that checks the lifetime of the affected element. For example, truncation should release the removed suffix in order and leave the backing available for refill. From `core/`, after `lake build vive nativeC`, run the [truncation probe](../vector-truncate/README.md) with Rust 1.88.0 and a C compiler with address and undefined-behavior sanitizers.

```sh
export CC="$(command -v gcc)"
export RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
python3 bench/vector-truncate/check.py --sanitize
```

The summary reports stock Rust histories, native allocation and drop histories, Reference runs, and rejected clients. For each truncation history, the [shared runner](../../tests/integration/reference_cases.py) checks the native allocation attempts and releases against the probe’s oracle. It sends the same inputs and refusal index to Reference and checks the status and digest. Lake builds the reader on demand. The reader loads the program once and starts each call with fresh memory.

The hash collection and packed byte probes also use this reader. It checks that read-only bytes stay unchanged. The [packed lookup probe](../packed-lookup/check.py) checks the complete mutable query on both exits. The [map filter](../map-filter/check.py) and [set filter](../hash-filter/check.py) get their worker symbols from the manifest emitted with the C source. Each runs an unchanged copy and a second copy that observes resident addresses and releases.

A mismatch in a rejected client concerns what the compiler admits. A mismatch in the allocation trace concerns what the generated program did after admission. Keep the failing case and the first differing event when reporting either.

Some probes take two directories. The **issuer** is the `core/` checkout supplying the built compiler, Lean libraries and runtime. The **output** is a new directory the probe will create. For a same-revision comparison, run from `core/` with `"$PWD"` as the issuer. Use `lake env` for probes that invoke Lean so their imports include the project dependencies. Keep `CC` set to the absolute compiler path to select its sanitizer runtime. Each local guide shows the argument order.

The [deque reserve](../deque-exact/README.md), [resize](../sequence-resize/README.md), [vector extension](../vector-extend-within/README.md), [mutable map](../map-mut/README.md) and [sparse move](../sparse-run/README.md) probes run `lake exe referenceCases` in the issuer. You can run them directly with Python. For each source they save a `reference.tsv` containing the scalar inputs, expected result and expected bytes in order. The [reader](../../tests/integration/ReferenceCases.lean) starts each call with a fresh view filled with `0xff` and checks owner release. The [Python client](../host_oracle.py) compares the result and all the bytes, including those the procedure left untouched.

Some probes also compare allocation counts. For example, the [UTF-8 range checker](../utf8-view/check.py) expects one allocation attempt for a valid nonempty input, including when the allocator refuses it. The [scalar extension checker](../scalar-extend/check.py) expects zero owners. In a Python [test call](../../tests/integration/reference_cases.py), set `attempts` or `owners` to the exact count you expect. Every call checks that the program released its owners and held elements.

## Measure a change

From the repository root, list the maintained cases and run the two vector capacity policies on the same payloads. The [suite guide](../../../benchmarks/README.md) covers comparing two revisions, inspecting the generated C and replaying a saved observation.

```sh
./benchmarks/bench list --area stdlib
./benchmarks/bench run 'vector-owned-*' --out /tmp/vive-vector-comparison
```

| Question | Example case | What the clock covers |
| --- | --- | --- |
| How much does vector reservation save? | [`vector-owned-grow`, `vector-owned-reserved`](../owned-vector/README.md) | Build 4,096 tagged records with two-word payloads, pop half, then dispose of the remainder. |
| Does hash table growth matter? | [`hash-set-owned-grow-4096`, `hash-set-owned-reserved-4096`](../owned-collections/README.md) | Insert, attempt duplicates, probe, remove and dispose with the same key count. |
| What happens when hashes collide? | [`hash-policy-reserved-collisions`](../hash-bound/README.md) | Build with a constant hash policy and exercise the resulting chains through disposal. |
| How much does consuming a sparse map cost? | [`hash-map-iter-owners-consume-sparse`](../map-iteration/README.md) | Construct, iterate and release the table. |
| What does a wrapped deque cost to grow? | [`wrap-words-head-quarter`](../deque-gap/README.md) | Build, rotate, grow and drain the ring. |
| What does priority order cost for owning elements? | [`heap-owner-build-pop`](../heap-storage/README.md) | Build a heap and pop its elements. |
| What does splitting an ordered map cost? | [`btree-split-midpoint`](../btree-order/README.md) | Build, split and consume both trees. |
| How much time does the retain traversal itself take? | [`btree-retain-region-map-half`](../btree-retain/README.md) | Start with an initialized map and time the traversal that removes half its entries. |

A case reported **per input resident** divides its elapsed time by the number of input elements. A case reported **per lifecycle** gives the elapsed time for one whole invocation. The unit and the timed region answer different questions. In the vector case, the per-element time includes construction and destruction. In the retain case, construction and final readback are outside the markers.

## Recover an earlier run

The [word collection results](RESULTS.md) and operation guides record individual studies. Use their original source and compiler revisions for measurements or fixture checks that depend on a particular layout, admission rule or diagnostic. In the [historical catalog](../../../benchmarks/README.md#historical-performance-evidence), search by workload with `./benchmarks/bench coverage QUERY --details` from the repository root. The [artifact guide](../../../docs/artifacts/README.md) describes how to restore the recorded inputs and raw observations.
