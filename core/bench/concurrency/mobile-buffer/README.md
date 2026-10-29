# Transferring resource-bearing buffers between workers

A single source library implements channels of `buffer<T>`. On a successful send the queue owns the entire buffer. On a refused send the caller still owns the same backing allocation and its elements. A receive publishes a descriptor only on success. The existing capacity-one C provider moves descriptors without reading or destroying their elements.

The compiler infers which type parameters must be mobile from parallel worker arguments and descriptor transfers, including transfers inside a worker whose arguments are all scalar. Those obligations propagate through generic calls to a fixed point. An ordinary record can move if its fields can move. A sealed resource or private record also requires its defining module's `mobile` declaration. A type parameter that appears only as a phantom carries no data. A worker can construct, use and settle a thread-affine resource locally.

The source declaration `private foreign trusted transfer nounwind` exposes a uniform C descriptor ABI. Only the host can grant authority to the declaring module. The provider must be thread-safe, preserve the worker's cancellation state, move whole descriptors with the declared success/refusal custody, and leave elements alone. The checker cannot verify the implementation of a Rust or C provider from its declaration.

## Native witnesses

- The file library hides a file descriptor inside the nominal `OpenFile` resource. A producer opens a real pipe and Unix-domain socket, sends each inside a `FileEntry`, and the receiver reads and closes it. The full-queue test observes the same backing on refusal and retry. A closed-peer refusal returns the original live file to its caller. Each profile ran 27 roots, closed 27 descriptors once and settled 24 on another worker. The cases also cover denied buffer allocation, denied file acquisition, a real failed read followed by reported failure, and denied pthread creation.
- The cursor library hides an original Rust `Box<Cursor>` behind a nominal `DbCursor`. A Vive client opens two cursors in one buffer. Their Rust handles stay distinct while both are live. The receiving worker reads through unsigned wraparound, observes EOF twice per cursor, and closes each original allocation. Denied dispatch leaves the parent to drain its two cursors. A closed-peer case recovers an empty cursor and the exact attempted backing. Each profile ran 12 roots, closed 15 cursors, settled six on another worker, read 42 words, preserved 30 EOF sentinels and ended with zero live cursors. The mixed export also runs a tagged word session through the same C send and receive symbols.
- The initial direct C-to-Rust control is retained under `rust-cursor/`. Its original source was authored for the Vive DefraDB workstream. The control opened three cursors, read seven words, checked four EOFs and closed all three. The new client uses the same Rust functions. Both builds link the same optimized Rust static library. The fatal ASan/UBSan profile instruments the C units.

Against the word-only compiler baseline, the generic compiler admitted ten controls and rejected fourteen misuses, including an affine payload sent indirectly from a worker, a forged private cursor and a read after close. The earlier word-channel suite retained 114 checked calls per profile, two concurrently resident channel instances, six cancellation controls across both profiles, and 36 reference outcomes. Seven existing exports emitted identical C to the word-only implementation. All fourteen matched Clang 18 objects were byte-identical at `-O3` and `-Oz`. The checked word-session object contained 973 and 1,382 bytes of text, respectively. These are object-size measurements.

The [reference join proof](../../../Vive/Values/Reference/ParallelReturn.lean) uses the disjoint capture lists checked by `Parallel.site`. Each worker can replace, retain or consume its own slot on either ordinary exit. Applying the actual frame moves and return writes in either order produces the same complete caller slot array, and each publication preserves the sibling’s captured slots. The ordinary-return lemma takes a supplied continuation with no parent windows; it does not establish the origin of that continuation or worker frame. A rejected dispatch takes the unstarted edge with the original slots, stack and memory. This result concerns slot custody. The channel’s mutex, thread scheduling and external effects have separate implementations.

## Reproduction

From `core/`, with Lean 4.19, Rust and Clang 18 installed:

```sh
lake build vive nativeC nativeOwn
python3 bench/concurrency/mobile-buffer/admission.py /tmp/vive-mobile-admission
python3 bench/concurrency/mobile-buffer/check.py /tmp/vive-mobile-native --cursor-fixture
lake env lean bench/concurrency/mobile-buffer/Axioms.lean
```

The runner writes emitted C, commands, diagnostics and host outputs in its output directory. The two profiles are Clang `-O3` and `-O1 -fsanitize=address,undefined -fno-sanitize-recover=all`. Existing programs and matched object sizes are recorded in [word-objects.tsv](word-objects.tsv). The source-checker and foreign-output lemmas describe the actual obligation collector and descriptor occupancy. The provider's mutex, Rust allocator and OS descriptor behavior are exercised by the native witnesses.
