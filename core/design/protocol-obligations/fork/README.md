# Returning ownership from two workers

The common Core fork waits for both children and branches on `left_ok && right_ok`. Its checker considers all four ordinary outcome pairs. Each pair must have a joinable frame that fits its destination. The three pairs that return `false` share the same destination. [Checker](../../../Vive/Language.lean) · [Native implementation](../../../runtime/runtime.c)

Consider two workers that keep their owners on success and release them on refusal. The underlying pthread helper ran each combination with real allocations. An unchecked native caller observed these states after joining.

| Left | Right | Aggregate result | Caller still holds |
| --- | --- | --- | --- |
| Refusal | Refusal | False | Neither owner |
| Refusal | Success | False | Right owner |
| Success | Refusal | False | Left owner |
| Success | Success | True | Both owners |

Core correctly rejects the equivalent source at the fork because the shared error continuation would receive different ownership states. A worker that releases its owner on both exits can use the ordinary fork. Its four reference runs and eight generated GCC/Clang runs returned the expected status and released both allocations. [Accepted source](settle.vive) · [Reproducer](check.py)

## When the outcomes can be combined

Suppose all four pairs are possible, and the caller must recover each worker’s exact return state from the aggregate bit alone. Lean proves that this works if and only if each worker has the same state on both of its exits. If both workers change state, any standalone discriminator that recovers their exact pair must distinguish all four outcomes. The proof also connects the rule to the actual Core fork checker and to Values argument admission. Checking both argument lists together prevents two workers from receiving the same nominal slot. Additional borrow, fault and scheduling rules would still be needed for a general typed-storage fork. [Proof and signature reader](../ForkOutcomes.lean)

The checked read-worker library illustrates the distinction. On cancellation success the caller holds `Cancelling`; on refusal it holds `Reading`. Both still owe a join, and two independent cancellations need separate results. The library’s `cancel_and_join` helper discharges that job on either exit, so callers concerned only with outstanding jobs can combine its result. They may still need separate status or output words for their application. [Worker library](../../../examples/resource/pending-read.vive) · [Client](../../../examples/resource/read-jobs.vive)

## Native prototype

The lab adapter uses the existing `vive_parallel` helper and its usual two worker records. It returns the left status in bit one and the right status in bit zero. Decoding the byte selects the correct owners to release. A caller that only needs to know whether both succeeded can test for `3`. Both properties are checked in Lean. The probe runs with two real threads and with forced `pthread_create` refusal, which takes the sequential fallback for these nonblocking workers. [Adapter](status.c) · [Native probe](observe.c)

The following x86-64-v3 object sizes include the wrapper and its callback. The comparison wrappers use the same worker records, calls and compile flags. Eager AND reads both completed flags. The existing C implementation spells the result with short-circuit AND.

| Compiler | Flags | Two bits | Eager AND | Short-circuit AND |
| --- | --- | ---: | ---: | ---: |
| Clang 18 | `-O3` | 117 B | 115 B | 124 B |
| Clang 18 | `-Os` | 118 B | 116 B | 126 B |
| GCC 13 | `-O3` | 159 B | 157 B | 162 B |
| GCC 13 | `-Os` | 160 B | 158 B | 164 B |

For a future typed-storage fork, preserve the two outcomes when the caller needs them. Use the aggregate form when its single error continuation fits all relevant states and the caller only observes the conjunction. The experiment adds no production instruction or public ABI. It covers ordinary returns. Worker faults, deadlock freedom, cancellation progress and pthread latency are outside these results.

Run from `core/` on x86-64 Linux with the pinned Lean toolchain, GCC 13, Clang 18 and binutils.

```sh
lake build Vive vive nativeC
lake env lean --run design/protocol-obligations/ForkOutcomes.lean examples/resource/read-jobs.vive
python3 design/protocol-obligations/fork/check.py
```
