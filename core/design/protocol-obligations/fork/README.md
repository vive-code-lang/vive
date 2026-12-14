# Returning ownership from two workers

In the System graph, `fork` waits for both children and branches on `left_ok && right_ok`. Its checker considers all four ordinary outcome pairs. The three pairs that return `false` must each deliver a frame that fits the same error continuation. This study asks when the caller needs more information to recover the right owners. [System checker](../../../Vive/Language/Check.lean) · [Native implementation](../../../runtime/runtime.c)

When writing typed storage source, use `parallel` for separate continuations for both successes, left success, right success, both refusals and failure to launch. That contract defines which owners arrive at each label. The four-way adapter below explores dispatch after a System join. [Typed worker contract](../../../spec/SPEC.md#joined-workers-in-typed-storage) · [Source example](../../../spec/examples/storage-parallel.vive)

Consider two workers that keep their owners on success and release them on refusal. The underlying pthread helper ran each combination with real allocations. An unchecked native caller observed these states after joining.

| Left | Right | Aggregate result | Caller still holds |
| --- | --- | --- | --- |
| Refusal | Refusal | False | Neither owner |
| Refusal | Success | False | Right owner |
| Success | Refusal | False | Left owner |
| Success | Success | True | Both owners |

Core correctly rejects the equivalent source at the fork because the shared error continuation would receive different ownership states. A worker that releases its owner on both exits can use the ordinary fork. Its four reference runs and eight generated GCC/Clang runs returned the expected status and released both allocations. [Accepted source](settle.vive) · [Reproducer](check.py)

## When the outcomes can be combined

Suppose all four pairs are possible, and the caller must recover each worker’s exact return state from the aggregate bit alone. Lean proves that this works if and only if each worker has the same state on both of its exits. If both workers change state, any standalone discriminator that recovers their exact pair must distinguish all four outcomes. The proof also connects the rule to the actual Core fork checker and to Values argument admission. Checking both argument lists together prevents two workers from receiving the same nominal slot. The typed worker contract above also specifies the borrow, fault and launch rules. [Proof and signature reader](../ForkOutcomes.lean)

The checked read-worker library illustrates the distinction. On cancellation success the caller holds `Cancelling`; on refusal it holds `Reading`. Both still owe a join, and two independent cancellations need separate results. The library’s `cancel_and_join` helper discharges that job on either exit, so callers concerned only with outstanding jobs can combine its result. They may still need separate status or output words for their application. [Worker library](../../../examples/resource/pending-read.vive) · [Client](../../../examples/resource/read-jobs.vive)

## Native prototype

The lab adapter uses the existing `vv_rt_parallel` helper and its usual two worker records. It returns the left status in bit one and the right status in bit zero. Decoding the byte selects the correct owners to release. A caller that only needs to know whether both succeeded can test for `3`. Both properties are checked in Lean. The probe runs with two real threads and with forced `pthread_create` refusal, which takes the sequential fallback for these nonblocking workers. [Adapter](status.c) · [Native probe](observe.c)

The following x86-64-v3 object sizes include the wrapper and its callback. The comparison wrappers use the same worker records, calls and compile flags. Eager AND reads both completed flags. The existing C implementation spells the result with short-circuit AND.

| Compiler | Flags | Two bits | Eager AND | Short-circuit AND |
| --- | --- | ---: | ---: | ---: |
| Clang 18 | `-O3` | 117 B | 115 B | 124 B |
| Clang 18 | `-Os` | 118 B | 116 B | 126 B |
| GCC 13 | `-O3` | 159 B | 157 B | 162 B |
| GCC 13 | `-Os` | 160 B | 158 B | 164 B |

Preserve the two outcomes when the caller needs them. Use the aggregate form when its single error continuation fits all relevant states and the caller only observes the conjunction. The experiment adds no production instruction or public ABI. It covers ordinary returns. Worker faults, deadlock freedom, cancellation progress and pthread latency are outside these results.

## Checked native join

The prototype takes an already checked heap-only Core program, a fork site, two worker procedures and four continuation procedures. The continuation order is both refused, right succeeded, left succeeded, both succeeded. Core splits the caller's frame and checks the workers' inputs. For each outcome pair, it joins their declared exits and checks an ordinary tail call to the corresponding continuation. That call must accept the joined frame and fit the enclosing caller on **both** of its own exits. The [projection proof](../../../../proofs/lean/ViveProofs/Protocols.lean) shows that the scheduler retains each checked procedure’s origin, visibility and field identities. The plan uses the Core argument checker to compare the declaring file, layout and ordinal of each protected slot. Two files can each declare a `Token` without sharing its fields. [Checker and Lean model](JoinPlan.lean) · [Source fixture](owners.vive)

Lean proves a property of the boundary after both children return. Given disjoint territories in the Core model, two represented child exits in the same valid world can be recombined into a concrete state represented at the selected continuation's entry. The proof also establishes that either return of the continuation fits its caller. A separate theorem checks that the generated branch selects the same procedure for every pair of outcome bits. [Join theorem and routing rule](JoinPlan.lean)

The generated C contains just the workers, continuations and reachable callees selected by the plan. Each receives the caller's actual saved words. In the fixture, the right worker pushes 79 on top of 83 supplied by the caller. A continuation reads them back in that order after the join. If only one child's status affects the destination, the emitter tests that bit. If only joint success matters, it uses the ordinary conjunction-returning fork. Two workers that release everything can still choose a different application result when both succeed. [Row adapter](../../../Vive/Compiler/RowAdapter.lean) · [Worker emitter](../../../Vive/Core/Native/WorkerBody.lean) · [Runtime adapter](status.c)

The fixture admits four of 2,500 possible routing tables for its two worker choices and five destination choices. One rejected continuation has precisely the right input but returns an owner to an empty-handed caller. For a cross-file call, the plan resolves the worker’s name using the caller’s imports. Three probes reject private or incorrectly branded calls. Five admitted plans exercise 20 distinct inputs. All 40 interpreter executions, 120 selected native executions and 20 native executions of the explicit four-case control agree on the result and every row. The native profiles include forced pthread-creation refusal, GCC 13 ASan/UBSan and Clang 18 LTO. Swapping the two mixed cases leaves a real owner live. [Replay](check_plan.py) · [Host observer](driver.c) · [Module-boundary probe](scope-lib.vive)

The table measures the entire generated dispatch unit's text and read-only data in bytes on x86-64-v3 at `-O3`. Each cell gives the selected lowering followed by a switch over all four outcomes with the same procedure bodies. This includes any inlined cleanup, worker and continuation code. The common runtime and separately linked fork adapter are excluded. [All 40 object measurements, including `-Os`](sizes.tsv)

| What the caller distinguishes | Clang 18 selected / four-way | GCC 13 selected / four-way |
| --- | ---: | ---: |
| All four outcomes | 512 / 512 | 557 / 557 |
| Left worker | 374 / 434 | 435 / 474 |
| Right worker | 381 / 436 | 435 / 477 |
| Same destination every time | 274 / 274 | 335 / 335 |
| Both succeeded despite identical terminal ownership | 317 / 373 | 368 / 402 |

This is an internal lowering experiment for the System graph. Its ordinary `fork` branches on the conjunction. The theorem starts at ordinary returns and assumes a common valid world. It gives no bound on worker progress or deadlock. Fault unwinding, typed storage concurrency and emitted C correctness are outside the join theorem. Neither fork latency nor whole-binary size was measured.

## Compare the caller's outcomes

Run from `core/` on x86-64 Linux with Python 3, the [pinned Lean toolchain](../../../lean-toolchain), `gcc-13`, `clang-18` and binutils. The join-plan check uses ASan/UBSan and the gold linker with the LLVM LTO plugin.

```sh
lake build vive nativeC Vive.Compiler.RowAdapter
lake env lean --run design/protocol-obligations/ForkOutcomes.lean examples/resource/read-jobs.vive
python3 design/protocol-obligations/fork/check.py
out=$(mktemp -d)
python3 design/protocol-obligations/fork/check_plan.py --out "$out"
```

The signature reader prints the live slots after each read-worker outcome. `check.py` compares the ordinary fork with the two-bit adapter. For the checked join, inspect `$out/admission.tsv` for accepted routing tables and `$out/sizes.tsv` for object sections. The per-plan directories contain the reference and native observations for each pair of child returns.
