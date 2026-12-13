# One-head document history

Run the [typed walk](walk.vive) from the repository root.

```sh
./vive run surface/tests/algorithms/one-head-history/walk.vive observe 30 13 0 3 5
./dev check packages --match oracle_libraries.py
```

The first command returns `[0,45]`. `run` returns a typed `Result`. `observe`
publishes its tag and payload as two words. The [package client](../../../../core/tests/integration/packages/oracle_libraries.py)
checks Reference and native execution against the same [14 histories](histories.tsv).

## Draft qualification

The measurements below use the [draft client](source.vive) and its pinned tools.

This client follows the order and error policy of DefraDB’s [causal-history walker](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/dag_history/order.vive). It follows a document through up to three revisions, each with at most one previous head. It records the walk in an owned word vector and pops the vector to publish revisions oldest first. On failure it discards the stack and returns the reason. This is a finite application client for Surface’s existing ownership features. The port still owns CID lookup, graph decoding, multi-parent and shared-ancestor traversal.

`prepare` acquires a stack and returns an owning `Result`. The entry propagates a factory refusal; success moves the stack, root and depth limit together into the worker. The worker unpacks the product, traverses with the remaining fuel and calls a private consuming helper on refusal. Writing that helper put eight copies of the same release policy in one place. It changed the authored file from 3,045 to 3,033 bytes, so its value here is keeping finalization consistent. This comparison did not measure whole-agent costs.

## Replay

Build the pinned Core tools, then run from the repository root:

```sh
python3 surface/tests/algorithms/one-head-history/replay.py --lake /path/to/pinned/lake
```

To check the generated Core by-value C header, build and link a separate C caller using the same 14 histories in each call mode:

```sh
python3 surface/tests/algorithms/one-head-history/replay.py --value-library --lake /path/to/pinned/lake
```

The caller compiles against the header from `nativeC export-many --value-root`, links to the compiled shared library, and checks both the outer call status and the inner Surface result. The separate public Surface packaging command `build-lib` rejects this client on Linux with `S_EXPORT_GROUP` because its private implementation owns a vector. On macOS that command requires native Linux shared libraries.

The runner needs a C compiler and uses a temporary build directory. Pass `--out DIRECTORY` to retain emitted Core, C, shared libraries and the native summary. It compares the [local Core walker](order.vive) and both Surface call modes with a recursive oracle. For the Surface entries, the arguments encode three parents as base-four digits (3 means no parent) and three availability states as base-three digits (0 missing, 1 valid, 2 invalid). The low digit always describes node zero. Successful order uses base-four digits 1 through 3 in visit-completion order. Ordinary refusal carries one of the original five reason codes. The original port comparison also checks the exact problem node on refusal (the root on success), the reported count and all three aligned output words. Each call starts with a sentinel in every word; the unused tail must survive. The Surface projection returns only reason and committed order.

The 145,152 exhaustive inputs cover 64 parent graphs, 27 availability patterns, three roots, four depth limits and seven fuel budgets. A second receiver sends the 14 [literal histories](histories.tsv) through Core Reference in both call modes, including a three-node cycle, detached cycle and competing failure reasons. It checks represented outcomes and zero remaining elements. Empty heap is not a native terminal-count or resource identity measurement. The cases use successful allocations; they do not inject allocation denial.

## Recorded run

The compiled provider query, Core Reference and native pointer ABI ran on Apple M5 Max with the pinned Lean toolchain and Apple Clang. At `57bc34d35fbb80b4a9d0612cd8c7d2a6d8af0f96`, the recursive oracle, original Core port and both O2 Surface native workers agreed on the entire domain. There were 8,364 ordered successes, 33,456 missing, 33,456 invalid, 7,362 cycles, 34,704 depth refusals and 27,810 fuel refusals. The two Reference modes each agreed on all 14 selected histories and retained zero elements. These are repeated executions of one corpus against three implementations. They add Source application coverage to the existing vector/provider reasoning. The full port can carry more than one parent; this comparison covers the one-head projection. Results do not establish performance or a proof for an unbounded history.

On x86-64 Linux (Xeon Platinum 8573C, Clang 18.1.3) and macOS (M5 Max, Apple Clang), both inline and shared exports returned all 14 original literal histories through the generated by-value C header. The normal Linux `build-lib` result fixture built and its caller ran; packaging this private-owner client returned `S_EXPORT_GROUP`.

Two informed mutations of the generated Core-port C wrapper confirmed the receiver detects an impossible unsigned word count before reading result storage and detects an edited final byte after refusal. Both were caught on the first all-missing, zero-fuel input.

The first Source attempt used different argument names from `vector_push[word]` and was rejected. Matching the provider’s formal names fixed admission. An older cached Core executable rejected the generated private resource header; an independent build of the producing revision admitted the same emitted procedures. The first export command also used a C symbol without the required `vive_` prefix. Neither was a failing traversal result. The oracle preceded execution. The selected inputs preceded the Reference run; the literal TSV was transcribed from the oracle afterward.
