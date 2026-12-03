# Native call boundaries on M5 Max

Reading four bytes took 2.81 ns through separately compiled Core workers and 1.34 ns with ThinLTO. The host signature, checked Core and six emitted C units were identical between package builds. Compiling the same C bodies together at ordinary `-O3` produced the same 45 ARM64 instructions per export as ThinLTO and whole-source `nativeC`, including the host pointer checks and the bounds test.

## Four-byte readers

The direct client calls `wire_read`, then `wire_copy<word>` to publish the word and its consumed width of four. The guarded client proves the read fits. Core imports the load into that client before Clang runs. The current import policy requires a saved access check, so the copy helper stays separate in both. Its type argument is already concrete. [Checked import decision](../../../core/Vive/Core/Optimize/ImportBody.lean) · [Vive fixture](../../../core/tests/integration/packages/)

The middle rows change which bodies Clang sees in one C translation unit. The by-value row keeps the units separate and passes the retained view and words by value. All rows use the same public ABI. Internal call counts describe one successful read. Medians are nanoseconds per exported call.

| Build | Direct ns | Guarded ns | Direct calls | Guarded calls |
| --- | ---: | ---: | ---: | ---: |
| Separate objects | 2.807 | 2.255 | 3 | 2 |
| Separate, retained inputs by value | 2.648 | 2.179 | 3 | 2 |
| Host and entry worker together | 2.667 | 2.140 | 3 | 2 |
| Read helper with its caller | 2.250 | 2.253 | 2 | 2 |
| Copy helper with its callers | 2.583 | 1.929 | 2 | 1 |
| Both helpers with their callers | 1.982 | 1.945 | 1 | 1 |
| Host, entry and helpers together | 1.336 | 1.337 | 0 | 0 |
| Separate with ThinLTO | 1.337 | 1.332 | 0 | 0 |
| Whole-source nativeC | 1.336 | 1.332 | 0 | 0 |

The separate host reserves 80 bytes of stack, spills the view and index, and passes their addresses alongside two temporary output slots. On the direct path the entry worker reserves another 64 bytes, reloads the inputs and spills them again for the reader. It fetches the result from a temporary, passes it by address to the copy helper, and tests the returned status even though that helper always succeeds. The guarded worker reserves 32 bytes and calls only the copy helper. All three boundaries use ordinary direct branches within the library. [Package worker ABI](../../../core/Vive/Compiler/Package/Native.lean) · [Linked call emission](../../../core/Vive/Core/Native/WorkerBody.lean)

Passing retained inputs by value reduced peak stack depth from 144 to 96 bytes for direct and from 112 to 64 for guarded. It saved a paired median of 0.17 and 0.09 ns respectively. Making the read body visible saved 0.56 ns on direct and 0.01 ns on guarded. With both helpers visible, the remaining host call still stages outputs to preserve their values on refusal. Once Clang sees the entire success path, it emits one 32-bit load and writes the word and the constant four straight to the host outputs. The refusal path leaves both untouched. Neither export needs a stack frame.

## DefraDB index selection

The unchanged port scores two fields per candidate against two matching conditions. All candidates qualify. The ordinal with the smallest estimate varies across four prepared inputs. The clock includes the public call, scoring and selection. Packing and database I/O are outside it. [Ranker](https://github.com/vive-code-lang/vive/blob/63e89a7ce9a2ff7ae47c7ce2add76b0b71a45117/ports/defradb/index_ranker/rank.vive) · [Workload and expected winners](../../studies/core/compiler_exports/package_ranker.cpp)

| Build | 2 candidates, ns/decision | 16 candidates, ns/decision | Internal call sites |
| --- | ---: | ---: | ---: |
| Separate objects | 20.86 | 132.51 | 5 |
| Separate with ThinLTO | 20.95 | 132.09 | 5 |
| Separate, retained inputs by value | 20.82 | 132.53 | 5 |
| All bodies together, workers have external linkage | 21.58 | 132.14 | 5 |
| All bodies together, workers have internal linkage | 15.97 | 107.72 | 1 |
| Whole-source nativeC | 16.33 | 109.68 | 1 |

ThinLTO imported `first_field_eligible` into the `index_shape` unit. Apple LLVM then declined to inline it at cost 250 against a threshold of 250. Its import log lists no other body. The separate and ThinLTO binaries both call `index_shape` per candidate and `field_bonus` inside the field scan.

The two builds with all bodies together differ only in C linkage. Both libraries export only `vive_rank_select`. With externally linked workers, Clang priced inlining `field_bonus` into its adapter at 305 against a threshold of 250. With a private worker, the same call received a cost of −14,695 and Clang inlined it. LLVM credits inlining the last use of a local function because it can remove the standalone body. These costs are inliner units. The private-worker build saved a paired median of 4.44 ns for two candidates and 24.53 ns for sixteen against ordinary separate compilation. [LLVM inliner cost model](https://github.com/llvm/llvm-project/blob/llvmorg-21.1.0/llvm/lib/Analysis/InlineCost.cpp) · [LLVM ThinLTO](https://clang.llvm.org/docs/ThinLTO.html)

These measurements favor compiling a closed group of private callees with its caller and giving those definitions internal linkage. The general entry points still serve independently distributed native workers and shared instances. The existing edit-latency study can measure the rebuild cost of changing the grouping.

## Replay

The producing revision was `63e89a7ce9a2ff7ae47c7ce2add76b0b71a45117`, with Apple Clang 21.0.0 (clang-2100.4.1.1) on an arm64 M5 Max running macOS 26.7.2. The study collected 15 shuffled blocks per seed, for 30 observations per cell. Each reader sample used eight million warm-up calls and eight million timed calls. The harness checked every offset against an independent decoder, including the three refusals per 256 offsets. Each ranker sample timed 120,000 decisions and checked the winner and overflow result. Times measure execution after compilation. [Study](../../studies/core/compiler_exports/package_boundaries.py)

```sh
MACOSX_DEPLOYMENT_TARGET=14.0 python3 benchmarks/studies/core/compiler_exports/package_boundaries.py \
  --work /tmp/vive-call-boundaries --seeds 9281 20261106 --blocks 15 \
  --calls 8000000 --decisions 120000
python3 scripts/artifacts.py restore core-package-call-cost-m5 --from release
```

The evidence group contains the 1,020 samples, linked disassembly, bounds remarks, and Clang and ThinLTO inlining remarks. Instruction comparisons normalize branch destinations to instruction positions within each function and preserve opcodes, registers and immediates. The link producing the ThinLTO remarks reproduced the measured instructions in both workloads. [Evidence catalog](../../../docs/artifacts/catalog.json)
