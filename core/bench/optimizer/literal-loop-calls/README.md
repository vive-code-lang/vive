# Inlining calls to small counted loops

When a caller passes a constant to a private worker, Clang can use it to simplify the worker's loop. Core reads the literal from the checked SSA call argument and the bound from the callee’s induction facts. For bounds from four through eight, it marks the call for inlining in x86-64 Clang speed builds. The callee still executes its original checks, writes and success or refusal branches. The loop comparison and increment are a selection heuristic. Core makes no assumption that the loop executes an exact number of iterations.

The implementation is in [the worker planner](../../../Vive/Core/Optimize/Loops/Worker.lean). The scalar regression has a worker stop after two iterations and return an error. Its caller sees the partial sum on that edge. From `core/`, run `lake build nativeC`, then `CC=clang-18 python3 bench/scalar-inputs/check.py`.

## Native results

The measured compiler was `f744557e516a3ba40911775641bc1200f876ddf9`, based on `1ff4112a6fe0412c58d6c8634db397f5e8f472b7`. The same inputs, native compiler options and program boundaries were used on both sides. Instruction counts are Callgrind guest instructions on x86-64 with Clang 18.1.3 at `-O2`. Each runtime count reproduced twice.

| Operation | Parent instructions | Changed compiler instructions |
| --- | ---: | ---: |
| Registered N64 ADPCM callback, one 9-byte block | 9,729 | 8,887 |
| Registered N64 ADPCM callback, 803 blocks in two packets | 1,655,949 | 979,823 |
| DefraDB genesis DAG-CBOR, zero fields | 1,520 | 1,520 |
| DefraDB genesis DAG-CBOR, one field | 1,927 | 1,861 |
| DefraDB genesis DAG-CBOR, two fields | 5,676 | 5,569 |
| DefraDB genesis DAG-CBOR, short token refusal | 272 | 274 |

The N64 source in this experiment has eight explicit calls to the same checked private worker, one per output lane. The compiler selected lanes four through seven. The emitted translation unit grew from 4,889 to 4,953 bytes of machine code. The separately released, factored decoder at `1c074d64` produced identical C and objects on both sides. The timing of a complete FFmpeg process and the speed of Rust or C++ were outside this study.

The real FFmpeg decoder reproduced all 25,696 publisher PCM bytes. Across 49 cases, both arms produced the same 98 retained frame streams, allocator and release events, and results after short input and injected allocation failure. The DefraDB program used actual content IDs. Its three successes and four refusals matched in return value, written length and every byte of the output and scratch regions, including partial writes.

## Selection and size

A broader trial accepted bounds up to 32. The HTTP response header grew from 947 to 1,411 bytes, and a successful HTTP 200 response took 1,454 instructions instead of 1,221. The four-through-eight rule leaves both HTTP response exports identical to the parent. Selecting only lanes zero through three in the N64 program also failed to reduce the full callback instruction count.

The parent and candidate agreed on all 1,281 registered port export requests at the parent revision. Both accepted 954 and returned the same diagnostics on the other 327. Twenty-five generated C units changed. Across those separately compiled x86 Clang speed exports, 15 text sections shrank, five grew and five kept the same size, for a total reduction of 1,797 bytes. The largest increase was 96 bytes in `pn_receive`. Four speed-mode objects and all 25 objects in each of Clang `-Os` and GCC `-O2` were byte-identical. Adding the sizes of independent exports does not measure a linked application's size.

We also counted instructions in the normal Core compiler process, excluding the C compiler. Two invocations per side, ordered parent/candidate/candidate/parent, gave increases of 0.24% on the eight-call N64 source, 0.12% on the factored source, 0.42% on the HTTP request, 0.15% on the genesis writer and 0.06% on the resource call. The full Lean build completed 610 targets. Its audit checked 7,726 public theorem declarations. This change requests inlining from Clang and adds no new proof about machine code.
