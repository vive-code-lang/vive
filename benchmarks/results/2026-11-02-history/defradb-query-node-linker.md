# Rust76 query policies in the registered node

Neither checked provider showed a pre- to post-unification slowdown that met the two-seed 5% screen on the Xeon Platinum 8573C. The comparison covers 24 query/state combinations. Four offset-heavy combinations still took 15–24% longer with post-unification C than with the corresponding generated Rust policy. Streaming and initial cursor scanning exposed three smaller differences against the original handwritten Rust implementation.

## Historical linker experiment

The five treatments build the actual Rust DefraDB query crate at `76e33a06` with the Vive policies at `6ca5741a`. Each treatment has a normal executable, a traced executable, an allocation-counted executable and a named-symbol companion. The ordinary build compares Clang machine objects with generated Rust. The Rust linker-plugin builds compare generated Rust, opaque Clang machine objects and actual Clang LLVM bitcode.

The original and fresh runs each passed 360 independent application checks, then executed 720 balanced groups with 3,600 process launches. Each query runs from fresh and initialized state. The retained launch tape independently reproduces all 960 reviewer clock comparisons. The named companions have byte-identical linked text to their corresponding timed executables. On this worker the two bounded schedules took 0.68 and 0.79 seconds. The complete fresh schedule took 325.18 seconds.

| Query and state | Original ordinary C / generated Rust | Fresh ordinary C / generated Rust | Fresh Clang bitcode / opaque Clang objects under Rust linker LTO |
| --- | ---: | ---: | ---: |
| Offset page, fresh | 1.204× | 1.190× | 0.904× |
| Offset page, initialized | 1.145× | 1.162× | 0.915× |
| Exhausted offset, fresh | 1.207× | 1.249× | 0.907× |
| Exhausted offset, initialized | 1.213× | 1.201× | 0.878× |

The opaque plugin build retains one transfer to a checked export in each of the limit and cursor workers. Passing the Clang bitcode to the same Rust linker removes both transfers. The linked limit worker shrinks from 1,211 to 1,105 bytes and the cursor worker from 8,325 to 8,256 bytes.

## Frozen issuers

The shipping experiment built the unchanged Rust76 implementation and both frozen checked policy providers in the same registered node. Its 15 products passed 360 query checks. Each of two ten-block seeds ran 240 groups and 1,200 fresh processes. The screen requires a median of at least 1.05 in both seeds and a paired 95% lower bound above 1 in both.

The `b5df8260c` issuer reproduces all five historical Rust exports and both complete historical C objects. The `c6014b6e7` issuer changes the generated Rust text and emitted C while producing byte-identical Clang objects for the limit and backward cursor. The forward cursor procedure has an identical body across revisions. Its post-unification declaration marks value inputs and vacant result slots explicitly. The old issuer refuses the new declaration, and the new issuer refuses the old borrowed string exits. Adding only `val` to the two strings also fails on both. Each frozen build therefore uses its matching checked declaration and the Rust-facing adapter from that same source revision. The complete linked C nodes have equal text lengths of 365,147 bytes with differing text bytes. The generated-Rust node text is 364,756 bytes before and 364,708 bytes after.

| Standing comparison | Median, seed 20261102 | Median, seed 20261103 |
| --- | ---: | ---: |
| Fresh exhausted offset, C / handwritten Rust | 1.281× | 1.288× |
| Initialized exhausted offset, C / handwritten Rust | 1.267× | 1.263× |
| Fresh offset page, C / handwritten Rust | 1.227× | 1.213× |
| Initialized offset page, C / handwritten Rust | 1.198× | 1.214× |
| Fresh full stream, C / handwritten Rust | 1.055× | 1.061× |
| Fresh full stream, generated / handwritten Rust | 1.057× | 1.091× |
| Fresh slow boundary, generated / handwritten Rust | 1.063× | 1.071× |

Three investigations account for all eleven standing observations. Four offset configurations each exceed the screen against both handwritten and generated Rust. The full-stream configuration exceeds it for both checked providers against handwritten Rust. The fresh cursor boundary exceeds it for generated Rust.

- **Offset policy calls.** The offset page returns 64 documents from 2,112 child polls. The exhausted offset returns none from 4,097 polls. The linked call-site and bitcode controls identify the opaque checked policy crossing in these hot loops. [Offset policy calls #264](https://github.com/vive-code-lang/vive/issues/264)
- **Full-stream limit adapter.** Each checked provider makes the same allocation calls as handwritten Rust but requests 524,296 more bytes, exactly eight for each of 65,537 next calls. The checked adapter carries a word-sized action across the child await. A bounded control can measure whether retaining only the skip decision changes the future size and elapsed time. [Full-stream limit adapter #265](https://github.com/vive-code-lang/vive/issues/265)
- **Fresh cursor boundary.** Each implementation returns the same 64 documents, performs 2,049 child polls, makes 8,304 allocations and performs five reallocations. Generated Rust requests 1,560 fewer bytes while taking longer. The initial seek, row-ID comparison and final lookahead remain to be measured individually. [Fresh cursor boundary #266](https://github.com/vive-code-lang/vive/issues/266)

[Original and fresh cells, static mapping, source differences and all paired intervals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/defradb/query-node-linker.json.gz) · [Reproduce the historical and shipping runs](../../studies/defradb/query_node_linker/README.md)
