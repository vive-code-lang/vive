# Selecting a byte from packed words

A checked map can load one physical byte from each packed input element when its concrete scalar mapper returns the low byte of the sample shifted by an invariant word. The ordered loop planner follows the checked success path and the byte positions carried by copies, masks and shifts. It checks the element extents and the selector before entering the fast path. The original mapper handles other selectors, including modulo-64 shifts. Each admitted store remains in input order. [Element analysis](../../Vive/Core/Optimize/Loops/Elements.lean) · [C lowering](../../Vive/Core/Native/LoopOrdered.lean)

The registered FFmpeg study includes the shipping scalar control, complete output comparisons, paired timings, object sizes and the raw observations. [Results](RESULTS.md)

The Core reference-machine proofs cover returning scalar paths with jumps and word assignments. The aligned selector picks a physical byte at every supported width and byte order. Preserving iteration order gives the same memory at every prefix, including overlapping views. Disjoint ranges also permit sampling the entire prefix from entry memory. C rendering and the host compiler remain trusted. [Reference proofs](../../Vive/Core/Optimize/Loops/ElementSemantics.lean)

`selection.vive` includes the six layouts, effectful and near-miss mappers, and callers that close a resource on either return. `ValidatePlan.lean` changes the actual checked instructions one at a time. `Reference.lean` compares the Core interpreter with an independent per-element model, including allocation refusal and application-level partial writes. It also exercises `packed-row.vive`, the packed map used in the FFmpeg port study.

`packed-row.vive` comes from `experiments/alternate-map.vive` in `ports/ffmpeg/avfilter/extractplanes/packed-row-timings.tar.gz` at commit `62db59ed3580c287aa6b888eeed8c669d8544b51`. Its relative import points to this checkout's standard library. The fixture retains its LGPL-2.1-or-later license. [LGPL 2.1](../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)

From the `core` directory, run these commands with Lean 4.19.

```sh
lake build Vive.Core.Optimize.Loops.ElementSemantics Vive.Core.Reference.Host
lake env lean --run bench/packed-lanes/ValidatePlan.lean bench/packed-lanes/selection.vive
lake env lean --run bench/packed-lanes/Reference.lean bench/packed-lanes/selection.vive bench/packed-lanes/packed-row.vive
```
