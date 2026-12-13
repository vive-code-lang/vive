# Selecting a byte from packed words

Consider a map that reads a two-byte element, shifts it right by eight bits and writes its low byte. For input bytes `[0x12, 0x34]`, a big-endian read returns `0x1234`, so the output is `0x12`. A little-endian read returns `0x3412`, so the output is `0x34`. The compiler can select the required physical byte directly when the layout, shift and input extent justify it. [Element analysis](../../Vive/Core/Optimize/Loops/Elements.lean) · [C lowering](../../Vive/Core/Native/LoopOrdered.lean)

The planner follows the checked loop edges and matches the declared load and store, their cursor increments, the mapper arguments and the refusal exits. It follows copies, masks and shifts inside the mapper. It guards the selector and extents before entering the fast path. Other selectors use the original mapper, including its modulo-64 shift semantics. The fast path keeps stores in source order, so writes to overlapping views affect subsequent reads as they do in the original loop.

The [C reader](../../Vive/C/Views/Mapping/Rows.lean) checks each
whole-element load, cursor advance, helper call and store in the
scalar loop. The [lane proof](../../../proofs/lean/ViveProofs/Renderer/Views/Mapping/Lane.lean)
relates the selected physical byte to the shifted word. Run
`./vive coverage core/bench/packed-lanes/selection.vive lane2be`
from the repository root to see both C profiles. For the whole row, run
`./vive coverage core/bench/packed-lanes/packed-row.vive extract_packed`.
The generic loop advances by the input pitch and writes consecutive
output cells. The proof covers the partial writes that remain on refusal.

The Core reference-machine proofs cover returning scalar paths with jumps and word assignments. The aligned selector picks a physical byte at every supported width and byte order. Preserving iteration order gives the same memory at every prefix, including overlapping views. Disjoint ranges also permit sampling the entire prefix from entry memory. C rendering and the host compiler remain trusted. [Reference proofs](../../Vive/Core/Optimize/Loops/ElementSemantics.lean)

`selection.vive` includes the six layouts, effectful and near-miss mappers, and callers that close a resource on either return. `ValidatePlan.lean` changes the actual checked instructions one at a time. `Reference.lean` compares the Core interpreter with an independent per-element model, including allocation refusal and application-level partial writes. It also exercises `packed-row.vive`, the packed map used in the FFmpeg port study.

`packed-row.vive` comes from `experiments/alternate-map.vive` in `ports/ffmpeg/avfilter/extractplanes/packed-row-timings.tar.gz` at commit `62db59ed3580c287aa6b888eeed8c669d8544b51`. It imports the checked copy from `std.byte_copy`. The fixture retains its LGPL-2.1-or-later license. [LGPL 2.1](../../../docs/third-party/ffmpeg-8.1.1/COPYING.LGPLv2.1)

## Check selection and execution

Run from `core/` using the [pinned Lean toolchain](../../lean-toolchain).

```sh
lake build Vive.Core.Optimize.Loops.ElementSemantics Vive.Core.Reference.Host
lake env lean --run bench/packed-lanes/ValidatePlan.lean bench/packed-lanes/selection.vive
VIVE_LIBRARY_ROOT=.. lake env lean --run bench/packed-lanes/Reference.lean bench/packed-lanes/selection.vive bench/packed-lanes/packed-row.vive
```

The first runner reports how many changes to the checked graph or mapper prevented selection. The second reports map/caller histories and packed-row histories checked against the independent model. For results from the registered FFmpeg filter, including complete output comparisons, paired timings and object sizes, see the [application study](RESULTS.md).
