# Selecting a byte from packed words

A checked forward map from 2-, 3-, or 4-byte words to `u8` can copy a selected byte directly. The ordinary private mapper must shift its first word by its captured second word, mask with 255, and return successfully. Both the map body and the mapper are matched against checked instructions. A changed instruction, a different mask or an effectful mapper keeps the ordinary lowering.

The generated code branches at the original loop header. It checks whole elements, source and destination extents, zero cursors, a byte-aligned selector within the element, and disjoint live byte ranges. It copies all but the last element. The original instructions then run the last element and everything that follows it. Short inputs, overlapping ranges and shifts such as 7, 64 and 65 keep the original behavior. The last two still use the language’s modulo-64 shift semantics. The public host ABI retains its own overlap check.

Clang and GCC size builds (`-Os` and `-Oz`) use the original scalar loop. Speed builds can emit the faster counted prefix. Both choices resume the original checked control flow.

The registered FFmpeg study includes the shipping scalar control, complete output comparisons, paired timings, object sizes and the raw observations. [Results](RESULTS.md)

The full Core library builds and audits `Vive.Values.PackedLane.Semantics`. For an actual selected plan and any 64-bit selector passing the generated alignment and width tests, its three mapper instructions restore the caller with exactly the chosen byte zero-extended to a word. The proof covers both byte orders and all admitted widths. Under the source slot and extent premises, each selected store has the stated memory effect. The arbitrary-length prefix produces the same complete memory as sampling from the entry backing, including when the views are disjoint portions of one allocation. A full refinement from every instruction matched by the selector to that memory fold, and from the emitted C to machine execution, remains open. [Proofs](../../Vive/Values/PackedLane/Semantics.lean)

`selection.vive` includes the six layouts, effectful and near-miss mappers, and callers that close a resource on either return. `ValidatePlan.lean` changes the actual checked instructions one at a time. `Reference.lean` compares the Core interpreter with an independent per-element model, including allocation refusal and application-level partial writes. It also exercises `packed-row.vive`, the packed map used in the FFmpeg port study.

`packed-row.vive` comes from `experiments/alternate-map.vive` in `ports/ffmpeg/avfilter/extractplanes/packed-row-timings.tar.gz` at commit `62db59ed3580c287aa6b888eeed8c669d8544b51`. Its relative import points to this checkout's standard library. The fixture retains its LGPL-2.1-or-later license. [LGPL 2.1](../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)

From the `core` directory, run these commands with Lean 4.19.

```sh
lake build Vive.Values.PackedLane.Semantics Vive.Values.Reference.Host
lake env lean --run bench/packed-lanes/ValidatePlan.lean bench/packed-lanes/selection.vive
lake env lean --run bench/packed-lanes/Reference.lean bench/packed-lanes/selection.vive bench/packed-lanes/packed-row.vive
```
