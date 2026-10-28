# Selecting a byte from packed words

A checked forward map from 2-, 3-, or 4-byte words to `u8` can copy a selected byte directly. The ordinary private mapper must shift its first word by its captured second word, mask with 255, and return successfully. Both the map body and the mapper are matched against checked instructions. A changed instruction, a different mask or an effectful mapper keeps the ordinary lowering.

The generated code branches at the original loop header. It checks whole elements, source and destination extents, zero cursors, a byte-aligned selector within the element, and disjoint live byte ranges. It copies all but the last element. The original instructions then run the last element and everything that follows it. Short inputs, overlapping ranges and shifts such as 7, 64 and 65 keep the original behavior. The last two still use the language’s modulo-64 shift semantics. The public host ABI retains its own overlap check.

`Semantics.lean` connects the three actual mapper steps to caller restoration and proves extraction for both byte orders and all admitted widths. It also proves the bounds of the skipped prefix and the complete interpreter memory update of a selected store. The proof assumes the matched source slots and a valid store extent. `Semantics.lean` additionally proves that an arbitrary sequence of projected writes produces the same complete memory as sampling the selected bytes from the original backing. It covers adjacent and disjoint views into one allocation. The refinement from every instruction matched by the selector to that modeled memory fold, and from its C spelling to machine execution, remains open.

`selection.vive` includes the six layouts, effectful and near-miss mappers, and callers that close a resource on either return. `ValidatePlan.lean` changes the actual checked instructions one at a time. `Reference.lean` compares the Core interpreter with an independent per-element model, including allocation refusal and application-level partial writes. It takes `selection.vive` and the FFmpeg team’s original `ports/ffmpeg/avfilter/extractplanes/rows.vive` study source. The latter belongs to the FFmpeg port and uses its normal relative Core standard-library import.

From the `core` directory, run these commands with Lean 4.19.

```sh
lake build nativeC
lake env lean bench/packed-lanes/Semantics.lean
lake env lean --run bench/packed-lanes/ValidatePlan.lean bench/packed-lanes/selection.vive
lake env lean --run bench/packed-lanes/Reference.lean bench/packed-lanes/selection.vive "$ROW_SOURCE"
```
