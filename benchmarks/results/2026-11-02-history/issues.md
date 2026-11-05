# Performance issue handoff

The two-host screen found 2,129 slower host/input/baseline comparisons. The table records both seed medians, the diagnosis and the corresponding GitHub work. Controlled experiments account for 4 observations without an open implementation item. [Case-to-issue table](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/measurements/issue-coverage.tsv.gz)

The host columns count native comparisons associated with each work item. A comparison can contribute to more than one issue. Issues with zero native comparisons cover separate measurements such as compiler CPU, allocation or registered application cost.

## Core and standard library

| Work item | M5 | Xeon | GitHub |
|---|---:|---:|---|
| Lower stored choices between linear resources to an inline tagged value | 5 | 6 | [#16](https://github.com/vive-code-lang/vive/issues/16) |
| Lower checked quotient comparisons with dead quotient and remainder results | 0 | 1 | [#26](https://github.com/vive-code-lang/vive/issues/26) |
| Use a bounded tail scan for sparse HashMap iteration | 1 | 2 | [#61](https://github.com/vive-code-lang/vive/issues/61) |
| Preserve owned-buffer bounds across a proved-safe store | 1 | 3 | [#81](https://github.com/vive-code-lang/vive/issues/81) |
| Recover Xeon compaction throughput in the guarded loop | 0 | 3 | [#82](https://github.com/vive-code-lang/vive/issues/82) |
| Recover checked bulk maps and disjoint copies after constant folding | 43 | 69 | [#87](https://github.com/vive-code-lang/vive/issues/87) |
| Reduce the reachable checked lowering cost per exported procedure | 0 | 0 | [#88](https://github.com/vive-code-lang/vive/issues/88) |
| Reduce checked compiler CPU and peak memory on bounded modules | 0 | 0 | [#89](https://github.com/vive-code-lang/vive/issues/89) |
| Reduce stack and direction-dispatch work in mutable ordered iteration | 0 | 0 | [#92](https://github.com/vive-code-lang/vive/issues/92) |
| Specialize slice splitting when the predicate is known | 12 | 16 | [#93](https://github.com/vive-code-lang/vive/issues/93) |
| Carry the selected value through checked slice minimum selection | 4 | 4 | [#94](https://github.com/vive-code-lang/vive/issues/94) |
| Vectorize full-width slice membership scans | 2 | 2 | [#95](https://github.com/vive-code-lang/vive/issues/95) |
| Use a short-distance move for checked slice rotation | 3 | 3 | [#96](https://github.com/vive-code-lang/vive/issues/96) |
| Reduce index and fallible-call overhead in stable owning slice sort | 2 | 2 | [#97](https://github.com/vive-code-lang/vive/issues/97) |
| Reduce reserved backing storage in the owning hash map | 0 | 0 | [#99](https://github.com/vive-code-lang/vive/issues/99) |
| Reduce owning ASCII to UTF-8 construction overhead | 25 | 30 | [#100](https://github.com/vive-code-lang/vive/issues/100) |
| Reduce the cost of indexed shifts in a wrapped deque | 16 | 30 | [#101](https://github.com/vive-code-lang/vive/issues/101) |
| Separate generated and repeated-word costs in wrapped deque growth | 7 | 12 | [#102](https://github.com/vive-code-lang/vive/issues/102) |
| Separate unread word cleanup from survivor moves in deque drain | 12 | 17 | [#103](https://github.com/vive-code-lang/vive/issues/103) |
| Isolate row construction and reverse traversal around vector flattening | 4 | 4 | [#104](https://github.com/vive-code-lang/vive/issues/104) |
| Profile the remaining queue and vector gaps against matched controls | 235 | 416 | [#105](https://github.com/vive-code-lang/vive/issues/105) |
| Lower checked read-only byte equality with an early mismatch path | 4 | 4 | [#106](https://github.com/vive-code-lang/vive/issues/106) |
| Reduce comparison overhead in checked record-span sorting | 7 | 11 | [#107](https://github.com/vive-code-lang/vive/issues/107) |
| Lower fitted 24-bit permutations and XOR maps on checked spans | 4 | 4 | [#108](https://github.com/vive-code-lang/vive/issues/108) |
| Lower nearest-even unsigned word conversion for Matroska metadata | 5 | 12 | [#109](https://github.com/vive-code-lang/vive/issues/109) |
| Attribute remaining Core and DefraDB baseline gaps by operation | 19 | 31 | [#110](https://github.com/vive-code-lang/vive/issues/110) |
| Lower exact signed S16-to-F32 normalization as a packed row | 2 | 2 | [#111](https://github.com/vive-code-lang/vive/issues/111) |
| Admit captured full-width PCM maps without an output-width guard | 2 | 2 | [#113](https://github.com/vive-code-lang/vive/issues/113) |
| Keep sparse owning-set filtering fast when Clang inlines capacity rebuilding | 5 | 10 | [#124](https://github.com/vive-code-lang/vive/issues/124) |
| Reduce the measured clear interval for reserved word maps and sets | 4 | 6 | [#125](https://github.com/vive-code-lang/vive/issues/125) |
| Reduce the time to construct and release an empty reserved hash set | 12 | 18 | [#126](https://github.com/vive-code-lang/vive/issues/126) |
| Profile remaining hash-table and AVUtil native-baseline gaps by operation | 42 | 77 | [#127](https://github.com/vive-code-lang/vive/issues/127) |
| Compare checked packed pixel rows with fixed-layout C++ and Rust loops | 5 | 9 | [#128](https://github.com/vive-code-lang/vive/issues/128) |
| Profile checked multi-bit header and signed field reads | 4 | 6 | [#129](https://github.com/vive-code-lang/vive/issues/129) |
| Speed up late and absent byte searches on Xeon | 3 | 2 | [#130](https://github.com/vive-code-lang/vive/issues/130) |
| Profile checked byte-window operations and frame scans | 11 | 7 | [#131](https://github.com/vive-code-lang/vive/issues/131) |
| Profile bounded division and periodic numeric projections | 3 | 2 | [#132](https://github.com/vive-code-lang/vive/issues/132) |
| Profile packed key encoding and lookup costs | 9 | 10 | [#133](https://github.com/vive-code-lang/vive/issues/133) |
| Profile borrowed UTF-8 validation and cursor traversal | 27 | 17 | [#134](https://github.com/vive-code-lang/vive/issues/134) |
| Profile checked UTF-8 search and delimiter traversal | 42 | 35 | [#135](https://github.com/vive-code-lang/vive/issues/135) |
| Quantify linked-layout sensitivity in native text comparisons | 0 | 12 | [#136](https://github.com/vive-code-lang/vive/issues/136) |
| Separate typed-octet append from owner preparation and publication | 2 | 5 | [#137](https://github.com/vive-code-lang/vive/issues/137) |
| Profile typed-key collection initialization and duplicate histories | 3 | 6 | [#138](https://github.com/vive-code-lang/vive/issues/138) |
| Profile checked UTF-16 conversion and borrowed encoding | 12 | 12 | [#139](https://github.com/vive-code-lang/vive/issues/139) |
| Improve interior rank selection without weakening its worst-case fallback | 4 | 6 | [#140](https://github.com/vive-code-lang/vive/issues/140) |
| Use bulk word copying for proved word-clone joins | 2 | 3 | [#141](https://github.com/vive-code-lang/vive/issues/141) |
| Profile contiguous prefix and adjacent-order scans on word and owner slices | 10 | 11 | [#142](https://github.com/vive-code-lang/vive/issues/142) |
| Profile tied-record extrema and sorted-prefix queries | 0 | 5 | [#143](https://github.com/vive-code-lang/vive/issues/143) |
| Reduce checked slice cursor overhead across traversal directions | 24 | 42 | [#144](https://github.com/vive-code-lang/vive/issues/144) |
| Isolate checked slice mutation and balanced rotation costs | 3 | 10 | [#145](https://github.com/vive-code-lang/vive/issues/145) |
| Separate slice clone, fill and owning lifecycle costs | 1 | 7 | [#146](https://github.com/vive-code-lang/vive/issues/146) |
| Profile remaining natural, comparator-bound and cached slice ordering costs | 11 | 18 | [#147](https://github.com/vive-code-lang/vive/issues/147) |
| Reduce M5 dense split sensitivity to linked code placement | 1 | 0 | [#148](https://github.com/vive-code-lang/vive/issues/148) |
| Reduce scratch allocation and direction costs for immutable ordered ranges | 4 | 7 | [#149](https://github.com/vive-code-lang/vive/issues/149) |
| Isolate ordered set merging, relation probes and forked traversal | 8 | 10 | [#150](https://github.com/vive-code-lang/vive/issues/150) |
| Profile ordered collection ownership, refill and consuming operations | 2 | 18 | [#151](https://github.com/vive-code-lang/vive/issues/151) |
| Isolate long packed composite keys in ordered bound sweeps | 2 | 4 | [#152](https://github.com/vive-code-lang/vive/issues/152) |
| Isolate projected tier/tie comparison from owning payload setup | 0 | 1 | [#153](https://github.com/vive-code-lang/vive/issues/153) |
| Diagnose arm64 overhead in the checked AV1 header export | 2 | 0 | [#154](https://github.com/vive-code-lang/vive/issues/154) |
| Profile checked 128-byte sum and linear feedback reductions on ARM64 | 3 | 0 | [#156](https://github.com/vive-code-lang/vive/issues/156) |
| Recover the cost of invoking an already prepared Core reference entry | 0 | 0 | [#158](https://github.com/vive-code-lang/vive/issues/158) |
| Reduce post-unification object text for ordinary collection entries | 0 | 0 | [#159](https://github.com/vive-code-lang/vive/issues/159) |
| Reduce BTreeSet backing bytes for an owned word-set lifecycle | 0 | 0 | [#160](https://github.com/vive-code-lang/vive/issues/160) |
| Attribute scoped K-means assignment cost at the parallel cutoff | 0 | 0 | [#165](https://github.com/vive-code-lang/vive/issues/165) |
| Reduce vector backing storage for fixed-length owned elements | 0 | 0 | [#169](https://github.com/vive-code-lang/vive/issues/169) |
| Reduce occupancy storage for a dense checked deque | 0 | 0 | [#170](https://github.com/vive-code-lang/vive/issues/170) |

## FFmpeg

| Work item | M5 | Xeon | GitHub |
|---|---:|---:|---|
| Use a checked single-bit reader in WavPack residual decoding | 5 | 6 | [#33](https://github.com/vive-code-lang/vive/issues/33) |
| Reduce the native WavPack hybrid decode gap to stock Clang | 2 | 4 | [#35](https://github.com/vive-code-lang/vive/issues/35) |
| Fuse PNG Up reconstruction into a vectorizable checked byte loop | 5 | 2 | [#83](https://github.com/vive-code-lang/vive/issues/83) |
| Use four independent SIMD lanes for checked RGBA8 Paeth prediction | 5 | 2 | [#84](https://github.com/vive-code-lang/vive/issues/84) |
| Vectorize checked DAUD conversions with an element-counted loop | 9 | 10 | [#90](https://github.com/vive-code-lang/vive/issues/90) |
| Reduce horizontal reduction and seed overhead in the checked FFmpeg float FIR | 1 | 2 | [#91](https://github.com/vive-code-lang/vive/issues/91) |
| Use a bounded native byte search for CAF keys and start codes | 4 | 7 | [#98](https://github.com/vive-code-lang/vive/issues/98) |
| Lower the checked signed Q8 volume row with matching word accesses | 4 | 4 | [#112](https://github.com/vive-code-lang/vive/issues/112) |
| Profile the remaining FFmpeg audio codec and DSP stages | 20 | 35 | [#114](https://github.com/vive-code-lang/vive/issues/114) |
| Publish fixed Matroska lace sizes from one checked division | 5 | 7 | [#115](https://github.com/vive-code-lang/vive/issues/115) |
| Vectorize the checked 32-bit JPEG-LS context reset | 2 | 2 | [#116](https://github.com/vive-code-lang/vive/issues/116) |
| Separate QOI color-index allocation and repeated-pixel costs | 7 | 7 | [#117](https://github.com/vive-code-lang/vive/issues/117) |
| Use bounded left, middle and right spans for VP8 edge tiles | 5 | 6 | [#118](https://github.com/vive-code-lang/vive/issues/118) |
| Profile scalar and packed H.264 and VP8 motion rows | 16 | 17 | [#119](https://github.com/vive-code-lang/vive/issues/119) |
| Measure equal-plan gray swscale filters on the original shrink bands | 4 | 4 | [#120](https://github.com/vive-code-lang/vive/issues/120) |
| Profile bounded FFmpeg packet scans, copies and header policies | 17 | 41 | [#121](https://github.com/vive-code-lang/vive/issues/121) |
| Profile remaining FFmpeg row, prediction and entropy controls | 49 | 64 | [#122](https://github.com/vive-code-lang/vive/issues/122) |
| Profile nearest, packed and planar swscale maps at equal geometry | 3 | 5 | [#123](https://github.com/vive-code-lang/vive/issues/123) |
| Reduce scalar cleanup in checked planar hflip on Apple arm64 | 2 | 0 | [#157](https://github.com/vive-code-lang/vive/issues/157) |
| Attribute the registered H.264 CABAC decoder gap on 720p High | 0 | 0 | [#161](https://github.com/vive-code-lang/vive/issues/161) |
| Reduce the full checked VP8 decoder gap on the registered AVCodec path | 0 | 0 | [#162](https://github.com/vive-code-lang/vive/issues/162) |
| Attribute the registered Ogg Vorbis packet-drain CPU cost | 0 | 0 | [#163](https://github.com/vive-code-lang/vive/issues/163) |
| Attribute the registered Matroska packet FIFO delivery overhead | 0 | 0 | [#164](https://github.com/vive-code-lang/vive/issues/164) |
| Reduce checked AVC Annex-B filter CPU on prefix and first-IDR packets | 0 | 0 | [#166](https://github.com/vive-code-lang/vive/issues/166) |
| Reduce registered FLAC encoding time outside LPC analysis | 0 | 0 | [#167](https://github.com/vive-code-lang/vive/issues/167) |
| Reduce the cost of public FFmpeg rational reduction, addition and subtraction | 0 | 0 | [#168](https://github.com/vive-code-lang/vive/issues/168) |
| Reduce the registered WavPack DSD decode gap on the original FATE stream | 0 | 0 | [#171](https://github.com/vive-code-lang/vive/issues/171) |
| Reduce the checked MP3 tag CRC cost at its registered callback | 0 | 0 | [#172](https://github.com/vive-code-lang/vive/issues/172) |

## DefraDB

| Work item | M5 | Xeon | GitHub |
|---|---:|---:|---|
| Reduce checked frame admission cost in DefraDB policy calls | 2 | 7 | [#85](https://github.com/vive-code-lang/vive/issues/85) |
| Accelerate full-length borrowed DocID comparisons on Xeon | 6 | 8 | [#86](https://github.com/vive-code-lang/vive/issues/86) |
| Reduce cloned-document window overhead at the measured 65-row width | 0 | 0 | [#155](https://github.com/vive-code-lang/vive/issues/155) |
