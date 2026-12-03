# Borrowing AAC bands and GraphQL fields from Surface

The AAC search borrows FFmpeg’s window groups, widths, offsets and noise flags for a quantization pass. The binding names the C members and the callbacks that preserve them. The compiler generates the member reads, checks their types against the FFmpeg headers and emits the search into the caller. Scalefactors and zero flags are mutable views into the current channel. The quantizer uses the original FFmpeg cost function and cache. [Search](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/ffmpeg/aac/encoder/twoloop/search.vive) · [Layout and callback effects](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/ffmpeg/aac/encoder/twoloop/bands.host) · [Registered build](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/ffmpeg/upstream/packages/aac_encoder_twoloop.py)

DefraDB decodes the request once. Its point planner lends the resulting field array and name slices to a Surface helper in another module. A reverse pass indexes each run of identical (response, source) pairs. Within one response group, the fields with a later conflict form a prefix. The conflict iterator traverses those prefixes in request order, with O(n + k) name comparisons for n fields and k reports. The row writer follows the same links after successful validation. On both 64-bit targets the plan shrank from 120 to 104 bytes, each field from 56 to 48 bytes, and the validator shed its separate array of wire offsets costing eight bytes per field. [Run index](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/defradb/natural_graphql_point/plan_fields.vive) · [Iterator](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/defradb/natural_graphql_point/plan.vive) · [Caller](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/defradb/natural_rest_server/point_plan.c)

Both consumers generate their C declarations from the checked signatures. The provider recipes use the compiler’s dependency list to regenerate the affected translation units after an edit. The AAC client went from 22 foreign declarations to 12, and from 26 handwritten prototypes to zero. DefraDB retired the eight prototypes for its request, field and diagnostic workers. Across the changed production files, including the member maps and build recipes, AAC went from 1,173 to 1,108 lines and the point planner from 1,353 to 1,298. [Point provider recipe](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/defradb/natural_rest_server/point_provider.py)

## Run the public checks

Build the Core tools with the pinned Lean toolchain. The point test creates a fixed Book collection in memory. The AAC test needs configured FFmpeg 8.1.1 builds that contain the original and checked two-loop encoders.

```sh
./dev consumer defradb plan --build /tmp/book-plan
./dev consumer ffmpeg aac-encoder-twoloop --stock "$stock" --build "$candidate"
```

On each host, the registered AAC encoder matched stock on 386 quantizer decisions, including 54 short windows, and 26 encodes containing 446 access units. All 53 configured AAC FATE cases passed. A fresh set of 36 short inputs exercised six sample rates, PNS enabled and disabled, mono and stereo, two bitrates and a quality setting. Each ADTS stream matched its host’s stock encoder byte for byte. The direct band probe also checked 256 layouts, 6,526 active band reads and 25,608 in-place scale updates. ASan and UBSan covered overlapping inputs, six early refusals and a short view that failed after 127 completed writes. In the last case the output scalars and final array element kept their incoming values.

On each host, the point probe checked 1,375 query and wire cases, including partial inputs and ordered errors, plus 122 rendered rows and two serialized plans. The wide case covered all 65,536 ordinals and emitted 458,753 bytes for 32,768 response names. The probe checked offsets of borrowed names in the original wire. A second seed passed ASan and UBSan. The Linux service passed 288 HTTP cases across fixed and directory-backed collections, as well as the batch, example and reopen checks. The M5 tests used the public parser, plan, validator and row code in process. [Public cases and replay](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/defradb/natural_rest_server/README.md#check-a-graphql-point-plan-while-editing)

## Measurements

The machines were an Apple M5 Max with Apple Clang 21.0.0 and a physical Intel Xeon Platinum 8573C with Clang 18.1.3. The previous client sources came from `88cc1c5e6` and match those at `979bca524`. The candidate compiler came from `2d1ba828d` and the client sources from `3e204aa16`. The FFmpeg builds share their stock configuration within each host and use the two-loop provider patch. Timings cover this provider and the stated requests. Other development builds were active on both hosts. The raw results retain samples and within-host paired intervals.

### AAC search and encoding

| CPU | Operation | Stock FFmpeg | Previous archive | Previous in caller | Typed in caller |
| --- | --- | --- | --- | --- | --- |
| M5 | Search (µs) | 23.68 | 38.22 | 26.85 | 24.39 |
| M5 | Search, short windows (µs) | 38.68 | 59.75 | 40.55 | 31.17 |
| M5 | music-128k (ms) | 165 | 220 | 178 | 173 |
| M5 | chirps-32k (ms) | 497 | 782 | 551 | 522 |
| M5 | chirps-q2 (ms) | 620 | 947 | 652 | 634 |
| Xeon | Search (µs) | 53.81 | 87.61 | 62.59 | 58.77 |
| Xeon | Search, short windows (µs) | 99.33 | 153.5 | 109.73 | 91.41 |
| Xeon | music-128k (ms) | 343 | 472 | 383 | 383 |
| Xeon | chirps-32k (ms) | 979 | 1747 | 1239 | 1132 |
| Xeon | chirps-q2 (ms) | 1511 | 2258 | 1658 | 1661 |

The search clock measures thread CPU time around the registered quantizer callback, in microseconds per decision. Each process warms up, then runs six passes over 50 frames. The three CLI clocks measure whole-process CPU time in milliseconds for a complete stream, checking the ADTS bytes each time. The previous recipe defaulted to a separate archive. Its optional in-caller build controls for the effect of placing the search in the same translation unit. The new search improved over the previous in-caller code by 9.5% on M5 and 6.8% on Xeon in the callback test. On Xeon, the complete low-rate burst encode improved by about 9% against the previous in-caller build. Music and the quality-mode burst encode were within 1% of their previous in-caller medians. Stock still used less CPU time for each complete stream.

The first typed implementation took about 5% longer than the previous in-caller search on Xeon. Hoisting the band descriptors made little difference. Callgrind counted 347.1 million instructions across 386 decisions, up from 320.1 million in the previous in-caller build. Reviewing the rate loop showed that it sometimes recomputed the cost twice after a scale adjustment and continued trying smaller steps after every scale had reached its limit. The loop now stops at that fixed point, and the pressure pass asks for another cost only when it removes a band. Refinement carries tentative scale, ceiling, distortion and energy in local values, publishing the final state once per band. The count fell to 293.6 million. [Rate loop](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/ffmpeg/aac/encoder/twoloop/budget.vive) · [Refinement](https://github.com/vive-code-lang/vive/blob/3e204aa16be8e0e96ee6268a497e12b4ad0ec9e9/ports/ffmpeg/aac/encoder/twoloop/quality.vive)

### GraphQL request and row operations

| Operation (µs) | M5 before | M5 typed | Xeon before | Xeon typed |
| --- | --- | --- | --- | --- |
| Validate 2 fields | 0.225 | 0.234 | 0.2 | 0.201 |
| Validate 64 distinct aliases | 2.88 | 2.574 | 4.067 | 3.776 |
| Validate 64 copies of one alias | 9.199 | 2.64 | 16.901 | 3.675 |
| Parse, open and validate 64 copies | 18.393 | 11.6 | 32.529 | 17.85 |
| Write one row with 64 copies | 0.228 | 0.126 | 0.25 | 0.119 |
| Report conflicts for five fields | 1.348 | 1.371 | 1.869 | 1.811 |

Each cell is the median thread CPU time per operation over 18 randomized pairs. Both implementations ran in the same process and returned the same results. The initial borrowed version compared adjacent response names again when looking for conflicts, costing about 2% on distinct names. Recording whether a field has a later conflict while constructing the run index removed that extra comparison. The larger gain on repeated names comes from skipping consecutive equal selections in validation and rendering. The parser still reads every selection, which explains the smaller gain for the complete request.

### Compiler and edit latency

| Elapsed time (ms) | M5 before | M5 typed | Xeon before | Xeon typed |
| --- | --- | --- | --- | --- |
| AAC, export fresh provider | 175 | 172 | 334 | 352 |
| AAC, unchanged build through encode | 1916 | 284 | 3023 | 360 |
| AAC, export after edit | 180 | 129 | 338 | 270 |
| AAC, edit through encode | 2021 | 1701 | 2972 | 2566 |
| AAC, first error | 38 | 40 | 67 | 70 |
| Plan, export field decoder | 31 | 30 | 50 | 48 |
| Plan, fresh build through query | 1332 | 761 | 2474 | 879 |
| Plan, unchanged build through query | 1357 | 177 | 2565 | 78 |
| Plan, edit through query | 1338 | 511 | 2560 | 401 |
| Plan, first error | 28 | 27 | 45 | 43 |

The export clocks include process startup. The first-error cases swap actual arguments in the AAC threshold call and the GraphQL name reader. The compiler exits 1 with the source location and conflicting types. Each test driver checks that refusal. The cold and warm build clocks use a built compiler. The AAC edit alternates the iteration bound between 29 and 30, rebuilds the provider and FFmpeg caller, then checks a 16,384-frame encode against the correct bytes for that bound. The GraphQL edit changes the minimum name length and verifies that a one-letter alias changes from accepted to refused. Its previous build reruns the planner exports and C compilation from the server recipe. Its current build exports independent units and compiles their objects in parallel, reusing unchanged outputs after an edit. The parallel recipe produced the same M5 probe and Linux server bytes as the serial recipe. Both edit tests exercise the executable produced by that edit.

## DefraDB’s Rust planner

The Rust index-ordering worker shrank from 56 to 23 lines using the same Surface projections. Its measurements used the ordering source at `91783728f` and an earlier compiler snapshot with the host and call changes. The clean compiler at `2d1ba828d` produced the same optimized M5 worker object. The benchmark exercised the public Rust query crate at `76e33a06a85d4e5108a59f2aac92070df70e51de`, with Rust 1.99.1, Clang 22.1.8, release mode and LTO disabled. Each version passed 653 query tests and two database integration tests on each host. Across 251,199 ordering decisions both returned the same answers and allocated zero bytes. The generated Rust binding matched byte for byte. All four linked Xeon probes were byte-identical. On M5 the ordering worker contained 152 instructions in both builds. [Surface implementation](https://github.com/vive-code-lang/vive/blob/91783728f213e6aff021df901840348fbc872bf5/ports/defradb/index_order_prefix/ordering.vive)

The Surface/Core runtime ratios for public ordering were 0.970 on M5 and 0.996 on Xeon. For complete cold and warm planning they were 1.005 and 1.002. The 95% intervals included 1 in each case. A candidate that encoded direction as a bit mask cost 22% in the Xeon ordering worker even though the complete planner showed little difference. The shipped worker compares each field’s direction to the first one.

## Restore the measurements

```sh
python3 scripts/artifacts.py restore typed-clients-20261117 --from release
cd benchmarks/results/2026-11-17-typed-clients/raw
python3 report.py
scratch=$(mktemp -d)
tar -xf methods.tar -C "$scratch"
```

The host JSON files retain the clock samples, correctness summaries and failed-diagnostic text. The methods archive includes the probe sources and reproduction commands. The Rust archives contain the query-crate measurements. [Private release asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/typed-clients-20261117.tar.gz)
