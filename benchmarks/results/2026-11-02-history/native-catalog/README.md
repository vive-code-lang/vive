# Native performance before and after Core unification

The frozen stock matrix contains 1,633 cases. Later source-backed cohorts contribute 465 more with both hosts complete. All 2,098 measured cases have independent four-arm qualification and two timed seeds on both Apple M5 Max and Intel Xeon Platinum 8573C. The current catalog has 2,098 IDs. Every catalog ID has both hosts and both seeds.

The four arms are pre-unification Core, post-unification Core, Clang++ and Rust. Each one-call qualification returned the same checksum on all four arms. For every measured case/host/seed, the audit also checked the actual positive elapsed time of every arm and the shared result witness in every randomized paired block. The timing columns report median nanoseconds per call. Each case/host appears once. [Case and host inventory](native-catalog-hosts.tsv.gz) · [Original cohort sources](cohort-sources.tsv)

Post-unification elapsed time is compared separately against pre-unification Core, Clang++ and Rust. A slower result requires a median ratio of at least 1.05 and a paired 95% lower bound above 1 in both seeds. Faster and mixed results use the original comparison routine. Unresolved includes small effects and inconsistent intervals. The stock route ledger retains its 2,129 original slower rows. The supplemental ledger contains only later measured cases. [Counts by source family, host and baseline](native-comparison-counts.tsv) · [All supplemental paired ratios and intervals](supplemental-paired.tsv.gz) · [Supplemental slower routes](supplemental-gap-routes.tsv.gz) · [Stock slower routes](../measurements/issue-coverage.tsv.gz)

| Host | Post compared with | Faster | Slower | Mixed | Unresolved |
|---|---|---:|---:|---:|---:|
| M5 Max | Pre-unification | 20 | 19 | 4 | 2055 |
| M5 Max | Clang++ | 827 | 474 | 6 | 791 |
| M5 Max | Rust | 490 | 674 | 2 | 932 |
| Xeon | Pre-unification | 28 | 70 | 6 | 1994 |
| Xeon | Clang++ | 922 | 784 | 2 | 390 |
| Xeon | Rust | 640 | 959 | 0 | 499 |

All 851 supplemental slower comparisons, covering 347 inputs, link to a live GitHub issue.

The object audit compares each retained relocatable file directly and separately compares its machine-code sections. The normalized column applies the original stock classifier to executable code, data, relocations, symbol offsets and reachable providers. On the M5, 26 of 33 kernels have identical machine code and 26 whole objects are byte-identical. On the Xeon, 26 of 33 kernels have identical code and 0 whole objects match. These cover 189 identical-code and 276 changed-code input shapes on M5, and 189 and 276 on Xeon. [Supplemental object extents](supplemental-objects.tsv.gz)

The 33 supplemental kernel cohorts include 1 previously measured kernel, `std_slice_mutable_split`, with six additional mutable adjacent-group inputs.

The original BMP palette receipt used a byte-oriented Rust control. The standing palette series uses the word-oriented Rust control in a complete four-arm run on each host. Both M5 and Xeon after/Rust directions changed from faster to slower. The padded-row case still uses the original four-arm receipt. [Original BMP series](../evidence/ffmpeg/bmp-native.json.gz) · [Word-oriented palette series](../evidence/ffmpeg/bmp-rust-word.json.gz)

The six mutable adjacent-group cases have 24 slower host/comparator rows. Each routes to the measured checked-range interventions in [issue #144](https://github.com/vive-code-lang/vive/issues/144#issuecomment-6577814460).

The 2,092-case standing inventory is preserved separately. Its 4,184 case/host observations and 2,754 supplemental comparisons are unchanged in this extension. The six added B-tree map/set retain shapes produced five slower comparisons on keep-only traversals. Both checked issuers have identical executable sections for this kernel on both hosts. [Previous comparison counts](prior-2092-comparison-counts.tsv) · [Original keep, remove and half-retain controls](../evidence/stdlib/stable-retain/native-code.json.gz) · [Ordered retain issue #151](https://github.com/vive-code-lang/vive/issues/151)

The full comparison ledger has 12,588 unique case/host/baseline rows and links each seed to its published raw cohort. Each of its 2,980 slower rows also includes the stock or supplemental route disposition and evidence. The standing catalog is pinned to `2647dff3de18a3bd98064aba0bfdeceda92bc9d8`. [All paired comparisons and routes](native-paired.tsv.gz)

## Native inputs by module

The table counts pre/post slowdowns that met the two-seed threshold on the named host. The complete ledger contains 299,264 timed arm observations and 12,588 paired comparisons across the three baselines. Its slower rows carry the issue or the controlled finding for that comparison. [Full paired results](native-paired.tsv.gz)

| Module | Kernels | Inputs | M5 Max slowdowns | Xeon slowdowns |
|---|---:|---:|---:|---:|
| `core/optimizer` | 31 | 117 | 2 | 2 |
| `core/runtime` | 8 | 26 | 0 | 0 |
| `ports/defradb` | 14 | 26 | 0 | 0 |
| `ports/ffmpeg/audio` | 27 | 87 | 2 | 5 |
| `ports/ffmpeg/avutil` | 8 | 32 | 0 | 8 |
| `ports/ffmpeg/filters` | 2 | 8 | 0 | 0 |
| `ports/ffmpeg/formats` | 53 | 90 | 2 | 3 |
| `ports/ffmpeg/swscale` | 3 | 10 | 0 | 0 |
| `ports/ffmpeg/video` | 55 | 158 | 5 | 13 |
| `stdlib/hash` | 43 | 288 | 2 | 7 |
| `stdlib/ordered` | 15 | 36 | 0 | 0 |
| `stdlib/primitives` | 50 | 189 | 5 | 18 |
| `stdlib/queues` | 68 | 416 | 0 | 0 |
| `stdlib/slices` | 48 | 178 | 1 | 0 |
| `stdlib/text` | 6 | 309 | 0 | 14 |
| `stdlib/vectors` | 45 | 127 | 0 | 0 |
| `surface` | 1 | 1 | 0 | 0 |
| **Total** | **477** | **2,098** | **19** | **70** |
