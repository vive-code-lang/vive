# Native performance before and after Core unification

The frozen stock matrix contains 1,633 cases. Later source-backed cohorts contribute 480 more with both hosts complete. All 2,113 measured cases have independent four-arm qualification and two timed seeds on both Apple M5 Max and Intel Xeon Platinum 8573C. The current catalog has 2,113 IDs. Every catalog ID has both hosts and both seeds.

The four arms are pre-unification Core, post-unification Core, Clang++ and Rust. Each one-call qualification returned the same checksum on all four arms. For every measured case/host/seed, the audit also checked the actual positive elapsed time of every arm and the shared result witness in every randomized paired block. The timing columns report median nanoseconds per call. Each case/host appears once. [Case and host inventory](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/native-catalog-hosts.tsv.gz) · [Original cohort sources](cohort-sources.tsv)

Post-unification elapsed time is compared separately against pre-unification Core, Clang++ and Rust. A slower result requires a median ratio of at least 1.05 and a paired 95% lower bound above 1 in both seeds. Faster and mixed results use the original comparison routine. Unresolved includes small effects and inconsistent intervals. The stock route ledger retains its 2,129 original slower rows. The supplemental ledger contains only later measured cases. [Counts by source family, host and baseline](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/native-comparison-counts.tsv) · [All supplemental paired ratios and intervals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/supplemental-paired.tsv.gz) · [Supplemental slower routes](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/supplemental-gap-routes.tsv.gz) · [Stock slower routes](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/measurements/issue-coverage.tsv.gz)

| Host | Post compared with | Faster | Slower | Mixed | Unresolved |
|---|---|---:|---:|---:|---:|
| M5 Max | Pre-unification | 21 | 19 | 5 | 2068 |
| M5 Max | Clang++ | 832 | 484 | 6 | 791 |
| M5 Max | Rust | 490 | 689 | 2 | 932 |
| Xeon | Pre-unification | 28 | 70 | 6 | 2009 |
| Xeon | Clang++ | 927 | 796 | 2 | 388 |
| Xeon | Rust | 643 | 971 | 0 | 499 |

Of the 2,113 input histories, 16 were slower after unification on both hosts and nine were faster on both. Five were faster on the M5 and slower on the Xeon. For 1,995 inputs neither host resolved a direction at the two-seed threshold. The table lists both seed ratios on each host for the 25 consistent changes, together with the issue references for each slower case. [Pre/post changes measured on both hosts](consistent-pre-post.tsv)

All 898 supplemental slower comparisons, covering 362 inputs, link to a live GitHub issue.

The object audit compares each retained relocatable file directly and separately compares its machine-code sections. The normalized column applies the original stock classifier to executable code, data, relocations, symbol offsets and reachable providers. On the M5, 26 of 34 kernels have identical machine code and 26 whole objects are byte-identical. On the Xeon, 26 of 34 kernels have identical code and 0 whole objects match. These cover 189 identical-code and 291 changed-code input shapes on M5, and 189 and 291 on Xeon. [Supplemental object extents](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/supplemental-objects.tsv.gz)

The 34 supplemental kernel cohorts include two previously measured kernels. Six additional cases use `std_slice_mutable_split` and 15 use `std_primitive_utf8_search`.

The original BMP palette receipt used a byte-oriented Rust control. The standing palette series uses the word-oriented Rust control in a complete four-arm run on each host. Both M5 and Xeon after/Rust directions changed from faster to slower. The padded-row case still uses the original four-arm receipt. [Original BMP series](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/bmp-native.json.gz) · [Word-oriented palette series](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/bmp-rust-word.json.gz)

The six mutable adjacent-group cases have 24 slower host/comparator rows. Each routes to the measured checked-range interventions in [issue #144](https://github.com/vive-code-lang/vive/issues/144#issuecomment-6577814460).

The 2,092-case standing inventory is preserved separately. Its 4,184 case/host observations and 2,754 supplemental comparisons were unchanged when six B-tree inputs extended the roster to 2,098. The six added B-tree map/set retain shapes produced five slower comparisons on keep-only traversals. Both checked issuers have identical executable sections for this kernel on both hosts. [Previous comparison counts](prior-2092-comparison-counts.tsv) · [Original keep, remove and half-retain controls](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/stable-retain/native-code.json.gz) · [Ordered retain issue #151](https://github.com/vive-code-lang/vive/issues/151)

The full comparison ledger has 12,678 unique case/host/baseline rows and links each seed to its published raw cohort. Each of its 3,029 slower rows also includes the stock or supplemental route disposition and evidence. The 2,098-case roster was frozen at `2647dff3d`. The seven PCM inputs use the corrected Rust control at `02ebe3ec1`. [All paired comparisons and routes](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/native-paired.tsv.gz)

Of the 3,029 slower comparisons, 3,025 point to 101 distinct GitHub issues. Four Xeon observations have separate placement controls. On matched buffer addresses, signed planar silence took 1.01–1.02× Clang++ time and 1.03–1.04× Rust time. An eight-byte offset changed both Vive issuers by 28%. The short backpointer fill varied across linked code placements. [Buffer placement measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/triage/hash-avutil.json.gz) · [Backpointer placement measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/triage/core-unification-controls.json.gz)

## Native inputs by module

The table counts pre/post slowdowns that met the two-seed threshold on the named host. The complete ledger contains 303,104 timed arm observations and 12,678 paired comparisons across the three baselines. Its slower rows carry the issue or the controlled finding for that comparison. [Full paired results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/native-paired.tsv.gz)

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
| `stdlib/primitives` | 50 | 204 | 5 | 18 |
| `stdlib/queues` | 68 | 416 | 0 | 0 |
| `stdlib/slices` | 48 | 178 | 1 | 0 |
| `stdlib/text` | 6 | 309 | 0 | 14 |
| `stdlib/vectors` | 45 | 127 | 0 | 0 |
| `surface` | 1 | 1 | 0 | 0 |
| **Total** | **477** | **2,113** | **19** | **70** |

The seven stdlib modules own 275 kernels and 1,558 inputs. Against pre-unification Vive, 8 stdlib inputs were reproducibly slower on M5 and 39 on Xeon. Against Clang C++, the respective slower counts were 284 and 522. Against Rust, they were 482 and 699. The machine-readable table gives faster, slower, mixed and unresolved counts for every module, host and comparator. It groups the paired ledger by the owning case manifest and gives every input shape equal weight. [All 102 module comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/native-module-comparisons.tsv)

## DAUD Rust control

The corrected safe Rust DAUD encoder shares a binary with six other PCM inputs. Both hosts reissued all four arms and ran two complete seeds for all seven inputs. The standing ledger replaces their 14 case/host rows and 42 comparisons. All 12,546 comparisons outside that cohort retain their original values and routes. The original 1,633-case stock table is retained separately.

M5 DAUD encode moves from 0.293×/0.295× to 1.569×/1.647× the Rust control. Xeon moves from 5.651×/5.670× to 12.205×/12.123×. Both standing rows route to #90. M5 u32be bias/Rust becomes unresolved because the second seed’s paired interval spans 0.937–2.535×. Xeon s8 bias/Clang++ becomes faster at 0.828× in each seed. The other 39 classifications are unchanged. [Original and standing PCM comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/daud-control-change.tsv.gz) · [Corrected raw cohorts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/pcm-rust-wire.json.gz) · [DAUD issue #90](https://github.com/vive-code-lang/vive/issues/90)

At the DAUD checkpoint, 21 cohort labels referred to 84 host/seed records in 30 distinct raw files. The four original stock files supplied 1,626 standing cases per host at that checkpoint. The corrected seven supply 224 four-arm blocks and 896 timed observations across both hosts. At that checkpoint the full standing matrix contained 74,816 four-arm blocks and 299,264 observations. [Original 2,098-case matrix](https://github.com/vive-code-lang/vive/blob/b244af0ca15e2c37e449a66f3cad1acdeaf6a9a3/benchmarks/results/2026-11-02-history/native-catalog/native-paired.tsv.gz) · [Independent block and source readback](daud-readback.json)

## Portable WavPack and DocID inputs

The WavPack sign and three DocID drivers now generate the same operand order on M5 and Xeon. The four standing reports match 920 input positions and 64 case/block witnesses across hosts. Every matched block uses the same call count, seed, four-arm order and result witness. The two independently calibrated Xeon reports remain available as ordinary CLI controls. [Input order and all six clocks](../diagnostics/portable-corpus-order/README.md)

The four inputs replace eight case/host rows and 24 comparisons. Xeon early DocID/Rust moves from unresolved to faster at 0.917×/0.946×. The four WavPack slower routes remain on #33 and the five DocID slower routes remain on #86. All 12,564 unrelated paired rows and 4,188 unrelated case/host rows retain their original TSV bytes, including all seven corrected PCM inputs. The standing matrix now uses 88 host/seed records across 22 cohort labels and 34 distinct raw files. The four original stock files supply 1,622 current cases per host, alongside the seven corrected PCM inputs and four portable inputs. It still has 74,816 four-arm blocks and 299,264 timed observations. [Original and standing comparisons](portable-corpus-control-change.tsv.gz) · [Raw readback](portable-corpus-readback.json) · [Previous standing matrix](https://github.com/vive-code-lang/vive/blob/4ddcd03e27f343ef3fab22e2390a6d79706b7c96/benchmarks/results/2026-11-02-history/native-catalog/native-paired.tsv.gz)

## UTF-8 split iterator policies

The 15 reverse-split and forward/reverse split-terminator inputs join 15 earlier search cases in the same source-built driver. Both hosts qualified every case on all four arms and sampled 12 physical blocks in each of two seeds. This adds 15 case IDs and replaces 30 existing case/host rows and 90 comparisons. All 4,166 other previous case/host rows and 12,498 other comparisons are byte-identical. The standing matrix now contains 4,226 case/host rows, 75,776 four-arm blocks and 303,104 timed observations. [Previous 2,098-case ledger](https://github.com/vive-code-lang/vive/blob/babf9e9751f72302a50c8540d32afbba4f237aa1/benchmarks/results/2026-11-02-history/native-catalog/native-paired.tsv.gz) · [Earlier and current search comparisons](utf8-split-policy-control-change.tsv.gz) · [Independent standing readback](utf8-split-policy-readback.json)

The 15 new inputs produced 47 slower comparisons against Clang++ or Rust. The 15 regraded inputs produced 38. All 85 route to the checked delimiter and segment-output operations in [issue #135](https://github.com/vive-code-lang/vive/issues/135). The Xeon empty-pattern post/pre comparison remained slower at 1.089× and 1.087×. Moving the first displaced worker by 16 bytes brought the paired medians to 0.993× and 0.995×, and placing all workers in common 256-byte slots produced 1.003× in both seeds. The original inner query used 9,997 guest instructions in both issuers. [Placement measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/split-policies/xeon-diagnosis.json.gz) · [Issue #259](https://github.com/vive-code-lang/vive/issues/259)

The public numerical evidence and the changed driver are at `79e571d68`. The 23 source cohort labels refer to 92 host/seed records and 38 distinct raw report files. The original 1,633 stock IDs include 1,607 using the original four stock files, seven using the DAUD reports, four using the portable-input reports, and 15 using the new split-policy reports. The supplemental roster contributes another 480 cases.
