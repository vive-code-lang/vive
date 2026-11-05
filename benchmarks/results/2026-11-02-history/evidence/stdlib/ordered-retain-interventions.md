# Prepared ordered retain

On an already populated 65,536-key set, the two shipping Vive compilers execute the same instructions. Post-unification Vive takes 1.24–1.27× the Clang++ time and 3.93–4.16× the Rust time. The real clocks cover the retain operation. Set construction and final verification run outside the clock.

| Implementation | Guest instructions | Data reads | Data writes | Post-unification time / arm, two seeds |
|---|---:|---:|---:|---:|
| Original traversal | 6,450,105 | 1,750,252 | 1,851,640 | — |
| Resident traversal | 5,073,843 | 1,291,498 | 1,523,955 | — |
| Pre-unification Vive | 5,073,843 | 1,291,498 | 1,523,955 | 0.998 / 0.990 |
| Post-unification Vive | 5,073,843 | 1,291,498 | 1,523,955 | 1.000 |
| Clang++ 18 | 1,688,566 | 540,974 | 196,748 | 1.267 / 1.240 |
| Rust 1.88 | 1,668,070 | 436,914 | 262,159 | 4.158 / 3.932 |

Each timing seed accepted 12 pairs against each comparison arm on CPU 72. Sibling 73 was idle for all 72 pairs. In the separate 1,024-key native case, post-unification Vive takes 0.94–0.95× Clang++ and 3.15–3.47× Rust time on Xeon. On M5 it takes 0.90–0.91× Clang++ and 2.20–2.23× Rust time. [Xeon native companion](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/stable-retain/native-xeon.json.gz) · [M5 native companion](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/stable-retain/native-m5.json.gz)

## Forwarding the retain state

The historical storage compilers issue the same library source. Their generated `btree_set_retain_next` workers call `btree_retain_read_next`. The older worker stages its input field and restores it on refusal. The later worker passes the field’s address directly. Both variants preserve the returned set and removal order.

| Input and output fields | Guest instructions | Data reads | Data writes | Stack-relative reads | Stack-relative writes |
|---|---:|---:|---:|---:|---:|
| Both staged | 5,073,843 | 1,291,498 | 1,523,955 | 655,374 | 1,179,682 |
| Direct input | 7,121,816 | 2,340,068 | 2,048,236 | 1,441,800 | 1,441,817 |
| Direct output | 5,073,843 | 1,291,498 | 1,523,955 | 655,374 | 1,179,682 |
| Both direct | 7,121,816 | 2,340,068 | 2,048,236 | 1,441,800 | 1,441,817 |

Changing all seven generated workers raises the 65,536-key count from 5,073,843 to 6,794,122. Changing only `btree_set_retain_next` raises it to 7,121,816. Omitting that worker from the full change returns it to 5,073,827. Passing its input directly adds about 12 stack-relative reads and four stack-relative writes per survivor. Passing only its output directly preserves the original instruction and memory counts. All four field variants passed the original 14 map and set digests. Both shipping issuers avoid this historical input-forwarding cost.

## Source and storage grids

| Selection | Historical set-keep instructions | Pre- and post-unification instructions |
|---|---:|---:|
| storage-before | 5,073,843 | 5,073,843 |
| storage-after | 6,794,122 | 5,073,843 |
| advance | 4,631,513 | 4,631,513 |
| both | 8,396,434 | 8,396,434 |
| resident-walk | 5,198,298 | 5,198,298 |
| prefix | 5,742,328 | 5,742,328 |
| deferred | 4,615,081 | 4,615,081 |

All 98 pre-/post-unification grid pairs have equal instruction counts. The advance and deferred sources save about 9% of the resident set-keep instructions, while the fastest of these measured sources still executes over 2.7× the Rust count. The default resident walk transfers its state through `btree_set_retain_next`, borrows the current key, and returns the visit to the scan through `btree_set_retain_keep`. It performs 655,374 stack-relative reads and 1,179,682 stack-relative writes over the 65,536 survivors.

The source rebuild reproduced all 294 original grid counts, all 16 worker counts and all 580 original instruction-site rows. It reproduced 59 of the 60 selected keep-profile event totals. For the 16-key resident set, two conditional branches in `set_work` each have one fewer simulated misprediction, giving 50 rather than 52. Their addresses are recorded in the raw evidence. The reason for the predictor-state difference remains unresolved.

The warmed default keep profile, grid and worker comparison took 2.43, 0.74 and 0.52 seconds respectively. Their complete counter runs took 6.79, 40.20 and 1.75 seconds. [Run the studies](../../../../studies/stdlib/retain_interventions/README.md) · [Original rows, source-built observations and two clock seeds](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/ordered-retain-interventions.json.gz)
