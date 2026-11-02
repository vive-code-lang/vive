# Deque truncate, clear and refill

These three Linux studies run the original complete deque operations on words and heap-owned pairs of words. Each call reserves a power-of-two ring, fills it, truncates or clears it as requested, optionally refills it, then drains it into a returned digest. The native driver clocks those allocations, transfers and releases inside the child. Process launch, source preparation and independent ownership checks sit outside that interval.

| Study | Original native actors | Seed | Original admitted/offered groups | Original children |
| --- | --- | ---: | ---: | ---: |
| `stdlib-deque-truncate-fixed-clock` | Checked `4134be47` and Rust `Box<[u64; 2]>` | 807319 | 512/632 | 1,520 |
| `stdlib-deque-truncate-layout-clock` | Fixed-array Rust, checked `421d5dc6`, boxed-slice Rust | 807383 | 384/471 | 1,797 |
| `stdlib-deque-truncate-runs-clock` | Masked checked `7dcd4b3b`, two-run checked `55853d8f`, boxed-slice Rust | 807683 | 384/431 | 1,677 |

The full schedule crosses 4,096 and 65,536 elements, word and owner payloads, eight operation modes and two native link orders. The two-arm clock admits eight balanced pairs per cell. The three-arm clocks admit all six permutations. Every offer must keep the SMT sibling idle and each child's CPU/wall ratio at or above 0.98. Both the rejected groups and the pilot children are retained. The fresh Xeon replay admitted 512 of 514 fixed pairs, 384 of 394 layout triads and 384 of 385 two-run triads, for 4,389 physical children. It reproduced 32 of 32 two-run decisions and 31 of 32 layout decisions. The 65,536-word truncate-to-current-length layout case moved from slower to neither. The original triads grade a material change only when both link orders move at least 5% in the same direction and both interquartile ranges fall on that side of one. All 16 large cases in the original masked/two-run comparison fell outside that rule. The original clear/refill medians differed by link order, at 0.983 and 1.233 times masked.

The fixed and layout studies rebuild public compiler `b69b669d`. The later two-run receipt names `501b1499`. The original fixed source restores its deque library, fixed-array Rust control and matching native builder. All 14 selected source inputs have byte-identical public witnesses at `7dcd4b3b`. The private two-run experiment changed the library and its Lean seam proof. Applying the author's two edits to that public parent reproduced Git commit `55853d8f45ff02b77b0eadf0a0b0855b226cf9a8`. [Source pins](sources.json) · [Original two-run edit](two-forward-runs.patch) · [Original native workload](../../../../core/bench/deque-truncate/workload.vive)

## Run

Use a Linux x86-64 host with Clang and Clang++ 18, Rust 1.88, Lean 4.19 and an idle SMT sibling. The source store must contain the named public revisions. The first run builds the historical compiler and products. Later runs reuse that cache. Supply `--repo`, `--cache`, `--cc`, `--cxx`, `--rustc` or `--lake` when those tools and sources live outside the default locations.

```sh
./benchmarks/bench study stdlib-deque-truncate-fixed-clock --cpu 18
./benchmarks/bench study stdlib-deque-truncate-layout-clock --cpu 18
./benchmarks/bench study stdlib-deque-truncate-runs-clock --cpu 18
./benchmarks/bench study stdlib-deque-truncate-runs-clock --profile original --cpu 18
./benchmarks/bench study stdlib-deque-truncate-runs-clock --profile recorded
```

The ordinary fixed and layout commands keep one historical owner geometry and both link orders. The ordinary two-run command keeps one word and one owner geometry, also in both orders. All three use a 20 ms calibration target. `--profile original` runs all 64 cells with the original seed, order balance and 175 ms target. `--profile recorded` validates every historical child's output, status, arguments and admission, reproduces the paired ratio TSV and checks every retained material decision. `--artifacts DIRECTORY` retains the generated protocol, samples, groups, ratios and report for one run. Use a separate directory for each invocation.

## Ownership and frozen controls

`--profile qualify` checks every original actor and link on six sizes and all eight modes. `--profile histories` runs the source's separate Rust destructor observer, native allocation-failure histories, reference executions and checker refusals. It also reissues the native/stock allocation table. Each checked source passed 900 Rust release sequences, 15,300 native failure histories, 81 reference calls and two checker refusals, including 148,428 original payloads and 1,350 observed clear refills at head zero. The separate lifecycle observer checks 384 complete native/stock calls, 64 reference calls and 64 allocation rows per source.

`--profile controls` clocks the same exported operation through frozen pre-unification `b5df8260`, post-unification `c6014b6e`, Clang++ and Rust. The controls use the historical clock driver and both link orders. The C++ control reserves one contiguous ring and owns each pair through RAII. Its fixed representation stores a pointer and its slice representation adds a length, matching the original Rust owner widths. At size zero the C++ control reserves one unused slot. Zero is an output check and the timed geometries use 4,096 or 65,536 slots. An untimed observer checks both words and the exact disposal order for every surviving and removed payload. A preliminary `std::deque::resize` control released a 4,096-element suffix in a different order across its storage blocks. The contiguous C++ control passed all 48 complete owner-order checks. `--profile controls-qualify` checks 768 complete returns in addition to those owner histories.

```sh
./benchmarks/bench study stdlib-deque-truncate-layout-clock --profile controls --cpu 18 --seed 20261102
./benchmarks/bench study stdlib-deque-truncate-layout-clock --profile word-diagnostic --cpu 18 --instructions
```

The optional word diagnostic changes two operations in the frozen selected export. When an empty, reserved power-of-two ring is filled completely, one treatment writes the two physical spans and marks their occupancy together. A second treatment clears the occupancy bytes together when every slot contains a trivially dropped word. Each keeps the original checked path for other shapes. The four arms run the original complete lifecycle and include the two interventions together. `--instructions` marks the exported kernel in Callgrind and also profiles the C++ and Rust controls. It checks the complete return before retaining each count.

The two frozen compilers issued identical word and owner objects and executable bytes for the fixed, selected and two-forward-run sources on the Xeon Platinum 8573C. Their emitted C differs across the compiler boundary. The original private executables did not survive, so the byte comparisons concern these fresh frozen-compiler products. At 65,536 words, a complete clear took 2,658,554 guest instructions on the ordinary selected export, 2,134,292 with bulk clear, 795,973 with dense fill and 271,711 with both. The C++ and Rust controls used 789,292 and 1,198,174. The complete clear/refill measured 4,821,258, 4,296,994, 1,787,262 and 1,263,001 across the same four checked arms. Both interventions preserve the original occupancy allocation. [Diagnostic source](mechanisms.py) · [Fresh qualification](qualification.json) · [Paired observation tables](observations.json.gz)

The checked dense-fill and bulk-clear proposals have separate issue records. [Full construction #277](https://github.com/vive-code-lang/vive/issues/277) · [Full clear #278](https://github.com/vive-code-lang/vive/issues/278)
