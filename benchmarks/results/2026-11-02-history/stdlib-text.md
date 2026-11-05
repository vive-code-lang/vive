# Text and Unicode performance

Six native kernels replay 309 standard-library text inputs. Each calls the original checked operation on an already prepared owner or view, then checks the resulting bytes, range or query result. The two compiler arms use the same historical library source. The first Core compiler is `b5df8260c` and the second is `c6014b6e7`. Clang++ and Rust run independent implementations with the same data, ownership and output checks. [Native cases](../../cases/stdlib/text/) · [Coverage and source pins](../../coverage/stdlib-text-mutation.json)

| Operation | Shapes | What varies |
| --- | ---: | --- |
| ASCII upper/lower conversion | 60 | Allocate a copy or edit the owner in place. Use lower, upper, mixed and multibyte inputs. |
| ASCII queries | 27 | Classify or compare equal strings, early differences and late differences. |
| Indexed UTF-8 edits | 36 | Insert, remove or erase a scalar at the front, middle or tail with and without spare capacity. |
| UTF-8 range edits | 39 | Insert or replace borrowed bytes. Grow, shrink, erase or preserve the destination length. |
| UTF-16 conversion | 36 | Strict or lossy decoding and borrowed encoding on ASCII, BMP, supplementary and unpaired-surrogate inputs. |
| Borrowed text traversal | 111 | ASCII and Unicode trim directions, line termination, empty lines and mixed text. |

The clocks cover complete original sizes, including 4,100- and 65,540-byte edits and 65,536-unit conversions. Small inputs make it possible to run one branch or ownership regime quickly. The original publication and tuning records keep their own scopes. For example, the original checked C++ edit control recorded 645 Vive versus 513 C++ guest instructions for a front insertion into a 4,100-byte owner, 1,354 versus 1,966 for a growing tail replacement, and 21,966 versus 21,919 for an equal-length replacement at 65,540 bytes. [Original events](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/original-events.json.gz)

## Paired native results

Every host ran two independently shuffled seeds, with 12 paired blocks per seed and a one-millisecond target per arm. The screen counts a host, shape and baseline when the post-unification median is at least 1.05 times the baseline in **both** seeds and both paired 95% lower bounds exceed one. A shape can qualify against several baselines. These are supplemental observations, separate from the original 445-case matrix. [Paired screen](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/paired-screen.json.gz)

| Host and toolchains | Post / pre | Post / Clang++ | Post / Rust | Timed driver work, seconds per seed | Median per shape, ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Xeon Platinum 8573C, Clang 18.1.3, Rust 1.88.0 | 14 | 147 | 166 | 10.5, 10.5 | 16.8, 16.7 |
| Apple M5 Max, Clang 21.0.0, Rust 1.96.0 | 0 | 68 | 89 | 24.6, 17.6 | 55.6, 40.5 |

The 484 passing comparisons include 14 pre/post differences, all on Xeon. Both compilers execute the same marked guest-instruction counts and the same allocation, resize, release and requested-byte totals on every Xeon shape. Only the UTF-16 kernel has equal pre/post compiled objects across both hosts. The other five kernels need layout-matched profiling before assigning the elapsed differences to a compiler change. The largest of the 14 is the first-byte mismatch of two 65,536-byte strings, at 1.18× and 1.32× pre-unification. [Four-arm checks and objects](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/qualification.json.gz) · [Xeon counters](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/xeon-counters.json.gz)

The original narrowed-byte ASCII uppercase loop used 15,906 guest instructions at 65,536 bytes, against Rust's 15,890. The fresh uppercase-to-lowercase workload takes 15,927 instructions in both Vive arms, 15,938 in Clang++ and 15,926 in Rust. Vive takes 0.71–0.72× the native elapsed time of both controls on Xeon and 0.97–1.04× on M5. The short-copy, Unicode and early-exit shapes are measured separately. [Xeon seed A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/xeon-20261102.json.gz) · [Xeon seed B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/xeon-7112026.json.gz) · [M5 seed A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/m5-20261102.json.gz) · [M5 seed B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/m5-7112026.json.gz)

After the same reserve and assign calls as the C++ benchmark, M5 libc++ reports 40,967 bytes of capacity for 40,960 bytes of input. The four-byte scalar fits in the seven unused bytes. The 40,960-byte tight-tail insertion took about 5.4–5.7× as long in Vive as in Clang++ there and about 0.93× on Xeon. On M5, individual C++ calls can fall inside one 41.7 ns hardware tick. Both M5 seeds for this shape used a larger calibrated batch. The common runner retries an entire incomplete paired cohort on a zero interval and retains the actual batch size in its output.

## UTF-16 helper diagnosis

For strict decoding of 65,536 BMP units, Vive's historical worker executes 4,719,812 guest instructions and Rust executes 3,212,643. Both allocate once and resize twice, requesting a total of 458,752 bytes. Vive takes 1.40× Rust's native time in both Xeon seeds and 1.35–1.41× on M5. The same Vive worker takes 0.50–0.51× Clang++ on Xeon and 0.42× Clang++ on M5. [UTF-16 conversion investigation](https://github.com/vive-code-lang/vive/issues/139)

Changing only the checked scalar encoder to the current library implementation raises the BMP instruction count to 7,275,712. Changing only the reserve helper raises it to 4,850,874. Changing both yields 7,406,766. The effect depends on the scalar distribution. The current encoder alone reduces the strict ASCII count from 2,818,324 to 2,621,712, while the borrowed BMP encoding count remains 3,866,672 in every helper variant. [Four helper variants on twelve inputs](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/utf16-scalar-support.json.gz)

Guest instructions use a separate x86-64-v3 build so Callgrind can execute the code. Allocator calls use the stock native build with a glibc observer in another process. Each observer covers one prepared operation. Fixture construction, checking and process startup are outside the marked interval. [Counter implementation](../../studies/stdlib/text/)

## Issue coverage

Each of the 484 repeat comparisons links to its investigation in the [paired screen](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/paired-screen.json.gz). The counts below preserve the host, shape and baseline of each observation.

| Investigation | Comparisons | GitHub issue |
| --- | ---: | --- |
| Pre/post text query clocks | 14 | [#176](https://github.com/vive-code-lang/vive/issues/176) |
| ASCII conversion and copy | 58 | [#177](https://github.com/vive-code-lang/vive/issues/177) |
| Short ASCII queries | 9 | [#178](https://github.com/vive-code-lang/vive/issues/178) |
| Indexed UTF-8 edits | 44 | [#179](https://github.com/vive-code-lang/vive/issues/179) |
| UTF-8 range edits | 57 | [#180](https://github.com/vive-code-lang/vive/issues/180) |
| Borrowed UTF-8 traversal | 232 | [#134](https://github.com/vive-code-lang/vive/issues/134) |
| UTF-16 conversion | 70 | [#139](https://github.com/vive-code-lang/vive/issues/139) |

## Replay

```sh
./benchmarks/bench prepare 'std-text-*' --before /path/to/b5df8260c --after /path/to/c6014b6e7 --out /tmp/text-inputs
./benchmarks/bench check --prepared /tmp/text-inputs --out /tmp/text-checked
./benchmarks/bench run --built /tmp/text-checked --blocks 12 --sample-ms 1 --seed 20261102 --out /tmp/text-a
./benchmarks/bench run --built /tmp/text-checked --blocks 12 --sample-ms 1 --seed 7112026 --out /tmp/text-b
./benchmarks/bench study stdlib-text-marked-counters --built /tmp/text-checked --all --out /tmp/text-events.json
```
