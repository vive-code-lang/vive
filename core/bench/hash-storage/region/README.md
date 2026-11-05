# Time spent in hash clear

From `core/`, run `python3 bench/hash-storage/region/measure.py --cpp-words --out /tmp/hash-clear-words` to build and check Vive, Rust and C++ word maps and sets. Set `CXX` to select the C++ compiler. Add `--cpu N` to measure full lifetimes and marked clear intervals in all six execution orders. Run `python3 bench/hash-storage/region/replay.py /tmp/hash-clear-words` to reconstruct both comparisons. The two C++ containers use their default hash and load factor.

The 4,096-entry owning set takes about 12.5 µs in Vive to reserve, clear while empty and drop. Only 25–26 ns falls inside the two clock reads around clear. Rust 1.88 takes 131 ns for the instrumented lifetime and 23 ns inside the same bracket. The main cost of this empty-set case lies elsewhere in the lifetime. The experiment does not separate allocation from destruction.

| 65,536 entries | Vive clear, clock-first / kernel-first | Rust clear, clock-first / kernel-first | Whole-lifetime Vive/Rust |
| --- | ---: | ---: | ---: |
| Full map, words | 387.6 / 390.0 µs | 2.503 / 2.498 µs | 1.000 / 0.996 |
| Full map, owners | 1.125 / 1.133 ms | 0.918 / 0.917 ms | 0.984 / 0.990 |
| Full set, words | 101.3 / 101.4 µs | 2.475 / 2.474 µs | 0.716 / 0.747 |
| Full set, owners | 478.4 / 477.7 µs | 853.5 / 851.7 µs | 0.795 / 0.791 |
| Empty set, owners | 125 / 109 ns | 32 / 32 ns | 23.380 / 23.358 |

The word-map lifetime can obscure the cost of clearing occupied entries. The owning-set clearance includes destruction of separate two-word payloads. Filled and one-sixteenth-full tables exercise different probe paths. [All 64 clear rows](results/region-ratios.tsv) · [The same processes, whole lifetimes](results/lifetime-ratios.tsv)

The markers use the same C clock implementation for both languages. The first read follows construction, optional filling and a length observation. The second read precedes refill, capacity observation and destruction. Mode 0 brackets an empty operation on an already-populated table. Mode 4 brackets clear on an empty reserved table. The table state differs, so the mode-0 time is not subtracted from mode 4. Every scored executable has two calls to the timing provider. The Rust links use relocations to the same symbol. The markers themselves contribute to the short durations. [Vive marker](clock.vive) · [Clock provider](clock.c) · [Call sites in the 16 executables](results/marker-calls.json)

The measured tools at `afdb750d` used Rust 1.88 and the two original link layouts. The replay reconstructs 128 per-arm calibrations, 512 admitted pairs from 778 attempts, 1,812 original processes and 159,996,157 intervals. Each admitted run had at least 98% CPU/wall and no busy ticks on the sibling. Run `python3 bench/hash-storage/region/replay.py` from `core/` to rebuild both tables and join each process with its recorded interval count and total nanoseconds. [Qualification](results/qualification.json) · [Raw sidecars by PID](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/hash-storage/region/results/intervals.tsv.gz)

On the public sparse-destructor guard, the instrumentation receiver `e4de8ce7` produced all 16 ordinary hash executables byte for byte with instrumentation disabled. The marker-enabled products contain the clock provider’s source path and Rust source locations. Rebuilding those paths against the original benchmark prefix reproduced all eight stock and all four word-payload Vive executables. The four owning Vive executables differed. Both arms passed 384 matched marker controls across all four payload families, and every linked entry has exactly two calls to the shared clock. The archived owning durations above retain their original `afdb750d` attribution. [Receiver products](results/receiver-8ea.json)

On the hash-resize receiver `2f9f94a3`, 40 of 60 ordinary build products and eight of 16 timed executables matched the guarded default. All eight matching executables were Rust. The resize changes reached all eight Vive executables. With markers enabled, rebuilding the clock and Rust sources under the original benchmark paths reproduced the clock object, four Rust archives, and eight Rust executables. Each of the 16 links had two calls to the clock, and all 384 stock/native control processes recorded three clear intervals. The timings above remain measurements of `afdb750d`. [Hash-resize receiver](results/receiver-3a99.json)
